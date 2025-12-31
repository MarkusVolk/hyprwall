use crossbeam_channel::unbounded;
use glib::ControlFlow;
use gtk::{
    gdk::{self, Texture},
    gdk_pixbuf::Pixbuf,
    gio, glib,
    prelude::*,
    Adjustment, Application, ApplicationWindow, Box as GtkBox, Button, ComboBoxText,
    EventControllerMotion, FlowBox, FlowBoxChild, Image, MessageDialog, Overlay, ScrolledWindow,
    SearchEntry,
};
use parking_lot::Mutex;
use rand::seq::SliceRandom;
use rayon::prelude::*;
use sha2::{Digest, Sha256};
use std::{
    cell::RefCell,
    collections::{HashMap, VecDeque},
    fs,
    io::{Read, Write},
    path::{Path, PathBuf},
    rc::Rc,
    sync::atomic::{AtomicBool, AtomicU64, Ordering},
    sync::Arc,
};

use crate::WallpaperBackend;

const CONFIG_FILE: &str = "~/.config/hyprwall/config.ini";
const CACHE_SIZE: usize = 100;

/// Thumbnail cache directory (XDG-compliant)
const THUMBNAIL_CACHE_DIR: &str = "~/.cache/hyprwall/thumbnails/";

/// Supported video extensions for gSlapper backend
const VIDEO_EXTENSIONS: &[&str] = &["mp4", "mkv", "webm", "avi", "mov"];

/// Check if a file extension is a supported video format
fn is_video_extension(ext: &str) -> bool {
    VIDEO_EXTENSIONS.iter().any(|&v| v.eq_ignore_ascii_case(ext))
}

/// Check if the current backend supports video wallpapers (only gSlapper)
fn backend_supports_video() -> bool {
    matches!(load_wallpaper_backend(), Some(WallpaperBackend::Gslapper))
}

/// Ensure the thumbnail cache directory exists
fn ensure_cache_dir() -> Result<PathBuf, String> {
    let cache_path = shellexpand::tilde(THUMBNAIL_CACHE_DIR).into_owned();
    let path = PathBuf::from(cache_path);
    
    fs::create_dir_all(&path)
        .map_err(|e| format!("Failed to create cache directory: {}", e))?;
    
    Ok(path)
}

/// Get the cache path for a video file using SHA256 hash of the full path
fn get_cache_path(video_path: &Path) -> Result<PathBuf, String> {
    let cache_dir = ensure_cache_dir()?;
    
    // Hash the full path to get a unique, collision-free filename
    let mut hasher = Sha256::new();
    hasher.update(video_path.to_string_lossy().as_bytes());
    let hash = hasher.finalize();
    let hash_hex = format!("{:x}", hash);
    
    // Use .png extension for the thumbnail
    let thumbnail_name = format!("{}.png", hash_hex);
    Ok(cache_dir.join(thumbnail_name))
}

/// Check if a cached thumbnail is valid (exists and newer than the source video)
fn is_cache_valid(video_path: &Path, cache_path: &Path) -> bool {
    // Check if cache file exists
    if !cache_path.exists() {
        return false;
    }
    
    // Compare modification times
    match (fs::metadata(video_path), fs::metadata(cache_path)) {
        (Ok(video_meta), Ok(cache_meta)) => {
            match (video_meta.modified(), cache_meta.modified()) {
                (Ok(video_mtime), Ok(cache_mtime)) => {
                    // Cache is valid if it's newer than or equal to the video
                    cache_mtime >= video_mtime
                }
                _ => false,
            }
        }
        _ => false,
    }
}

/// Check if ffmpeg is available on the system
fn check_ffmpeg_available() -> bool {
    std::process::Command::new("ffmpeg")
        .arg("-version")
        .output()
        .map(|output| output.status.success())
        .unwrap_or(false)
}

/// Track whether we've already shown the ffmpeg warning this session
static FFMPEG_WARNING_SHOWN: AtomicBool = AtomicBool::new(false);

/// Show a warning dialog when ffmpeg is not installed (only once per session)
fn show_ffmpeg_warning() {
    // Only show warning once per session
    if FFMPEG_WARNING_SHOWN.swap(true, Ordering::Relaxed) {
        return;
    }
    
    custom_error_popup(
        "ffmpeg Not Found",
        "ffmpeg is required for video thumbnails but was not found.\n\n\
         Video files will display placeholder icons instead of thumbnails.\n\n\
         Install ffmpeg to enable video thumbnail generation.",
        false,
    );
}

/// Get visible video paths from the FlowBox based on scroll position
/// Returns paths of videos whose buttons are currently visible in the viewport
fn get_visible_video_paths(
    flowbox: &FlowBox,
    vadjustment: &Adjustment,
    video_widget_map: &VideoWidgetMap,
) -> Vec<PathBuf> {
    let scroll_top = vadjustment.value();
    let viewport_height = vadjustment.page_size();
    let scroll_bottom = scroll_top + viewport_height;

    let mut visible_paths = Vec::new();
    let video_map = video_widget_map.lock();

    // Iterate through FlowBox children to find visible ones
    let mut child = flowbox.first_child();
    while let Some(widget) = child {
        if let Some(flowbox_child) = widget.downcast_ref::<FlowBoxChild>() {
            // Get the widget's allocation (position within the FlowBox)
            let allocation = flowbox_child.allocation();
            let child_top = allocation.y() as f64;
            let child_bottom = child_top + allocation.height() as f64;

            // Check if this child is visible in the viewport
            let is_visible = child_bottom >= scroll_top && child_top <= scroll_bottom;

            if is_visible {
                // Check if this child contains a video by looking up in the video_widget_map
                if let Some(button) = flowbox_child.child().and_downcast::<Button>() {
                    if let Some(tooltip) = button.tooltip_text() {
                        // Reconstruct path from tooltip (filename) and check if it's a video
                        for (video_path, _image) in video_map.iter() {
                            if let Some(name) = video_path.file_name().and_then(|n| n.to_str()) {
                                if name == tooltip.as_str() {
                                    visible_paths.push(video_path.clone());
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }
        child = widget.next_sibling();
    }

    visible_paths
}

/// Debounce time for scroll events (milliseconds)
const SCROLL_DEBOUNCE_MS: u64 = 150;

/// Extract a thumbnail from a video file using ffmpeg
/// Seeks to 2 seconds to avoid black intro frames, scales to 250px width
fn extract_thumbnail(video_path: &Path, cache_path: &Path) -> Result<(), String> {
    let output = std::process::Command::new("ffmpeg")
        .arg("-ss")
        .arg("2") // Seek to 2 seconds to avoid black intro frames
        .arg("-i")
        .arg(video_path)
        .arg("-vframes")
        .arg("1") // Extract only 1 frame
        .arg("-vf")
        .arg("scale=250:-1") // Scale to 250px width, maintain aspect ratio
        .arg("-y") // Overwrite output file if it exists
        .arg(cache_path)
        .output()
        .map_err(|e| format!("Failed to execute ffmpeg: {}", e))?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!("ffmpeg failed: {}", stderr));
    }

    Ok(())
}

/// Create a placeholder image for video files using GTK theme icon
fn create_video_placeholder() -> Image {
    let image = Image::from_icon_name("video-x-generic");
    image.set_pixel_size(250);
    image
}

/// Create a play icon overlay for video thumbnails
fn create_play_overlay() -> Image {
    let play_icon = Image::from_icon_name("media-playback-start-symbolic");
    play_icon.set_pixel_size(48);
    play_icon.set_halign(gtk::Align::Center);
    play_icon.set_valign(gtk::Align::Center);
    play_icon.set_opacity(0.8);
    play_icon
}

/// Create an overlay widget containing an image with a play icon for videos
fn create_video_overlay(image: &Image) -> Overlay {
    let overlay = Overlay::new();
    overlay.set_child(Some(image));
    
    let play_icon = create_play_overlay();
    overlay.add_overlay(&play_icon);
    
    overlay
}

/// Create a button widget with an image, motion controller, preview gesture, and click handler
fn create_image_button(image: &Image, path: &str) -> Button {
    let button = Button::builder().child(image).build();
    setup_button_behavior(&button, path);
    button
}

/// Create a button widget for video with overlay (play icon indicator)
fn create_video_button(image: &Image, path: &str) -> Button {
    let overlay = create_video_overlay(image);
    let button = Button::builder().child(&overlay).build();
    setup_button_behavior(&button, path);
    button
}

/// Set up common button behavior (hover, right-click preview, click to set wallpaper)
fn setup_button_behavior(button: &Button, path: &str) {
    button.set_has_frame(false);

    let motion_controller = EventControllerMotion::new();
    let button_weak = button.downgrade();
    motion_controller.connect_enter(move |_, _, _| {
        if let Some(button) = button_weak.upgrade() {
            button.set_has_frame(true);
        }
    });
    let button_weak = button.downgrade();
    motion_controller.connect_leave(move |_| {
        if let Some(button) = button_weak.upgrade() {
            button.set_has_frame(false);
        }
    });
    button.add_controller(motion_controller);

    let gesture = gtk::GestureClick::new();
    gesture.set_button(3);
    let path_clone_preview = path.to_string();
    gesture.connect_released(move |gesture, _, _, _| {
        if let Some(widget) = gesture.widget() {
            show_preview_window(&path_clone_preview, &widget);
        }
    });
    button.add_controller(gesture);

    let file_name = Path::new(path)
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("Unknown");
    button.set_tooltip_text(Some(file_name));

    let path_clone2 = path.to_string();
    button.connect_clicked(move |_| {
        crate::set_wallpaper(path_clone2.clone());
    });
}

/// Replace a video placeholder with the extracted thumbnail
fn replace_placeholder_with_thumbnail(image: &Image, thumbnail_path: &Path) {
    // Load the thumbnail from the cache
    if let Ok(pixbuf) = Pixbuf::from_file_at_scale(thumbnail_path, 250, 250, true) {
        let texture = Texture::for_pixbuf(&pixbuf);
        image.set_paintable(Some(&texture));
    } else {
        eprintln!("Failed to load thumbnail: {:?}", thumbnail_path);
    }
}

struct ImageCache {
    cache: HashMap<PathBuf, gdk::Texture>,
    order: VecDeque<PathBuf>,
}

struct ImageLoader {
    queue: VecDeque<PathBuf>,
    current_folder: Option<PathBuf>,
    cache: Arc<Mutex<ImageCache>>,
    cancel_flag: Option<Arc<AtomicBool>>,
}

impl ImageCache {
    fn new() -> Self {
        Self {
            cache: HashMap::with_capacity(CACHE_SIZE),
            order: VecDeque::with_capacity(CACHE_SIZE),
        }
    }

    fn get(&mut self, path: &Path) -> Option<gdk::Texture> {
        self.cache.get(path).cloned().inspect(|_| {
            self.order.retain(|p| p != path);
            self.order.push_front(path.to_path_buf());
        })
    }

    fn insert(&mut self, path: PathBuf, texture: gdk::Texture) {
        if self.cache.len() >= CACHE_SIZE {
            if let Some(old_path) = self.order.pop_back() {
                self.cache.remove(&old_path);
            }
        }
        self.cache.insert(path.clone(), texture);
        self.order.push_front(path);
    }

    fn get_or_insert(&mut self, path: &Path, max_size: i32) -> Option<Texture> {
        self.get(path).or_else(|| {
            let is_gif = path
                .extension()
                .and_then(|e| e.to_str())
                .map_or(false, |ext| ext.eq_ignore_ascii_case("gif"));

            let texture = if is_gif {
                Texture::from_file(&gio::File::for_path(path)).ok()?
            } else {
                let pixbuf = Pixbuf::from_file_at_scale(path, max_size, max_size, true).ok()?;
                Texture::for_pixbuf(&pixbuf)
            };

            self.insert(path.to_path_buf(), texture.clone());
            Some(texture)
        })
    }
}

impl ImageLoader {
    fn new() -> Self {
        Self {
            queue: VecDeque::new(),
            current_folder: None,
            cache: Arc::new(Mutex::new(ImageCache::new())),
            cancel_flag: None,
        }
    }

    fn load_folder(&mut self, folder: &Path) {
        if let Some(flag) = self.cancel_flag.as_ref() {
            flag.store(true, Ordering::Relaxed)
        }
        self.queue.clear();
        self.current_folder = Some(folder.to_path_buf());

        if let Ok(entries) = fs::read_dir(folder) {
            self.queue.extend(entries.filter_map(|entry| {
                entry.ok().and_then(|e| {
                    let path = e.path();
                    if path.is_file() {
                        let extension = path
                            .extension()
                            .and_then(|e| e.to_str())
                            .map(|s| s.to_lowercase());

                        match extension.as_deref() {
                            Some("png" | "jpg" | "jpeg" | "gif") => Some(path),
                            Some(ext) if backend_supports_video() && is_video_extension(ext) => {
                                Some(path)
                            }
                            _ => None,
                        }
                    } else {
                        None
                    }
                })
            }));
        }
    }
}

/// Video thumbnail extraction entry with priority
#[derive(Debug, Clone)]
struct ThumbnailJob {
    video_path: PathBuf,
    cache_path: PathBuf,
    priority: u32, // Lower number = higher priority (0 = visible)
}

/// Manages background thumbnail extraction with priority queue
struct ThumbnailExtractor {
    queue: Arc<Mutex<VecDeque<ThumbnailJob>>>,
    cancel_flag: Arc<AtomicBool>,
}

/// Mapping of video paths to their Image widgets for placeholder replacement
type VideoWidgetMap = Arc<Mutex<HashMap<PathBuf, Image>>>;

/// Shared state for scroll-aware thumbnail prioritization
struct ScrollPriorityState {
    extractor: Option<ThumbnailExtractor>,
    video_widget_map: VideoWidgetMap,
    last_scroll_time: AtomicU64,
}

impl ScrollPriorityState {
    fn new() -> Self {
        Self {
            extractor: None,
            video_widget_map: Arc::new(Mutex::new(HashMap::new())),
            last_scroll_time: AtomicU64::new(0),
        }
    }
}

/// Global shared state for scroll prioritization (used by scroll handler)
type SharedScrollState = Arc<Mutex<ScrollPriorityState>>;


impl ThumbnailExtractor {
    fn new() -> Self {
        Self {
            queue: Arc::new(Mutex::new(VecDeque::new())),
            cancel_flag: Arc::new(AtomicBool::new(false)),
        }
    }

    /// Queue a video for thumbnail extraction
    fn queue_video(&self, video_path: PathBuf, priority: u32) {
        if let Ok(cache_path) = get_cache_path(&video_path) {
            // Check if cache is already valid
            if is_cache_valid(&video_path, &cache_path) {
                return; // Skip extraction if cache is valid
            }

            let job = ThumbnailJob {
                video_path,
                cache_path,
                priority,
            };

            let mut queue = self.queue.lock();
            queue.push_back(job);
        }
    }

    /// Re-prioritize videos based on visibility
    fn prioritize_visible(&self, visible_paths: &[PathBuf]) {
        let mut queue = self.queue.lock();
        
        // Update priorities for visible videos
        for job in queue.iter_mut() {
            if visible_paths.contains(&job.video_path) {
                job.priority = 0; // Highest priority for visible videos
            }
        }

        // Sort queue by priority (stable sort to maintain order within same priority)
        let mut jobs: Vec<_> = queue.drain(..).collect();
        jobs.sort_by_key(|job| job.priority);
        queue.extend(jobs);
    }

    /// Cancel all pending extractions
    fn cancel_all(&self) {
        self.cancel_flag.store(true, Ordering::Relaxed);
        self.queue.lock().clear();
    }

    /// Start background extraction worker thread
    /// Returns a receiver channel that sends (video_path, thumbnail_path) on completion
    fn start_worker(&self) -> crossbeam_channel::Receiver<(PathBuf, PathBuf)> {
        let (sender, receiver) = crossbeam_channel::unbounded();
        let queue = Arc::clone(&self.queue);
        let cancel_flag = Arc::clone(&self.cancel_flag);

        std::thread::spawn(move || {
            loop {
                // Check for cancellation
                if cancel_flag.load(Ordering::Relaxed) {
                    break;
                }

                // Get next job from queue
                let job = {
                    let mut q = queue.lock();
                    q.pop_front()
                };

                match job {
                    Some(job) => {
                        // Extract thumbnail
                        match extract_thumbnail(&job.video_path, &job.cache_path) {
                            Ok(()) => {
                                // Send completion notification
                                let _ = sender.send((job.video_path, job.cache_path));
                            }
                            Err(e) => {
                                eprintln!("Failed to extract thumbnail for {:?}: {}", job.video_path, e);
                            }
                        }
                    }
                    None => {
                        // Queue is empty, sleep briefly
                        std::thread::sleep(std::time::Duration::from_millis(100));
                    }
                }
            }
        });

        receiver
    }
}

pub fn build_ui(app: &Application) {
    let window = ApplicationWindow::builder()
        .application(app)
        .title("Hyprwall")
        .default_width(800)
        .default_height(600)
        .icon_name("hyprwall")
        .build();

    let scrolled_window = ScrolledWindow::builder()
        .hscrollbar_policy(gtk::PolicyType::Never)
        .vscrollbar_policy(gtk::PolicyType::Automatic)
        .hexpand(true)
        .vexpand(true)
        .build();

    let flowbox = FlowBox::builder()
        .valign(gtk::Align::Start)
        .halign(gtk::Align::Fill)
        .selection_mode(gtk::SelectionMode::None)
        .hexpand(true)
        .vexpand(true)
        .homogeneous(true)
        .row_spacing(10)
        .column_spacing(10)
        .build();

    scrolled_window.set_child(Some(&flowbox));

    let flowbox_ref = Rc::new(RefCell::new(flowbox.clone()));
    let image_loader = Rc::new(RefCell::new(ImageLoader::new()));
    
    // Create shared state for scroll-aware thumbnail prioritization
    let scroll_state: SharedScrollState = Arc::new(Mutex::new(ScrollPriorityState::new()));

    // Set up scroll handler for visible-first prioritization
    let vadjustment = scrolled_window.vadjustment();
    let flowbox_scroll = flowbox.clone();
    let scroll_state_scroll = Arc::clone(&scroll_state);
    vadjustment.connect_value_changed(move |adj| {
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_millis() as u64)
            .unwrap_or(0);
        
        let state = scroll_state_scroll.lock();
        let last_time = state.last_scroll_time.load(Ordering::Relaxed);
        
        // Debounce: only process if enough time has passed
        if now - last_time < SCROLL_DEBOUNCE_MS {
            return;
        }
        state.last_scroll_time.store(now, Ordering::Relaxed);
        
        // Only re-prioritize if we have an active extractor with pending work
        if let Some(ref extractor) = state.extractor {
            let visible_paths = get_visible_video_paths(&flowbox_scroll, adj, &state.video_widget_map);
            if !visible_paths.is_empty() {
                extractor.prioritize_visible(&visible_paths);
            }
        }
    });

    let choose_folder_button = Button::with_label("Change wallpaper folder");
    let flowbox_clone = Rc::clone(&flowbox_ref);
    let image_loader_clone = Rc::clone(&image_loader);
    let scroll_state_folder = Arc::clone(&scroll_state);
    let window_weak = window.downgrade();
    choose_folder_button.connect_clicked(move |_| {
        if let Some(window) = window_weak.upgrade() {
            choose_folder(&window, &flowbox_clone, &image_loader_clone, &scroll_state_folder);
        }
    });

    let refresh_button = Button::with_label("Refresh");
    let flowbox_clone = Rc::clone(&flowbox_ref);
    let image_loader_clone = Rc::clone(&image_loader);
    let scroll_state_refresh = Arc::clone(&scroll_state);
    refresh_button.connect_clicked(move |_| {
        refresh_images(&flowbox_clone, &image_loader_clone, &scroll_state_refresh);
    });

    let random_button = Button::with_label("Random");
    let exit_button = Button::with_label("Exit");

    let backend_combo = ComboBoxText::new();
    backend_combo.append(Some("none"), "None");
    backend_combo.append(Some("hyprpaper"), "Hyprpaper");
    backend_combo.append(Some("swaybg"), "Swaybg");
    backend_combo.append(Some("swww"), "Swww");
    backend_combo.append(Some("wallutils"), "Wallutils");
    backend_combo.append(Some("feh"), "Feh");
    backend_combo.append(Some("gslapper"), "gSlapper");

    let current_backend = *crate::CURRENT_BACKEND.lock();
    let backend_id = match current_backend {
        WallpaperBackend::None => "none",
        WallpaperBackend::Hyprpaper => "hyprpaper",
        WallpaperBackend::Swaybg => "swaybg",
        WallpaperBackend::Swww => "swww",
        WallpaperBackend::Wallutils => "wallutils",
        WallpaperBackend::Feh => "feh",
        WallpaperBackend::Gslapper => "gslapper",
    };
    backend_combo.set_active_id(Some(backend_id));

    let flowbox_clone_backend = Rc::clone(&flowbox_ref);
    let image_loader_clone_backend = Rc::clone(&image_loader);
    let scroll_state_backend = Arc::clone(&scroll_state);
    backend_combo.connect_changed(move |combo| {
        if let Some(active_id) = combo.active_id() {
            let backend = match active_id.as_str() {
                "none" => WallpaperBackend::None,
                "hyprpaper" => WallpaperBackend::Hyprpaper,
                "swaybg" => WallpaperBackend::Swaybg,
                "swww" => WallpaperBackend::Swww,
                "wallutils" => WallpaperBackend::Wallutils,
                "feh" => WallpaperBackend::Feh,
                "gslapper" => WallpaperBackend::Gslapper,
                _ => return,
            };
            crate::set_wallpaper_backend(backend);
            refresh_images(&flowbox_clone_backend, &image_loader_clone_backend, &scroll_state_backend);
        }
    });

    let search_button = Button::from_icon_name("system-search-symbolic");
    let search_entry = SearchEntry::new();
    search_entry.set_width_chars(25);

    let popover = gtk::Popover::new();
    popover.set_child(Some(&search_entry));
    popover.set_position(gtk::PositionType::Top);
    popover.set_parent(&search_button);

    let popover_clone = popover.clone();
    let search_entry_clone = search_entry.clone();
    search_button.connect_clicked(move |_| {
        if !popover_clone.is_visible() {
            popover_clone.popup();
            search_entry_clone.grab_focus();
        }
    });

    let popover_clone = popover.clone();
    search_entry.connect_activate(move |_| {
        popover_clone.popdown();
    });

    let popover_clone = popover.clone();
    let key_controller = gtk::EventControllerKey::new();
    key_controller.connect_key_pressed(move |_, key, _, _| {
        if key == gdk::Key::Escape {
            popover_clone.popdown();
            glib::Propagation::Stop
        } else {
            glib::Propagation::Proceed
        }
    });
    search_entry.add_controller(key_controller);

    let flowbox_clone = Rc::clone(&flowbox_ref);
    search_entry.connect_changed(move |entry| {
        filter_wallpapers(&flowbox_clone, entry.text());
    });

    let left_box = GtkBox::new(gtk::Orientation::Horizontal, 5);
    left_box.set_halign(gtk::Align::Start);
    left_box.append(&search_button);

    let bottom_box = GtkBox::new(gtk::Orientation::Horizontal, 10);
    bottom_box.set_margin_top(10);
    bottom_box.set_margin_bottom(10);
    bottom_box.set_halign(gtk::Align::Fill);
    bottom_box.set_margin_start(10);
    bottom_box.set_margin_end(10);

    let right_box = GtkBox::new(gtk::Orientation::Horizontal, 10);
    right_box.set_halign(gtk::Align::Center);
    right_box.set_hexpand(true);
    right_box.append(&choose_folder_button);
    right_box.append(&refresh_button);
    right_box.append(&random_button);
    right_box.append(&backend_combo);
    right_box.append(&exit_button);

    bottom_box.append(&left_box);
    bottom_box.append(&right_box);

    let main_box = GtkBox::new(gtk::Orientation::Vertical, 0);
    main_box.append(&scrolled_window);
    main_box.append(&bottom_box);

    window.set_child(Some(&main_box));

    let flowbox_clone_window = Rc::clone(&flowbox_ref);
    let image_loader_clone_window = Rc::clone(&image_loader);
    let scroll_state_window = Arc::clone(&scroll_state);
    window.connect_show(move |_| {
        if let Some(last_path) = load_last_path() {
            let flowbox_clone2 = Rc::clone(&flowbox_clone_window);
            let image_loader_clone2 = Rc::clone(&image_loader_clone_window);
            let scroll_state_clone2 = Arc::clone(&scroll_state_window);
            glib::idle_add_local(move || {
                load_images(&last_path, &flowbox_clone2, &image_loader_clone2, &scroll_state_clone2);
                glib::ControlFlow::Break
            });
        }
    });

    let flowbox_clone_random = Rc::clone(&flowbox_ref);
    let image_loader_clone_random = Rc::clone(&image_loader);
    random_button.connect_clicked(move |_| {
        set_random_wallpaper(&flowbox_clone_random, &image_loader_clone_random);
    });

    let app_clone = app.clone();
    exit_button.connect_clicked(move |_| {
        app_clone.quit();
    });

    window.present();
}

fn choose_folder(
    window: &ApplicationWindow,
    flowbox: &Rc<RefCell<FlowBox>>,
    image_loader: &Rc<RefCell<ImageLoader>>,
    scroll_state: &SharedScrollState,
) {
    let dialog = gtk::FileChooserDialog::new(
        Some("Change wallpaper folder"),
        Some(window),
        gtk::FileChooserAction::SelectFolder,
        &[
            ("Cancel", gtk::ResponseType::Cancel),
            ("Open", gtk::ResponseType::Accept),
        ],
    );

    if let Some(last_path) = load_last_path() {
        let _ = dialog.set_current_folder(Some(&gio::File::for_path(last_path)));
    }

    let flowbox_clone = Rc::clone(flowbox);
    let image_loader_clone = Rc::clone(image_loader);
    let scroll_state_clone = Arc::clone(scroll_state);
    dialog.connect_response(move |dialog, response| {
        if response == gtk::ResponseType::Accept {
            if let Some(folder) = dialog.file().and_then(|f| f.path()) {
                load_images(&folder, &flowbox_clone, &image_loader_clone, &scroll_state_clone);
                save_last_path(&folder);
            }
        }
        dialog.close();
    });

    dialog.show();
}

fn load_images(
    folder: &Path,
    flowbox: &Rc<RefCell<FlowBox>>,
    image_loader: &Rc<RefCell<ImageLoader>>,
    scroll_state: &SharedScrollState,
) {
    let mut image_loader = image_loader.borrow_mut();

    // Cancel any existing extraction before starting a new load
    {
        let mut state = scroll_state.lock();
        if let Some(ref extractor) = state.extractor {
            extractor.cancel_all();
        }
        state.extractor = None;
        state.video_widget_map.lock().clear();
    }

    if let Some(flag) = &image_loader.cancel_flag {
        flag.store(true, Ordering::Relaxed);
    }

    image_loader.load_folder(folder);

    let batch = image_loader.queue.drain(..).collect::<Vec<_>>();
    let cache = Arc::clone(&image_loader.cache);
    let backend_supports_gif = matches!(
        load_wallpaper_backend(),
        Some(WallpaperBackend::Swww) | Some(WallpaperBackend::Gslapper)
    );
    let backend_supports_videos = backend_supports_video();

    // Separate videos from images
    let (videos, images): (Vec<_>, Vec<_>) = batch.into_iter().partition(|path| {
        path.extension()
            .and_then(|e| e.to_str())
            .map(|ext| is_video_extension(ext))
            .unwrap_or(false)
    });

    let flowbox_clone = Rc::clone(flowbox);
    let (sender, receiver) = unbounded::<(Texture, String)>();

    while let Some(child) = flowbox.borrow().first_child() {
        flowbox.borrow().remove(&child);
    }

    // Add video placeholders immediately if backend supports videos
    // Also start thumbnail extraction with scroll-aware prioritization
    if backend_supports_videos && !videos.is_empty() {
        // Check if ffmpeg is available before attempting thumbnail extraction
        let ffmpeg_available = check_ffmpeg_available();
        
        let flowbox_ref = flowbox.borrow();
        
        // Get the shared video widget map from scroll state
        let video_widget_map = {
            let state = scroll_state.lock();
            Arc::clone(&state.video_widget_map)
        };
        
        // Track videos that need extraction (not cached)
        let mut videos_needing_extraction: Vec<PathBuf> = Vec::new();
        
        for video_path in &videos {
            let path_str = video_path.to_str().unwrap_or("");
            
            // Check if we have a valid cached thumbnail
            let cached_thumbnail = get_cache_path(video_path)
                .ok()
                .filter(|cache_path| is_cache_valid(video_path, cache_path));
            
            let image = if let Some(cache_path) = cached_thumbnail {
                // Load from cache - create image with thumbnail
                if let Ok(pixbuf) = Pixbuf::from_file_at_scale(&cache_path, 250, 250, true) {
                    let texture = Texture::for_pixbuf(&pixbuf);
                    let img = Image::from_paintable(Some(&texture));
                    img.set_pixel_size(250);
                    img
                } else {
                    // Cache file exists but failed to load - use placeholder and re-extract
                    videos_needing_extraction.push(video_path.clone());
                    create_video_placeholder()
                }
            } else {
                // No valid cache - use placeholder and queue for extraction
                videos_needing_extraction.push(video_path.clone());
                create_video_placeholder()
            };
            
            let button = create_video_button(&image, path_str);
            flowbox_ref.insert(&button, -1);

            // Store the image widget for later replacement (only needed for non-cached)
            video_widget_map.lock().insert(video_path.clone(), image);
        }
        drop(flowbox_ref);

        // Start thumbnail extraction for videos without valid cache
        if ffmpeg_available && !videos_needing_extraction.is_empty() {
            let extractor = ThumbnailExtractor::new();
            
            // Queue videos that need extraction (default priority = 100)
            for video_path in &videos_needing_extraction {
                extractor.queue_video(video_path.clone(), 100);
            }
            
            // Start background extraction worker
            let thumbnail_receiver = extractor.start_worker();
            
            // Store the extractor in shared state for scroll-aware prioritization
            {
                let mut state = scroll_state.lock();
                state.extractor = Some(extractor);
            }
            
            // Set up idle handler to replace placeholders as thumbnails complete
            let video_widget_map_clone = Arc::clone(&video_widget_map);
            glib::source::idle_add_local(move || {
                match thumbnail_receiver.try_recv() {
                    Ok((video_path, thumbnail_path)) => {
                        if let Some(image) = video_widget_map_clone.lock().get(&video_path) {
                            replace_placeholder_with_thumbnail(image, &thumbnail_path);
                        }
                        ControlFlow::Continue
                    }
                    Err(crossbeam_channel::TryRecvError::Empty) => ControlFlow::Continue,
                    Err(crossbeam_channel::TryRecvError::Disconnected) => ControlFlow::Break,
                }
            });
        } else if !ffmpeg_available && !videos_needing_extraction.is_empty() {
            eprintln!("ffmpeg not found - video thumbnails will not be generated");
            show_ffmpeg_warning();
        }
    }

    let cancel_flag = Arc::new(AtomicBool::new(false));
    let cancel_flag_clone = Arc::clone(&cancel_flag);
    let cancel_flag_clone2 = Arc::clone(&cancel_flag);

    // Load images in background thread (existing behavior)
    std::thread::spawn(move || {
        let num_cores = num_cpus::get();
        images
            .par_iter()
            .with_max_len(num_cores)
            .for_each_with(sender.clone(), |s, path| {
                if cancel_flag_clone.load(Ordering::Relaxed) {
                    return;
                }

                let is_gif = path
                    .extension()
                    .and_then(|e| e.to_str())
                    .map_or(false, |ext| ext.eq_ignore_ascii_case("gif"));

                if is_gif && !backend_supports_gif {
                    return;
                }

                let texture = {
                    let mut cache = cache.lock();
                    match cache.get_or_insert(path, 250) {
                        Some(texture) => texture,
                        None => {
                            eprintln!("Failed to load texture for {:?}", path);
                            return;
                        }
                    }
                };

                let path_clone = path.to_str().unwrap_or("").to_string();
                if s.send((texture, path_clone)).is_err() {
                    cancel_flag_clone.store(true, Ordering::Relaxed);
                }
            });
    });

    // Process loaded images in the main thread
    glib::source::idle_add_local(move || {
        if cancel_flag_clone2.load(Ordering::Relaxed) {
            return ControlFlow::Break;
        }

        let flowbox = flowbox_clone.borrow_mut();
        for _ in 0..10 {
            match receiver.try_recv() {
                Ok((texture, path_clone)) => {
                    let image = Image::from_paintable(Some(&texture));
                    image.set_pixel_size(250);

                    let button = create_image_button(&image, &path_clone);
                    flowbox.insert(&button, -1);
                }
                Err(crossbeam_channel::TryRecvError::Empty) => break,
                Err(crossbeam_channel::TryRecvError::Disconnected) => {
                    cancel_flag_clone2.store(true, Ordering::Relaxed);
                    return ControlFlow::Break;
                }
            }
        }
        ControlFlow::Continue
    });

    image_loader.cancel_flag = Some(cancel_flag);
}

fn load_last_path() -> Option<PathBuf> {
    let config_path = shellexpand::tilde(CONFIG_FILE).into_owned();
    fs::File::open(config_path).ok().and_then(|mut file| {
        let mut contents = String::new();
        file.read_to_string(&mut contents).ok()?;
        contents
            .lines()
            .find(|line| line.starts_with("folder = "))
            .map(|line| {
                PathBuf::from(shellexpand::tilde(line.trim_start_matches("folder = ")).into_owned())
            })
    })
}

pub fn save_last_path(path: &Path) {
    let config_path = shellexpand::tilde(CONFIG_FILE).into_owned();
    let mut contents = String::new();

    if let Ok(mut file) = fs::File::open(&config_path) {
        let _ = file.read_to_string(&mut contents);
    }

    if let Some(pos) = contents.find("folder = ") {
        let end_pos = contents[pos..]
            .find('\n')
            .map(|p| p + pos)
            .unwrap_or(contents.len());
        contents.replace_range(pos..end_pos, &format!("folder = {}", path.display()));
    } else {
        contents.push_str(&format!("folder = {}\n", path.display()));
    }

    if let Ok(mut file) = fs::OpenOptions::new()
        .write(true)
        .truncate(true)
        .open(&config_path)
    {
        let _ = file.write_all(contents.as_bytes());
    }
}

fn set_random_wallpaper(_flowbox: &Rc<RefCell<FlowBox>>, image_loader: &Rc<RefCell<ImageLoader>>) {
    let image_loader = image_loader.borrow();
    let supports_video = backend_supports_video();
    if let Some(current_folder) = &image_loader.current_folder {
        if let Ok(entries) = fs::read_dir(current_folder) {
            let images: Vec<_> = entries
                .filter_map(|entry| {
                    entry.ok().and_then(|e| {
                        let path = e.path();
                        if path.is_file() {
                            if let Some(ext) = path.extension().and_then(|e| e.to_str()) {
                                let is_image =
                                    matches!(ext.to_lowercase().as_str(), "png" | "jpg" | "jpeg" | "gif");
                                let is_video = supports_video && is_video_extension(ext);
                                if is_image || is_video {
                                    return Some(path);
                                }
                            }
                        }
                        None
                    })
                })
                .collect();

            if let Some(random_image) = images.choose(&mut rand::thread_rng()) {
                if let Some(path_str) = random_image.to_str() {
                    crate::set_wallpaper(path_str.to_string());
                }
            }
        }
    }
}

pub fn custom_error_popup(title: &str, text: &str, modal: bool) {
    let dialog = MessageDialog::builder()
        .message_type(gtk::MessageType::Error)
        .buttons(gtk::ButtonsType::Ok)
        .title(title)
        .text(text)
        .modal(modal)
        .build();

    dialog.connect_response(|dialog, _| {
        dialog.close();
    });

    dialog.show();
}

pub fn load_last_wallpaper() -> Option<String> {
    let config_path = shellexpand::tilde(CONFIG_FILE).into_owned();
    fs::File::open(config_path).ok().and_then(|mut file| {
        let mut contents = String::new();
        file.read_to_string(&mut contents).ok()?;
        contents
            .lines()
            .find(|line| line.starts_with("last_wallpaper = "))
            .map(|line| line.trim_start_matches("last_wallpaper = ").to_string())
    })
}

pub fn save_last_wallpaper(path: &str) {
    let config_path = shellexpand::tilde(CONFIG_FILE).into_owned();
    let mut contents = String::new();

    if let Ok(mut file) = fs::File::open(&config_path) {
        let _ = file.read_to_string(&mut contents);
    }

    let mut lines: Vec<String> = contents.lines().map(String::from).collect();
    let wallpaper_line = format!("last_wallpaper = {}", path);

    if let Some(pos) = lines
        .iter()
        .position(|line| line.starts_with("last_wallpaper = "))
    {
        lines[pos] = wallpaper_line;
    } else {
        lines.push(wallpaper_line);
    }

    let new_contents = lines.join("\n");

    if let Ok(mut file) = fs::OpenOptions::new()
        .write(true)
        .truncate(true)
        .open(&config_path)
    {
        let _ = writeln!(file, "{}", new_contents);
    }
}

pub fn save_wallpaper_backend(backend: &WallpaperBackend) {
    let config_path = shellexpand::tilde(CONFIG_FILE).into_owned();
    let mut contents = String::new();

    if let Ok(mut file) = fs::File::open(&config_path) {
        let _ = file.read_to_string(&mut contents);
    }

    let backend_str = match backend {
        WallpaperBackend::Hyprpaper => "hyprpaper",
        WallpaperBackend::Swaybg => "swaybg",
        WallpaperBackend::Swww => "swww",
        WallpaperBackend::Wallutils => "wallutils",
        WallpaperBackend::Feh => "feh",
        WallpaperBackend::Gslapper => "gslapper",
        WallpaperBackend::None => "none",
    };

    let mut lines: Vec<String> = contents.lines().map(String::from).collect();
    let backend_line = format!("backend = {}", backend_str);

    if let Some(pos) = lines.iter().position(|line| line.starts_with("backend = ")) {
        lines[pos] = backend_line;
    } else {
        lines.push(backend_line);
    }

    let new_contents = lines.join("\n");

    if let Ok(mut file) = fs::OpenOptions::new()
        .write(true)
        .truncate(true)
        .open(&config_path)
    {
        let _ = writeln!(file, "{}", new_contents);
    }
}

pub fn load_wallpaper_backend() -> Option<WallpaperBackend> {
    let config_path = shellexpand::tilde(CONFIG_FILE).into_owned();
    fs::File::open(config_path).ok().and_then(|mut file| {
        let mut contents = String::new();
        file.read_to_string(&mut contents).ok()?;
        contents
            .lines()
            .find(|line| line.starts_with("backend = "))
            .and_then(|line| {
                let backend_str = line.trim_start_matches("backend = ");
                match backend_str {
                    "hyprpaper" => Some(WallpaperBackend::Hyprpaper),
                    "swaybg" => Some(WallpaperBackend::Swaybg),
                    "swww" => Some(WallpaperBackend::Swww),
                    "wallutils" => Some(WallpaperBackend::Wallutils),
                    "feh" => Some(WallpaperBackend::Feh),
                    "gslapper" => Some(WallpaperBackend::Gslapper),
                    _ => None,
                }
            })
    })
}

fn refresh_images(flowbox: &Rc<RefCell<FlowBox>>, image_loader: &Rc<RefCell<ImageLoader>>, scroll_state: &SharedScrollState) {
    let current_folder = {
        let image_loader = image_loader.borrow();
        image_loader.current_folder.clone()
    };

    if let Some(folder) = current_folder {
        while let Some(child) = flowbox.borrow().first_child() {
            flowbox.borrow().remove(&child);
        }
        load_images(&folder, flowbox, image_loader, scroll_state);
    }
}

fn filter_wallpapers(flowbox: &Rc<RefCell<FlowBox>>, search_text: impl AsRef<str>) {
    let search_text = search_text.as_ref().to_lowercase();
    let flowbox = flowbox.borrow();

    let filter = move |child: &FlowBoxChild| {
        if search_text.is_empty() {
            return true;
        }

        if let Some(button) = child.child().and_downcast::<Button>() {
            if let Some(tooltip) = button.tooltip_text() {
                return tooltip.to_lowercase().contains(&search_text);
            }
        }
        false
    };

    flowbox.set_filter_func(Box::new(filter));
}

fn show_preview_window(path: &str, parent_widget: &impl IsA<gtk::Widget>) {
    let path = path.to_string();
    let parent = parent_widget.root().and_downcast::<gtk::Window>();

    glib::spawn_future_local(async move {
        let window = gtk::Window::new();
        window.set_title(Some("Preview"));
        window.set_default_size(800, 600);
        window.set_modal(true);
        window.set_transient_for(parent.as_ref());

        let spinner = gtk::Spinner::new();
        spinner.set_hexpand(true);
        spinner.set_vexpand(true);
        spinner.start();
        window.set_child(Some(&spinner));

        let window_weak = window.downgrade();
        let key_controller = gtk::EventControllerKey::new();
        key_controller.connect_key_pressed(move |_, key, _, _| {
            if key == gdk::Key::Escape {
                if let Some(window) = window_weak.upgrade() {
                    window.close();
                }
                glib::Propagation::Stop
            } else {
                glib::Propagation::Proceed
            }
        });
        window.add_controller(key_controller);

        window.present();

        let path_buf = PathBuf::from(&path);
        let window_weak = window.downgrade();

        let (sender, receiver) = crossbeam_channel::unbounded::<Result<Texture, String>>();

        std::thread::spawn(move || {
            let file = gio::File::for_path(&path_buf);
            match Texture::from_file(&file) {
                Ok(texture) => {
                    let _ = sender.send(Ok(texture));
                }
                Err(e) => {
                    let _ = sender.send(Err(e.to_string()));
                }
            }
        });

        glib::source::idle_add_local(move || match receiver.try_recv() {
            Ok(result) => {
                if let Some(window) = window_weak.upgrade() {
                    match result {
                        Ok(texture) => {
                            let picture = gtk::Picture::for_paintable(&texture);
                            picture.set_can_shrink(true);
                            picture.set_keep_aspect_ratio(true);
                            picture.set_hexpand(true);
                            picture.set_vexpand(true);
                            window.set_child(Some(&picture));
                        }
                        Err(error) => {
                            let error_label =
                                gtk::Label::new(Some(&format!("Failed to load image: {}", error)));
                            error_label.set_wrap(true);
                            error_label.set_margin_start(10);
                            error_label.set_margin_end(10);
                            window.set_child(Some(&error_label));
                        }
                    }
                }
                ControlFlow::Break
            }
            Err(crossbeam_channel::TryRecvError::Empty) => ControlFlow::Continue,
            Err(crossbeam_channel::TryRecvError::Disconnected) => ControlFlow::Break,
        });
    });
}
