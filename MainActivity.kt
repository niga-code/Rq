package com.sinema.kamera

import android.Manifest
import android.annotation.SuppressLint
import android.app.Activity
import android.app.AlertDialog
import android.app.Dialog
import android.content.ClipData
import android.content.ClipboardManager
import android.content.ContentValues
import android.content.pm.PackageManager
import android.content.res.ColorStateList
import android.content.res.Configuration
import android.graphics.Bitmap
import android.graphics.Color
import android.graphics.ImageFormat
import android.graphics.PointF
import android.graphics.RectF
import android.graphics.SurfaceTexture
import android.graphics.Typeface
import android.graphics.drawable.ColorDrawable
import android.graphics.drawable.GradientDrawable
import android.hardware.camera2.CameraCaptureSession
import android.hardware.camera2.CameraCharacteristics
import android.hardware.camera2.CameraDevice
import android.hardware.camera2.CameraManager
import android.hardware.camera2.CameraMetadata
import android.hardware.camera2.CaptureRequest
import android.hardware.camera2.CaptureResult
import android.hardware.camera2.TotalCaptureResult
import android.hardware.camera2.params.MeteringRectangle
import android.media.AudioFormat
import android.media.AudioRecord
import android.media.ImageReader
import android.media.MediaCodecInfo
import android.media.MediaCodecList
import android.media.MediaRecorder
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.HandlerThread
import android.os.Looper
import android.os.ParcelFileDescriptor
import android.os.SystemClock
import android.provider.MediaStore
import android.util.Range
import android.util.Size
import android.view.Gravity
import android.view.MotionEvent
import android.view.Surface
import android.view.SurfaceHolder
import android.view.SurfaceView
import android.view.View
import android.view.ViewGroup
import android.view.Window
import android.view.WindowManager
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.SeekBar
import android.widget.TextView
import android.widget.Toast
import java.nio.ByteBuffer
import java.util.concurrent.Executors
import kotlin.math.abs
import kotlin.math.ln
import kotlin.math.log10
import kotlin.math.max
import kotlin.math.min
import kotlin.math.pow
import kotlin.math.roundToInt

class MainActivity : Activity(), SurfaceHolder.Callback {
    private lateinit var sv: SurfaceView
    private lateinit var overlay: OverlayView
    private lateinit var cm: CameraManager
    private lateinit var ch: CameraCharacteristics
    private var gl: MonitorGl? = null
    private var camSurf: Surface? = null
    private var cam: CameraDevice? = null
    private var session: CameraCaptureSession? = null
    private var jpeg: ImageReader? = null
    private var ids = listOf<String>()
    private var idx = 0
    private var pSize = Size(1920, 1080)
    private var vSize = Size(1920, 1080)
    private val ht = HandlerThread("cam").also { it.start() }
    private val bg = Handler(ht.looper)
    private val ui = Handler(Looper.getMainLooper())
    private var rec: MediaRecorder? = null
    private var pfd: ParcelFileDescriptor? = null
    private var recording = false
    private var t0 = 0L
    private var manual = false
    private var hasManual = false
    private var resMode = 0
    private var fps = 30
    private var iso = 400
    private var expNs = 16_666_666L
    private var focus = 0f
    private var ev = 0
    private var awb = 0
    private var isoLo = 100
    private var isoHi = 800
    private var expLo = 100_000L
    private var expHi = 33_333_333L
    private var expHiSensor = 33_333_333L
    private var minFocus = 0f
    private var evLo = 0
    private var evHi = 0
    private var evStep = 0.5f
    private var afAvail = listOf<Int>()
    private var afMode = 0
    private var afRegion: MeteringRectangle? = null
    @Volatile private var afState = 0
    @Volatile private var rIso = 0
    @Volatile private var rExp = 0L
    private val scopes = Scopes()
    private var subj: SubjectTracker? = null
    private val exec = Executors.newSingleThreadExecutor()
    private var subjMode = 0
    private var target: SubjectTracker.Target? = null
    private var tapT: SubjectTracker.Target? = null
    private var lockPt: PointF? = null
    private var regionUntil = 0L
    private var lastSeen = 0L
    @Volatile private var dBusy = false
    private var dN = 0
    private var dbmp: Bitmap? = null
    private var ar: AudioRecord? = null
    private val abuf = ShortArray(4410)
    private var uiN = 0
    private var tGrid = false
    private var tZebra = false
    private var tPeak = false
    private var tFc = false
    private var tHist = false
    private var tWf = false
    private var zebraIdx = 1
    private var peakIdx = 1
    private var sel: String? = null

    private lateinit var fmtChip: TextView
    private lateinit var afChip: TextView
    private lateinit var subjChip: TextView
    private lateinit var timerTv: TextView
    private lateinit var strip: LinearLayout
    private lateinit var seek: SeekBar
    private lateinit var stripTitle: TextView
    private lateinit var autoBtn: TextView
    private lateinit var recView: RecView
    private val roVal = HashMap<String, TextView>()

    private val AMB = Color.rgb(245, 184, 61)
    private val resNames = arrayOf("1080p", "4K", "Open gate")
    private val fpsList = intArrayOf(24, 30, 60)
    private val subjNames = arrayOf("Kapalı", "Otomatik", "İnsan", "Hayvan", "Araç")
    private val afNames = arrayOf("AF-C", "AF-S", "MF")
    private val awbModes = intArrayOf(
        CameraMetadata.CONTROL_AWB_MODE_AUTO,
        CameraMetadata.CONTROL_AWB_MODE_INCANDESCENT,
        CameraMetadata.CONTROL_AWB_MODE_FLUORESCENT,
        CameraMetadata.CONTROL_AWB_MODE_DAYLIGHT,
        CameraMetadata.CONTROL_AWB_MODE_CLOUDY_DAYLIGHT
    )
    private val awbNames = arrayOf("Oto", "Tungsten", "Floresan", "Gün ışığı", "Bulutlu")
    private val avc: MediaCodecInfo.VideoCapabilities? by lazy {
        MediaCodecList(MediaCodecList.REGULAR_CODECS).codecInfos
            .firstOrNull { it.isEncoder && !it.isSoftwareOnly && it.supportedTypes.contains("video/avc") }
            ?.getCapabilitiesForType("video/avc")?.videoCapabilities
    }

    /* ---------- Arayüz yardımcıları ---------- */

    private fun dp(v: Int) = (v * resources.displayMetrics.density).toInt()
    private fun toast(m: String) = runOnUiThread { Toast.makeText(this, m, Toast.LENGTH_SHORT).show() }
    private fun bgd(c: Int, r: Int) = GradientDrawable().apply { setColor(c); cornerRadius = dp(r).toFloat() }
    private val dim = Color.argb(150, 40, 44, 50)

    private fun lbl(t: String, sz: Float = 13f, c: Int = Color.WHITE) =
        TextView(this).apply { text = t; textSize = sz; setTextColor(c) }

    private fun chip(t: String, f: () -> Unit) = lbl(t, 12.5f).apply {
        gravity = Gravity.CENTER
        typeface = Typeface.create("sans-serif-medium", Typeface.NORMAL)
        setPadding(dp(12), dp(7), dp(12), dp(7))
        background = bgd(Color.argb(150, 0, 0, 0), 16)
        setOnClickListener { f() }
    }

    private fun pill(t: String, on: Boolean = false, f: () -> Unit) = lbl(t, 13f, if (on) Color.BLACK else Color.WHITE).apply {
        gravity = Gravity.CENTER
        setPadding(dp(12), dp(8), dp(12), dp(8))
        background = bgd(if (on) AMB else dim, 16)
        setOnClickListener { f() }
    }

    private fun circle(t: String, f: () -> Unit) = lbl(t, 9.5f).apply {
        gravity = Gravity.CENTER
        background = GradientDrawable().apply { shape = GradientDrawable.OVAL; setColor(Color.argb(150, 0, 0, 0)); setStroke(dp(1), Color.argb(120, 255, 255, 255)) }
        setOnClickListener { f() }
    }

    private fun ro(key: String, name: String): LinearLayout {
        val v = lbl("—", 17f).apply { typeface = Typeface.create("sans-serif-medium", Typeface.NORMAL); gravity = Gravity.CENTER }
        roVal[key] = v
        return LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER
            minimumWidth = dp(78)
            setPadding(dp(10), dp(5), dp(10), dp(5))
            background = bgd(Color.argb(150, 0, 0, 0), 10)
            addView(lbl(name, 9.5f, Color.argb(170, 255, 255, 255)).apply { gravity = Gravity.CENTER })
            addView(v)
            setOnClickListener { select(key) }
        }
    }

    private fun rowOf(vararg v: View) = LinearLayout(this).apply {
        orientation = LinearLayout.HORIZONTAL
        setPadding(0, dp(4), 0, dp(4))
        v.forEach { addView(it, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).apply { rightMargin = dp(6) }) }
    }

    private fun seg(opts: List<String>, sel0: Int, pick: (Int) -> Unit): LinearLayout {
        val row = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL; setPadding(0, dp(4), 0, dp(8)) }
        fun paint(s: Int) {
            for (i in 0 until row.childCount) (row.getChildAt(i) as TextView).apply {
                setTextColor(if (i == s) Color.BLACK else Color.WHITE)
                background = bgd(if (i == s) AMB else dim, 16)
            }
        }
        opts.forEachIndexed { i, t ->
            row.addView(lbl(t).apply {
                gravity = Gravity.CENTER
                setPadding(dp(8), dp(9), dp(8), dp(9))
                setOnClickListener { pick(i); paint(i) }
            }, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).apply { rightMargin = dp(6) })
        }
        paint(sel0)
        return row
    }

    private fun toggle(t: String, init: Boolean, f: (Boolean) -> Unit): TextView {
        var on = init
        val v = lbl(t).apply { gravity = Gravity.CENTER; setPadding(dp(8), dp(9), dp(8), dp(9)) }
        fun paint() { v.setTextColor(if (on) Color.BLACK else Color.WHITE); v.background = bgd(if (on) AMB else dim, 16) }
        paint()
        v.setOnClickListener { on = !on; paint(); f(on) }
        return v
    }

    private fun sheet(build: (LinearLayout) -> Unit) {
        val col = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL; setPadding(dp(18), dp(14), dp(18), dp(16)) }
        build(col)
        val dlg = Dialog(this)
        dlg.requestWindowFeature(Window.FEATURE_NO_TITLE)
        dlg.setContentView(ScrollView(this).apply { addView(col) })
        dlg.window?.apply {
            setBackgroundDrawable(bgd(Color.argb(242, 16, 18, 21), 14))
            setGravity(Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL)
            setLayout(dp(440), WindowManager.LayoutParams.WRAP_CONTENT)
        }
        dlg.setOnDismissListener { immersive() }
        dlg.show()
    }

    private fun showFormat() = sheet { c ->
        c.addView(lbl("Format", 17f))
        c.addView(lbl("Çözünürlük", 12f, Color.argb(170, 255, 255, 255)))
        c.addView(seg(resNames.toList(), resMode) { applyMode(it, fps) })
        c.addView(lbl("Kare hızı", 12f, Color.argb(170, 255, 255, 255)))
        c.addView(seg(fpsList.map { "$it" }, fpsList.indexOf(fps)) { applyMode(resMode, fpsList[it]) })
        c.addView(pill("Destek raporu (10-bit, ton eğrisi)") { showSupport() })
    }

    private fun showAssist() = sheet { c ->
        c.addView(lbl("Yardımcılar", 17f))
        c.addView(rowOf(
            toggle("Izgara", tGrid) { tGrid = it },
            toggle("Zebra", tZebra) { tZebra = it; syncAssist() },
            toggle("Netlik", tPeak) { tPeak = it; syncAssist() }
        ))
        c.addView(rowOf(
            toggle("False color", tFc) { tFc = it; syncAssist() },
            toggle("Histogram", tHist) { tHist = it },
            toggle("Waveform", tWf) { tWf = it }
        ))
        c.addView(lbl("Zebra eşiği", 12f, Color.argb(170, 255, 255, 255)))
        c.addView(seg(listOf("90%", "95%", "100%"), zebraIdx) { zebraIdx = it; syncAssist() })
        c.addView(lbl("Netlik hassasiyeti", 12f, Color.argb(170, 255, 255, 255)))
        c.addView(seg(listOf("Düşük", "Orta", "Yüksek"), peakIdx) { peakIdx = it; syncAssist() })
    }

    private fun syncAssist() {
        gl?.let {
            it.zebra = tZebra; it.peak = tPeak; it.fcol = tFc
            it.zebraTh = floatArrayOf(.90f, .95f, .99f)[zebraIdx]
            it.peakTh = floatArrayOf(.22f, .14f, .08f)[peakIdx]
        }
    }

    @Suppress("DEPRECATION")
    private fun immersive() {
        window.decorView.systemUiVisibility = View.SYSTEM_UI_FLAG_FULLSCREEN or
            View.SYSTEM_UI_FLAG_HIDE_NAVIGATION or View.SYSTEM_UI_FLAG_IMMERSIVE_STICKY
    }

    override fun onWindowFocusChanged(hasFocus: Boolean) { super.onWindowFocusChanged(hasFocus); if (hasFocus) immersive() }

    override fun onConfigurationChanged(c: Configuration) {
        super.onConfigurationChanged(c)
        if (::ch.isInitialized) gl?.flip = if (hint() == 180) 1f else 0f
    }

    /* ---------- Ekran kurulumu ---------- */

    override fun onCreate(b: Bundle?) {
        super.onCreate(b)
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        immersive()
        cm = getSystemService(CAMERA_SERVICE) as CameraManager
        ids = cm.cameraIdList.filter {
            cm.getCameraCharacteristics(it).get(CameraCharacteristics.LENS_FACING) == CameraCharacteristics.LENS_FACING_BACK
        }
        if (ids.isEmpty()) { toast("Arka kamera bulunamadı"); finish(); return }
        sv = SurfaceView(this)
        sv.holder.addCallback(this)
        overlay = OverlayView(this)
        overlay.setOnTouchListener { _, e -> if (e.action == MotionEvent.ACTION_UP) tapAt(e.x, e.y); true }
        val mp = ViewGroup.LayoutParams.MATCH_PARENT
        val wc = ViewGroup.LayoutParams.WRAP_CONTENT
        val root = FrameLayout(this).apply {
            setBackgroundColor(Color.BLACK)
            addView(sv, FrameLayout.LayoutParams(mp, mp))
            addView(overlay, FrameLayout.LayoutParams(mp, mp))
        }

        fmtChip = chip("1080p · 30") { showFormat() }
        afChip = chip("AF-C") { cycleAf() }
        subjChip = chip("Özne: Kapalı") { setSubjMode((subjMode + 1) % subjNames.size) }
        val assistChip = chip("Yardımcılar") { showAssist() }
        timerTv = lbl("", 15f, Color.rgb(255, 59, 48)).apply { typeface = Typeface.create("sans-serif-medium", Typeface.NORMAL) }
        val top = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(dp(12), dp(8), dp(14), 0)
            for (v in listOf(fmtChip, afChip, subjChip, assistChip)) addView(v, LinearLayout.LayoutParams(wc, wc).apply { rightMargin = dp(8) })
            addView(View(context), LinearLayout.LayoutParams(0, 1, 1f))
            addView(timerTv)
        }
        root.addView(top, FrameLayout.LayoutParams(mp, wc, Gravity.TOP))

        seek = SeekBar(this).apply {
            max = 1000
            progressTintList = ColorStateList.valueOf(AMB)
            thumbTintList = ColorStateList.valueOf(AMB)
            setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
                override fun onProgressChanged(s: SeekBar?, p: Int, u: Boolean) { if (u) onSeek(p) }
                override fun onStartTrackingTouch(s: SeekBar?) {}
                override fun onStopTrackingTouch(s: SeekBar?) {}
            })
        }
        stripTitle = lbl("", 13f, AMB)
        autoBtn = pill("Oto") {
            when (sel) {
                "iso", "shutter" -> manual = false
                "focus" -> afMode = 0
                "ev" -> ev = 0
            }
            update(); rebuildStrip()
        }
        strip = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            visibility = View.GONE
            setPadding(dp(14), dp(4), dp(10), dp(4))
            background = bgd(Color.argb(170, 0, 0, 0), 14)
        }
        val ros = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            for ((k, n) in listOf("iso" to "ISO", "shutter" to "ENSTANTANE", "wb" to "BEYAZ DENGE", "focus" to "ODAK", "ev" to "EV"))
                addView(ro(k, n), LinearLayout.LayoutParams(wc, wc).apply { leftMargin = dp(4); rightMargin = dp(4) })
        }
        val bottom = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER_HORIZONTAL
            addView(strip, LinearLayout.LayoutParams(dp(520), wc).apply { bottomMargin = dp(6) })
            addView(ros)
        }
        root.addView(bottom, FrameLayout.LayoutParams(wc, wc, Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL).apply { bottomMargin = dp(10); rightMargin = dp(96) })

        recView = RecView(this).apply { setOnClickListener { if (recording) stopRec() else startRec() } }
        val right = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER_HORIZONTAL
            addView(circle("FOTO") { photo() }, LinearLayout.LayoutParams(dp(54), dp(54)).apply { bottomMargin = dp(16) })
            addView(recView, LinearLayout.LayoutParams(dp(78), dp(78)).apply { bottomMargin = dp(16) })
            addView(circle("MERCEK") { lens() }, LinearLayout.LayoutParams(dp(54), dp(54)))
        }
        root.addView(right, FrameLayout.LayoutParams(dp(92), wc, Gravity.END or Gravity.CENTER_VERTICAL))
        setContentView(root)
    }

    /* ---------- Ayar şeridi ---------- */

    private fun select(k: String) { sel = if (sel == k) null else k; rebuildStrip() }

    private fun lg(v: Double, lo: Double, hi: Double) = if (hi > lo && v > 0 && lo > 0) (1000 * ln(v / lo) / ln(hi / lo)).roundToInt() else 0

    private fun rebuildStrip() {
        strip.removeAllViews()
        val s = sel
        if (s == null) { strip.visibility = View.GONE; refreshUi(); return }
        strip.visibility = View.VISIBLE
        if (s == "wb") {
            awbNames.forEachIndexed { i, n ->
                strip.addView(pill(n, i == awb) { awb = i; update(); rebuildStrip() }, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).apply { rightMargin = dp(6) })
            }
        } else {
            stripTitle.text = when (s) { "iso" -> "ISO"; "shutter" -> "Enstantane"; "focus" -> "Odak (MF)"; else -> "Pozlama telafisi" }
            strip.addView(stripTitle, LinearLayout.LayoutParams(dp(110), ViewGroup.LayoutParams.WRAP_CONTENT))
            strip.addView(seek, LinearLayout.LayoutParams(0, dp(40), 1f))
            strip.addView(autoBtn, LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT).apply { leftMargin = dp(8) })
            seek.progress = when (s) {
                "iso" -> lg(iso.toDouble(), isoLo.toDouble(), isoHi.toDouble())
                "shutter" -> lg(expNs.toDouble(), expLo.toDouble(), expHi.toDouble())
                "focus" -> if (minFocus > 0f) (1000 * focus / minFocus).roundToInt() else 0
                else -> if (evHi > evLo) (1000f * (ev - evLo) / (evHi - evLo)).roundToInt() else 0
            }.coerceIn(0, 1000)
        }
        refreshUi()
    }

    private fun ensureManual(): Boolean {
        if (!hasManual) { toast("Bu mercek manuel pozlamayı desteklemiyor"); return false }
        manual = true
        return true
    }

    private fun onSeek(p: Int) {
        when (sel) {
            "iso" -> { if (!ensureManual()) return; iso = (isoLo * (isoHi.toDouble() / isoLo).pow(p / 1000.0)).roundToInt() }
            "shutter" -> { if (!ensureManual()) return; expNs = (expLo * (expHi.toDouble() / expLo).pow(p / 1000.0)).toLong() }
            "focus" -> { if (minFocus <= 0f) { toast("Bu mercekte sabit odak var"); return }; afMode = 2; focus = minFocus * p / 1000f }
            "ev" -> ev = evLo + ((evHi - evLo) * p / 1000f).roundToInt()
            else -> return
        }
        update(); refreshUi()
    }

    private fun cycleAf() {
        afMode = (afMode + 1) % 3
        if (afMode != 0 && subjMode != 0) setSubjMode(0)
        afRegion = null; tapT = null
        sel = if (afMode == 2) "focus" else if (sel == "focus") null else sel
        update(); rebuildStrip()
    }

    private fun lens() {
        if (recording) toast("Kayıt sırasında mercek değiştirilemez")
        else if (ids.size > 1) { idx = (idx + 1) % ids.size; openCam() }
        else toast("Başka arka mercek bulunamadı")
    }

    private fun refreshUi() {
        if (!::recView.isInitialized) return
        val isoV = if (manual) iso else rIso
        val e = if (manual) expNs else rExp
        val on = Color.WHITE
        roVal["iso"]?.apply { text = if (isoV > 0) "$isoV" else "—"; setTextColor(if (manual) AMB else on) }
        roVal["shutter"]?.apply { text = if (e > 0) "1/${(1e9 / e).roundToInt()}" else "—"; setTextColor(if (manual) AMB else on) }
        roVal["wb"]?.apply { text = awbNames[awb]; setTextColor(if (awb != 0) AMB else on) }
        roVal["focus"]?.apply {
            val ok = afState == 2 || afState == 4
            text = if (afMode == 2) "MF %.1f".format(focus) else if (ok) "AF ●" else "AF …"
            setTextColor(if (afMode == 2) AMB else if (ok) Color.rgb(70, 211, 122) else on)
        }
        roVal["ev"]?.apply { text = "%+.1f".format(ev * evStep); setTextColor(if (ev != 0) AMB else on) }
        afChip.text = afNames[afMode]
        subjChip.text = "Özne: " + subjNames[subjMode]
        subjChip.background = bgd(if (subjMode != 0) Color.argb(220, 245, 184, 61) else Color.argb(150, 0, 0, 0), 16)
        subjChip.setTextColor(if (subjMode != 0) Color.BLACK else Color.WHITE)
        timerTv.text = if (recording) {
            val s = (SystemClock.elapsedRealtime() - t0) / 1000
            "● %02d:%02d:%02d".format(s / 3600, s / 60 % 60, s % 60)
        } else ""
        recView.on = recording
    }

    private fun syncModeButtons() { fmtChip.text = resNames[resMode] + " · " + fps }

    private val uiTick = object : Runnable {
        override fun run() {
            ui.postDelayed(this, 66)
            overlay.content = contentRect()
            overlay.showGrid = tGrid; overlay.showHist = tHist; overlay.showWf = tWf
            overlay.focused = afState == 2 || afState == 4
            val lv = audioLevel()
            overlay.level = lv
            overlay.peak = max(lv, overlay.peak - 0.03f)
            if (regionUntil != 0L && SystemClock.uptimeMillis() > regionUntil && subjMode == 0) {
                regionUntil = 0; tapT = null; setAfRegion(null)
            }
            overlay.target = target ?: tapT
            if (++uiN % 3 == 0) refreshUi()
            overlay.invalidate()
        }
    }

    private fun contentRect(): RectF {
        val vw = overlay.width.toFloat()
        val vh = overlay.height.toFloat()
        val a = pSize.width.toFloat() / pSize.height
        var w = vw
        var h = w / a
        if (h > vh) { h = vh; w = h * a }
        return RectF((vw - w) / 2, (vh - h) / 2, (vw + w) / 2, (vh + h) / 2)
    }

    /* ---------- Yaşam döngüsü ---------- */

    override fun surfaceCreated(h: SurfaceHolder) {
        val g = MonitorGl { a, w, hh -> onScope(a, w, hh) }
        gl = g
        syncAssist()
        g.start(h.surface) { cs -> camSurf = cs; ui.post { if (granted()) openCam() } }
    }

    override fun surfaceChanged(h: SurfaceHolder, f: Int, w: Int, hh: Int) {}

    override fun surfaceDestroyed(h: SurfaceHolder) {
        closeCam()
        gl?.release(); gl = null; camSurf = null
    }

    private fun granted() =
        checkSelfPermission(Manifest.permission.CAMERA) == PackageManager.PERMISSION_GRANTED &&
            checkSelfPermission(Manifest.permission.RECORD_AUDIO) == PackageManager.PERMISSION_GRANTED

    private fun resume() {
        audioStart()
        ui.removeCallbacks(uiTick); ui.post(uiTick)
        if (camSurf != null && cam == null) openCam()
    }

    override fun onResume() {
        super.onResume()
        if (!granted()) requestPermissions(arrayOf(Manifest.permission.CAMERA, Manifest.permission.RECORD_AUDIO), 1) else resume()
    }

    override fun onRequestPermissionsResult(c: Int, p: Array<out String>, r: IntArray) { if (granted()) resume() }

    override fun onPause() {
        ui.removeCallbacks(uiTick)
        closeCam()
        audioStop()
        super.onPause()
    }

    private fun closeCam() {
        if (recording) stopRec(false)
        session?.close(); session = null
        cam?.close(); cam = null
    }

    /* ---------- Kamera ---------- */

    @SuppressLint("MissingPermission")
    private fun openCam() {
        if (camSurf == null) return
        session?.close(); session = null
        cam?.close(); cam = null
        ch = cm.getCameraCharacteristics(ids[idx])
        afRegion = null; target = null; tapT = null
        if (!chooseSizes()) {
            resMode = 0; fps = 30
            if (!chooseSizes()) { vSize = Size(1280, 720); pSize = vSize }
        }
        hasManual = ch.get(CameraCharacteristics.REQUEST_AVAILABLE_CAPABILITIES)
            ?.contains(CameraMetadata.REQUEST_AVAILABLE_CAPABILITIES_MANUAL_SENSOR) == true
        ch.get(CameraCharacteristics.SENSOR_INFO_SENSITIVITY_RANGE)?.let { isoLo = max(it.lower, 1); isoHi = it.upper }
        ch.get(CameraCharacteristics.SENSOR_INFO_EXPOSURE_TIME_RANGE)?.let { expLo = max(it.lower, 1L); expHiSensor = it.upper }
        expHi = min(expHiSensor, 1_000_000_000L / fps)
        minFocus = ch.get(CameraCharacteristics.LENS_INFO_MINIMUM_FOCUS_DISTANCE) ?: 0f
        ch.get(CameraCharacteristics.CONTROL_AE_COMPENSATION_RANGE)?.let { evLo = it.lower; evHi = it.upper }
        evStep = ch.get(CameraCharacteristics.CONTROL_AE_COMPENSATION_STEP)?.toFloat() ?: 0.5f
        afAvail = ch.get(CameraCharacteristics.CONTROL_AF_AVAILABLE_MODES)?.toList() ?: emptyList()
        iso = iso.coerceIn(isoLo, isoHi); expNs = expNs.coerceIn(expLo, expHi)
        gl?.flip = if (hint() == 180) 1f else 0f
        setupJpeg()
        ui.post { syncModeButtons(); refreshUi() }
        cm.openCamera(ids[idx], object : CameraDevice.StateCallback() {
            override fun onOpened(c: CameraDevice) { cam = c; startSession() }
            override fun onDisconnected(c: CameraDevice) { c.close(); cam = null }
            override fun onError(c: CameraDevice, e: Int) { c.close(); cam = null; toast("Kamera hatası: $e") }
        }, bg)
    }

    private fun applyMode(r: Int, f: Int) {
        if (recording) { toast("Kayıt sırasında değiştirilemez"); return }
        val or = resMode
        val of = fps
        resMode = r; fps = f
        if (!chooseSizes()) {
            resMode = or; fps = of; chooseSizes()
            toast("Bu telefon bu modu desteklemiyor")
            syncModeButtons()
            return
        }
        expHi = min(expHiSensor, 1_000_000_000L / fps)
        expNs = expNs.coerceIn(expLo, expHi)
        session?.close(); session = null
        setupJpeg()
        syncModeButtons()
        startSession()
    }

    private fun startSession() {
        val c = cam ?: return
        val cs = camSurf ?: return
        gl?.setBufferSize(pSize.width, pSize.height)
        val list = mutableListOf(cs)
        if (recording) rec?.surface?.let { list.add(it) }
        jpeg?.surface?.let { list.add(it) }
        c.createCaptureSession(list, object : CameraCaptureSession.StateCallback() {
            override fun onConfigured(s: CameraCaptureSession) {
                session = s
                update()
                if (recording) try { rec?.start() } catch (e: Exception) { toast("Kayıt başlatılamadı") }
            }
            override fun onConfigureFailed(s: CameraCaptureSession) { toast("Kamera oturumu açılamadı (bu mod desteklenmiyor olabilir)") }
        }, bg)
    }

    private val capCb = object : CameraCaptureSession.CaptureCallback() {
        override fun onCaptureCompleted(s: CameraCaptureSession, r: CaptureRequest, res: TotalCaptureResult) {
            afState = res.get(CaptureResult.CONTROL_AF_STATE) ?: 0
            rIso = res.get(CaptureResult.SENSOR_SENSITIVITY) ?: 0
            rExp = res.get(CaptureResult.SENSOR_EXPOSURE_TIME) ?: 0L
        }
    }

    private fun common(b: CaptureRequest.Builder) {
        b.set(CaptureRequest.CONTROL_AWB_MODE, awbModes[awb])
        fpsRange(fps)?.let { b.set(CaptureRequest.CONTROL_AE_TARGET_FPS_RANGE, it) }
        if (manual && hasManual) {
            b.set(CaptureRequest.CONTROL_AE_MODE, CameraMetadata.CONTROL_AE_MODE_OFF)
            b.set(CaptureRequest.SENSOR_SENSITIVITY, iso)
            b.set(CaptureRequest.SENSOR_EXPOSURE_TIME, expNs)
            b.set(CaptureRequest.SENSOR_FRAME_DURATION, max(expNs, 1_000_000_000L / fps))
        } else {
            b.set(CaptureRequest.CONTROL_AE_MODE, CameraMetadata.CONTROL_AE_MODE_ON)
            b.set(CaptureRequest.CONTROL_AE_EXPOSURE_COMPENSATION, ev)
        }
        when (afMode) {
            2 -> if (minFocus > 0f) {
                b.set(CaptureRequest.CONTROL_AF_MODE, CameraMetadata.CONTROL_AF_MODE_OFF)
                b.set(CaptureRequest.LENS_FOCUS_DISTANCE, focus)
            } else b.set(CaptureRequest.CONTROL_AF_MODE, CameraMetadata.CONTROL_AF_MODE_CONTINUOUS_VIDEO)
            1 -> {
                b.set(CaptureRequest.CONTROL_AF_MODE, CameraMetadata.CONTROL_AF_MODE_AUTO)
                afRegion?.let { b.set(CaptureRequest.CONTROL_AF_REGIONS, arrayOf(it)) }
            }
            else -> {
                b.set(CaptureRequest.CONTROL_AF_MODE,
                    if (!recording && CameraMetadata.CONTROL_AF_MODE_CONTINUOUS_PICTURE in afAvail) CameraMetadata.CONTROL_AF_MODE_CONTINUOUS_PICTURE
                    else CameraMetadata.CONTROL_AF_MODE_CONTINUOUS_VIDEO)
                afRegion?.let { b.set(CaptureRequest.CONTROL_AF_REGIONS, arrayOf(it)) }
            }
        }
    }

    private fun req(): CaptureRequest.Builder? {
        val c = cam ?: return null
        val cs = camSurf ?: return null
        val b = c.createCaptureRequest(if (recording) CameraDevice.TEMPLATE_RECORD else CameraDevice.TEMPLATE_PREVIEW)
        b.addTarget(cs)
        if (recording) rec?.surface?.let { b.addTarget(it) }
        common(b)
        return b
    }

    private fun update() {
        val s = session ?: return
        try { val b = req() ?: return; s.setRepeatingRequest(b.build(), capCb, bg) } catch (e: Exception) { /* oturum kapanmış olabilir */ }
    }

    private fun triggerAf() {
        val s = session ?: return
        try {
            val b = req() ?: return
            b.set(CaptureRequest.CONTROL_AF_TRIGGER, CameraMetadata.CONTROL_AF_TRIGGER_START)
            s.capture(b.build(), capCb, bg)
        } catch (e: Exception) { /* yoksay */ }
    }

    /* ---------- Fotoğraf ---------- */

    @Suppress("DEPRECATION")
    private fun hint(): Int {
        val so = ch.get(CameraCharacteristics.SENSOR_ORIENTATION) ?: 90
        val deg = when (windowManager.defaultDisplay.rotation) {
            Surface.ROTATION_90 -> 90; Surface.ROTATION_180 -> 180; Surface.ROTATION_270 -> 270; else -> 0
        }
        return (so - deg + 360) % 360
    }

    private fun photo() {
        val c = cam ?: return
        val s = session ?: return
        val ir = jpeg ?: return
        try {
            val b = c.createCaptureRequest(CameraDevice.TEMPLATE_STILL_CAPTURE)
            b.addTarget(ir.surface)
            common(b)
            b.set(CaptureRequest.JPEG_ORIENTATION, hint())
            s.capture(b.build(), null, bg)
        } catch (e: Exception) { toast("Fotoğraf çekilemedi") }
    }

    private fun saveJpeg(bytes: ByteArray) {
        val cv = ContentValues().apply {
            put(MediaStore.Images.Media.DISPLAY_NAME, "SK_" + System.currentTimeMillis() + ".jpg")
            put(MediaStore.Images.Media.MIME_TYPE, "image/jpeg")
            put(MediaStore.Images.Media.RELATIVE_PATH, "Pictures/SinemaKamera")
        }
        val uri = contentResolver.insert(MediaStore.Images.Media.EXTERNAL_CONTENT_URI, cv) ?: return toast("Dosya oluşturulamadı")
        contentResolver.openOutputStream(uri)?.use { it.write(bytes) }
        toast("Fotoğraf kaydedildi: Pictures/SinemaKamera")
    }

    /* ---------- Kayıt ---------- */

    @Suppress("DEPRECATION")
    private fun startRec() {
        if (cam == null) return
        audioStop()
        val cv = ContentValues().apply {
            put(MediaStore.Video.Media.DISPLAY_NAME, "SK_" + System.currentTimeMillis() + ".mp4")
            put(MediaStore.Video.Media.MIME_TYPE, "video/mp4")
            put(MediaStore.Video.Media.RELATIVE_PATH, "Movies/SinemaKamera")
        }
        val uri = contentResolver.insert(MediaStore.Video.Media.EXTERNAL_CONTENT_URI, cv)
        if (uri == null) { toast("Dosya oluşturulamadı"); audioStart(); return }
        pfd = contentResolver.openFileDescriptor(uri, "w")
        val r = if (Build.VERSION.SDK_INT >= 31) MediaRecorder(this) else MediaRecorder()
        val base = (if (vSize.width * vSize.height > 4_000_000) 60 else 40) * fps / 30 * 1_000_000
        val bps = avc?.bitrateRange?.clamp(base) ?: base
        try {
            r.setAudioSource(MediaRecorder.AudioSource.MIC)
            r.setVideoSource(MediaRecorder.VideoSource.SURFACE)
            r.setOutputFormat(MediaRecorder.OutputFormat.MPEG_4)
            r.setOutputFile(pfd!!.fileDescriptor)
            r.setVideoEncodingBitRate(bps)
            r.setVideoFrameRate(fps)
            r.setVideoSize(vSize.width, vSize.height)
            r.setVideoEncoder(MediaRecorder.VideoEncoder.H264)
            r.setAudioEncoder(MediaRecorder.AudioEncoder.AAC)
            r.setAudioEncodingBitRate(256_000)
            r.setAudioSamplingRate(48_000)
            r.setOrientationHint(hint())
            r.prepare()
        } catch (e: Exception) {
            toast("Kayıt hazırlanamadı: ${e.message}"); r.release(); audioStart(); return
        }
        rec = r
        recording = true
        t0 = SystemClock.elapsedRealtime()
        session?.close(); session = null
        setupJpeg(vSize.width * vSize.height)
        startSession()
    }

    private fun stopRec(restart: Boolean = true) {
        recording = false
        try { session?.stopRepeating(); session?.abortCaptures() } catch (e: Exception) {}
        try { rec?.stop() } catch (e: Exception) {}
        rec?.release(); rec = null
        pfd?.close(); pfd = null
        toast("Kaydedildi: Movies/SinemaKamera")
        if (restart) { session?.close(); session = null; setupJpeg(); startSession(); audioStart() }
    }

    /* ---------- Analiz ve özne AF ---------- */

    private fun onScope(a: ByteArray, w: Int, h: Int) {
        scopes.process(a, w, h)
        overlay.hist = scopes.hist
        overlay.wf = scopes.wf
        if (subjMode == 0 || afMode != 0 || dBusy) return
        val s = subj ?: return
        val bm = dbmp?.takeIf { it.width == w && it.height == h } ?: Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888).also { dbmp = it }
        bm.copyPixelsFromBuffer(ByteBuffer.wrap(a))
        val mode = subjMode
        val withObj = dN++ % 3 == 0
        dBusy = true
        exec.execute {
            val res = try { s.detect(bm, mode == 1 || mode == 2, withObj) } catch (e: Throwable) { null }
            ui.post { dBusy = false; if (res != null && subjMode != 0) onDetect(res) }
        }
    }

    private fun setSubjMode(m: Int) {
        if (m != 0 && subj == null) {
            subj = try { SubjectTracker(this) } catch (e: Throwable) { toast("Model yüklenemedi: ${e.message}"); null }
            if (subj == null) return
        }
        subjMode = m; lockPt = null; target = null
        overlay.others = emptyList()
        if (m != 0) { afMode = 0; tapT = null; regionUntil = 0 } else setAfRegion(null)
        update(); refreshUi()
    }

    private fun tapAt(x: Float, y: Float) {
        val r = contentRect()
        if (!r.contains(x, y)) return
        val u = (x - r.left) / r.width()
        val v = (y - r.top) / r.height()
        if (subjMode != 0) { lockPt = PointF(u, v); toast("Özne seçildi"); return }
        if (afMode == 2) { toast("MF modunda dokunarak odak kapalı"); return }
        val t = SubjectTracker.Target("Odak", u, v, 0.06f, RectF(u - .06f, v - .06f, u + .06f, v + .06f))
        tapT = t
        regionUntil = if (afMode == 0) SystemClock.uptimeMillis() + 5000 else 0L
        afRegion = regionFor(t)
        update()
        if (afMode == 1) triggerAf()
    }

    private fun onDetect(res: SubjectTracker.Result) {
        val now = SystemClock.uptimeMillis()
        val t = subj?.choose(subjMode, res, target, lockPt)
        if (t != null) {
            val o = target
            target = if (o != null) SubjectTracker.Target(
                t.label, o.x + (t.x - o.x) * .7f, o.y + (t.y - o.y) * .7f, o.half + (t.half - o.half) * .5f, t.box
            ) else t
            lastSeen = now
        } else if (now - lastSeen > 500) {
            target = null
            if (now - lastSeen > 1500) lockPt = null
        }
        overlay.others = res.boxes()
        setAfRegion(target)
    }

    private fun setAfRegion(t: SubjectTracker.Target?) {
        val n = if (t == null) null else regionFor(t)
        val o = afRegion
        if (n == null && o == null) return
        if (n != null && o != null && abs(n.x - o.x) + abs(n.y - o.y) < o.width / 10) return
        afRegion = n
        update()
    }

    /* ---------- Kodlayıcı / mod seçimi ---------- */

    private fun fpsRange(f: Int): Range<Int>? =
        ch.get(CameraCharacteristics.CONTROL_AE_AVAILABLE_TARGET_FPS_RANGES)?.filter { it.upper == f }?.maxByOrNull { it.lower }

    private fun encOk(w: Int, h: Int): Boolean {
        val v = avc ?: return true
        return v.isSizeSupported(w, h) && try { v.getSupportedFrameRatesFor(w, h).contains(fps.toDouble()) } catch (e: Exception) { true }
    }

    private fun chooseSizes(): Boolean {
        if (fpsRange(fps) == null) return false
        val map = ch.get(CameraCharacteristics.SCALER_STREAM_CONFIGURATION_MAP)!!
        val maxDur = 1_000_000_000L / fps + 500_000L
        val ok = (map.getOutputSizes(MediaRecorder::class.java) ?: emptyArray<Size>()).filter {
            map.getOutputMinFrameDuration(MediaRecorder::class.java, it) <= maxDur && encOk(it.width, it.height)
        }
        val v = when (resMode) {
            1 -> ok.firstOrNull { it.width == 3840 && it.height == 2160 }
            2 -> ok.filter { it.width * 3 == it.height * 4 && it.width * it.height <= 12_500_000 }.maxByOrNull { it.width * it.height }
            else -> ok.filter { it.width * 9 == it.height * 16 && it.width <= 1920 }.maxByOrNull { it.width }
        } ?: return false
        vSize = v
        pSize = (map.getOutputSizes(SurfaceTexture::class.java) ?: emptyArray<Size>())
            .filter { it.width.toLong() * v.height == it.height.toLong() * v.width && it.width * it.height <= 2_100_000 }
            .maxByOrNull { it.width * it.height } ?: v
        return true
    }

    private fun setupJpeg(maxArea: Int = 13_000_000) {
        jpeg?.close()
        val map = ch.get(CameraCharacteristics.SCALER_STREAM_CONFIGURATION_MAP)!!
        val js = (map.getOutputSizes(ImageFormat.JPEG) ?: emptyArray<Size>())
            .filter { it.width.toLong() * vSize.height == it.height.toLong() * vSize.width && it.width * it.height <= maxArea }
            .maxByOrNull { it.width * it.height } ?: pSize
        jpeg = ImageReader.newInstance(js.width, js.height, ImageFormat.JPEG, 2).also { r ->
            r.setOnImageAvailableListener({ rd ->
                val img = rd.acquireLatestImage() ?: return@setOnImageAvailableListener
                try {
                    val buf = img.planes[0].buffer
                    val bytes = ByteArray(buf.remaining())
                    buf.get(bytes)
                    saveJpeg(bytes)
                } finally { img.close() }
            }, bg)
        }
    }

    /* ---------- Ses ölçer ---------- */

    @SuppressLint("MissingPermission")
    private fun audioStart() {
        if (ar != null || recording) return
        try {
            val min = AudioRecord.getMinBufferSize(44100, AudioFormat.CHANNEL_IN_MONO, AudioFormat.ENCODING_PCM_16BIT)
            ar = AudioRecord(MediaRecorder.AudioSource.MIC, 44100, AudioFormat.CHANNEL_IN_MONO,
                AudioFormat.ENCODING_PCM_16BIT, max(min, 16384)).also { it.startRecording() }
        } catch (e: Exception) { ar = null }
    }

    private fun audioStop() {
        try { ar?.stop() } catch (e: Exception) {}
        ar?.release(); ar = null
    }

    private fun audioLevel(): Float {
        var amp = 0
        if (recording) amp = rec?.maxAmplitude ?: 0
        else ar?.let { a ->
            val n = a.read(abuf, 0, abuf.size, AudioRecord.READ_NON_BLOCKING)
            for (i in 0 until max(n, 0)) amp = max(amp, abs(abuf[i].toInt()))
        }
        val db = 20 * log10(max(amp, 1) / 32768.0)
        return ((db + 60) / 60).coerceIn(0.0, 1.0).toFloat()
    }

    private fun regionFor(t: SubjectTracker.Target): MeteringRectangle? {
        val a = ch.get(CameraCharacteristics.SENSOR_INFO_ACTIVE_ARRAY_SIZE) ?: return null
        if ((ch.get(CameraCharacteristics.CONTROL_MAX_REGIONS_AF) ?: 0) < 1) return null
        val rel = hint()
        val (sx, sy) = when (rel) {
            0 -> t.x to t.y
            180 -> (1 - t.x) to (1 - t.y)
            90 -> t.y to (1 - t.x)
            else -> (1 - t.y) to t.x
        }
        val side = max((t.half * (if (rel == 0 || rel == 180) a.width() else a.height())).roundToInt(), a.width() / 40)
        val cx = a.left + (sx * a.width()).roundToInt()
        val cy = a.top + (sy * a.height()).roundToInt()
        val l = (cx - side).coerceIn(a.left, a.right - 2)
        val tp = (cy - side).coerceIn(a.top, a.bottom - 2)
        return MeteringRectangle(l, tp, min(2 * side, a.right - l), min(2 * side, a.bottom - tp), MeteringRectangle.METERING_WEIGHT_MAX)
    }

    /* ---------- Destek raporu ---------- */

    private val capNames = mapOf(
        0 to "BACKWARD_COMPATIBLE", 1 to "MANUAL_SENSOR", 2 to "MANUAL_POST_PROCESSING", 3 to "RAW",
        5 to "READ_SENSOR_SETTINGS", 6 to "BURST_CAPTURE", 9 to "HIGH_SPEED_VIDEO",
        11 to "LOGICAL_MULTI_CAMERA", 18 to "TEN_BIT_DYNAMIC_RANGE", 19 to "STREAM_USE_CASE", 20 to "COLOR_SPACE_PROFILES"
    )
    private val toneNames = mapOf(0 to "CONTRAST_CURVE", 1 to "FAST", 2 to "HIGH_QUALITY", 3 to "GAMMA_VALUE", 4 to "PRESET_CURVE")
    private val profNames = mapOf(
        1L to "STANDARD", 2L to "HLG10", 4L to "HDR10", 8L to "HDR10_PLUS",
        16L to "DOLBY_VISION_10B_HDR_REF", 64L to "DOLBY_VISION_10B_HDR_OEM"
    )

    private fun supportReport(): String {
        val sb = StringBuilder()
        sb.append("Cihaz: ${Build.MANUFACTURER} ${Build.MODEL} · Android ${Build.VERSION.RELEASE} (API ${Build.VERSION.SDK_INT})\n\n")
        for (id in cm.cameraIdList) {
            val c = cm.getCameraCharacteristics(id)
            val face = when (c.get(CameraCharacteristics.LENS_FACING)) { 0 -> "ön"; 1 -> "arka"; else -> "harici" }
            val lvl = when (c.get(CameraCharacteristics.INFO_SUPPORTED_HARDWARE_LEVEL)) {
                0 -> "LIMITED"; 1 -> "FULL"; 2 -> "LEGACY"; 3 -> "LEVEL_3"; else -> "?"
            }
            val caps = c.get(CameraCharacteristics.REQUEST_AVAILABLE_CAPABILITIES)?.toList() ?: emptyList()
            val tone = c.get(CameraCharacteristics.TONEMAP_AVAILABLE_TONE_MAP_MODES)?.toList() ?: emptyList()
            val pts = c.get(CameraCharacteristics.TONEMAP_MAX_CURVE_POINTS) ?: 0
            sb.append("Kamera $id ($face) · seviye $lvl\n")
            sb.append("Yetenekler: " + caps.joinToString(", ") { capNames[it] ?: "kod $it" } + "\n")
            sb.append("Manuel pozlama: " + (if (1 in caps) "evet" else "hayır") + "\n")
            sb.append("Ton eğrisi: " + (if (2 in caps && 0 in tone) "VAR (özel eğri, en çok $pts nokta)" else "YOK") +
                " · modlar: " + tone.joinToString(", ") { toneNames[it] ?: "$it" } + "\n")
            var prof = "yok"
            if (Build.VERSION.SDK_INT >= 33) {
                val dr = c.get(CameraCharacteristics.REQUEST_AVAILABLE_DYNAMIC_RANGE_PROFILES)
                if (dr != null) prof = dr.supportedProfiles.joinToString(", ") { profNames[it] ?: "kod $it" }
            }
            sb.append("10-bit/HDR profilleri: $prof\n")
            val nr = c.get(CameraCharacteristics.NOISE_REDUCTION_AVAILABLE_NOISE_REDUCTION_MODES)?.toList() ?: emptyList()
            val ed = c.get(CameraCharacteristics.EDGE_AVAILABLE_EDGE_MODES)?.toList() ?: emptyList()
            sb.append("Gürültü azaltma modları: $nr · keskinlik modları: $ed\n")
            c.get(CameraCharacteristics.SENSOR_INFO_SENSITIVITY_RANGE)?.let { sb.append("ISO: ${it.lower}–${it.upper}\n") }
            c.get(CameraCharacteristics.SENSOR_INFO_EXPOSURE_TIME_RANGE)?.let {
                sb.append("Enstantane: 1/${(1e9 / it.lower).roundToInt()} – ${it.upper / 1_000_000} ms\n")
            }
            sb.append("AF bölgesi sayısı: ${c.get(CameraCharacteristics.CONTROL_MAX_REGIONS_AF) ?: 0}\n")
            val raw = c.get(CameraCharacteristics.SCALER_STREAM_CONFIGURATION_MAP)
                ?.getOutputSizes(ImageFormat.RAW_SENSOR)?.maxByOrNull { it.width * it.height }
            sb.append("RAW: " + (if (raw != null) "${raw.width}×${raw.height}" else "yok") + "\n")
            val ph = c.physicalCameraIds
            if (ph.isNotEmpty()) sb.append("Fiziksel kameralar: ${ph.joinToString(", ")}\n")
            sb.append("\n")
        }
        val hevc = MediaCodecList(MediaCodecList.REGULAR_CODECS).codecInfos.filter { it.isEncoder && it.supportedTypes.contains("video/hevc") }
        val profiles = hevc.flatMap { i -> i.getCapabilitiesForType("video/hevc").profileLevels.map { it.profile } }
        sb.append("HEVC kodlayıcılar: " + (if (hevc.isEmpty()) "yok" else hevc.joinToString(", ") {
            it.name + if (it.isHardwareAccelerated) " (donanım)" else " (yazılım)"
        }) + "\n")
        sb.append("HEVC Main10 (10-bit): " + (if (MediaCodecInfo.CodecProfileLevel.HEVCProfileMain10 in profiles) "var" else "yok") +
            " · HDR10 profili: " + (if (MediaCodecInfo.CodecProfileLevel.HEVCProfileMain10HDR10 in profiles) "var" else "yok") + "\n")
        return sb.toString()
    }

    private fun showSupport() {
        val report = try { supportReport() } catch (e: Throwable) { "Rapor üretilemedi: ${e.message}" }
        val body = TextView(this).apply {
            text = report; textSize = 12f; typeface = android.graphics.Typeface.MONOSPACE
            setPadding(dp(16), dp(8), dp(16), dp(8)); setTextIsSelectable(true)
        }
        AlertDialog.Builder(this).setTitle("Destek raporu")
            .setView(ScrollView(this).apply { addView(body) })
            .setPositiveButton("Kopyala") { _, _ ->
                (getSystemService(CLIPBOARD_SERVICE) as ClipboardManager).setPrimaryClip(ClipData.newPlainText("rapor", report))
                toast("Kopyalandı")
            }
            .setNegativeButton("Kapat", null)
            .show()
    }
}
