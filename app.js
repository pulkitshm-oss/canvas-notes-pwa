const printDataUrls = async (pageUrls, title = "canvas-notes-a4") => {
  if (!pageUrls || !pageUrls.length) {
    window.alert("Nothing on the canvas to export yet.");
    return;
  }

  const oldFrame = document.getElementById("pdfPrintFrame");
  if (oldFrame) oldFrame.remove();

  const frame = document.createElement("iframe");
  frame.id = "pdfPrintFrame";
  frame.style.position = "fixed";
  frame.style.right = "0";
  frame.style.bottom = "0";
  frame.style.width = "0";
  frame.style.height = "0";
  frame.style.border = "0";
  document.body.appendChild(frame);

  const doc = frame.contentWindow.document;
  doc.open();
  doc.write(
    `<!doctype html><html><head><meta charset="utf-8"><title>${title}</title>` +
    "<style>@page{size:A4 portrait;margin:0}body{margin:0}img{display:block;width:210mm;height:297mm;page-break-after:always}img:last-child{page-break-after:auto}</style>" +
    "</head><body></body></html>"
  );
  doc.close();

  for (const url of pageUrls) {
    const img = doc.createElement("img");
    await new Promise((resolve) => {
      img.onload = resolve;
      img.onerror = resolve;
      img.src = url;
      doc.body.appendChild(img);
    });
  }

  frame.contentWindow.focus();
  frame.contentWindow.print();
};

const DB_NAME = "canvas_notes_db_v1";
const STORE_STATE = "state";
const STORE_BLOBS = "blobs";
const MAX_UNDO = 40;
const MAX_IMG_DIM = 1600;

function openDB() {
  return new Promise((resolve, reject) => {
    const req = indexedDB.open(DB_NAME, 1);
    req.onupgradeneeded = () => {
      const db = req.result;
      if (!db.objectStoreNames.contains(STORE_STATE)) db.createObjectStore(STORE_STATE);
      if (!db.objectStoreNames.contains(STORE_BLOBS)) db.createObjectStore(STORE_BLOBS);
    };
    req.onsuccess = () => resolve(req.result);
    req.onerror = () => reject(req.error);
  });
}

async function dbGet(store, key) {
  const db = await openDB();
  return new Promise((resolve, reject) => {
    const tx = db.transaction(store, "readonly");
    const r = tx.objectStore(store).get(key);
    r.onsuccess = () => resolve(r.result);
    r.onerror = () => reject(r.error);
  });
}

async function dbPut(store, key, val) {
  const db = await openDB();
  return new Promise((resolve, reject) => {
    const tx = db.transaction(store, "readwrite");
    tx.objectStore(store).put(val, key);
    tx.oncomplete = () => resolve();
    tx.onerror = () => reject(tx.error);
  });
}

const appEl = document.getElementById("app");
const stage = document.getElementById("stage");
const baseCanvas = document.getElementById("baseCanvas");
const activeCanvas = document.getElementById("activeCanvas");
const bctx = baseCanvas.getContext("2d");
const actx = activeCanvas.getContext("2d");

let items = new Array();
let bg = "dotted";
let dock = "dock-top";
let tool = "pen";
let dashed = false;
let autoShape = true;
let strokeWidth = 3;
let color = "#1f2328";
let cam = { x: 0, y: 0, z: 1 };
let dpr = Math.min(window.devicePixelRatio || 1, 2);

const bitmapCache = new Map();
const undoStack = new Array();
const redoStack = new Array();
let clipboard = null;
let selection = null;

const pointers = new Map();
let pinchState = null;
let currentStroke = null;
let pendingTouch = null;
let holdTimer = null;
let snappedPreview = null;
let dragMode = null;
let baseDirty = true;
let activeDirty = true;
let rafId = null;

function uid() {
  return Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
}
function toWorld(sx, sy) {
  return { x: (sx - cam.x) / cam.z, y: (sy - cam.y) / cam.z };
}
function stagePoint(e) {
  const r = stage.getBoundingClientRect();
  return { x: e.clientX - r.left, y: e.clientY - r.top };
}
function clone(v) {
  return JSON.parse(JSON.stringify(v));
}
function pushUndo(entry) {
  undoStack.push(entry);
  if (undoStack.length > MAX_UNDO) undoStack.shift();
  redoStack.length = 0;
}
function saveState() {
  dbPut(STORE_STATE, "doc", { items, bg, dock, cam }).catch(() => {});
}
function computeBBox(item) {
  if (item.type === "stroke" || item.type === "highlight") {
    let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
    for (const p of item.pts) {
      if (p.x < minX) minX = p.x;
      if (p.y < minY) minY = p.y;
      if (p.x > maxX) maxX = p.x;
      if (p.y > maxY) maxY = p.y;
    }
    const pad = (item.width || 3) + 4;
    item.bbox = { minX: minX - pad, minY: minY - pad, maxX: maxX + pad, maxY: maxY + pad };
  } else if (item.type === "line") {
    const pad = (item.width || 3) + 4;
    item.bbox = {
      minX: Math.min(item.x1, item.x2) - pad,
      minY: Math.min(item.y1, item.y2) - pad,
      maxX: Math.max(item.x1, item.x2) + pad,
      maxY: Math.max(item.y1, item.y2) + pad
    };
  } else if (item.type === "rect" || item.type === "image" || item.type === "table") {
    const pad = 4;
    item.bbox = {
      minX: Math.min(item.x, item.x + item.w) - pad,
      minY: Math.min(item.y, item.y + item.h) - pad,
      maxX: Math.max(item.x, item.x + item.w) + pad,
      maxY: Math.max(item.y, item.y + item.h) + pad
    };
  } else if (item.type === "circle") {
    const pad = (item.width || 3) + 4;
    item.bbox = {
      minX: item.cx - item.rx - pad,
      minY: item.cy - item.ry - pad,
      maxX: item.cx + item.rx + pad,
      maxY: item.cy + item.ry + pad
    };
  } else if (item.type === "text") {
    const lines = (item.text || "").split("\n");
    const maxLen = Math.max(1, ...lines.map((l) => l.length));
    const fs = item.size || 18;
    item.bbox = {
      minX: item.x - 2,
      minY: item.y - 2,
      maxX: item.x + maxLen * fs * 0.62 + 8,
      maxY: item.y + lines.length * fs * 1.3 + 4
    };
  }
  return item.bbox;
}

function boxesOverlap(a, b) {
  return a.minX <= b.maxX && a.maxX >= b.minX && a.minY <= b.maxY && a.maxY >= b.minY;
}

function detectShape(pts, meta) {
  if (pts.length < 4) return null;
  const first = pts.at(0);
  const last = pts.at(-1);
  let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity, pathLen = 0;
  for (let i = 0; i < pts.length; i++) {
    const p = pts.at(i);
    if (p.x < minX) minX = p.x;
    if (p.y < minY) minY = p.y;
    if (p.x > maxX) maxX = p.x;
    if (p.y > maxY) maxY = p.y;
    if (i > 0) {
      const prev = pts.at(i - 1);
      pathLen += Math.hypot(p.x - prev.x, p.y - prev.y);
    }
  }
  const direct = Math.hypot(last.x - first.x, last.y - first.y);
  if (pathLen > 24 && direct / pathLen > 0.91) {
    const s = Object.assign({ id: uid(), type: "line", x1: first.x, y1: first.y, x2: last.x, y2: last.y }, meta);
    computeBBox(s);
    return s;
  }
  const w = maxX - minX, h = maxY - minY;
  const diag = Math.hypot(w, h);
  if (w < 16 || h < 16 || direct > diag * 0.35) return null;

  const cx = (minX + maxX) / 2, cy = (minY + maxY) / 2;
  const rx = w / 2, ry = h / 2;
  let ellipseErr = 0, rectErr = 0;
  for (const p of pts) {
    ellipseErr += Math.abs(Math.hypot((p.x - cx) / rx, (p.y - cy) / ry) - 1);
    const de = Math.min(Math.abs(p.x - minX), Math.abs(p.x - maxX), Math.abs(p.y - minY), Math.abs(p.y - maxY));
    rectErr += de / Math.max(rx, ry);
  }
  ellipseErr /= pts.length;
  rectErr /= pts.length;

  if (ellipseErr < 0.22 && ellipseErr <= rectErr * 1.15) {
    const s = Object.assign({ id: uid(), type: "circle", cx, cy, rx, ry }, meta);
    computeBBox(s);
    return s;
  }
  if (rectErr < 0.2) {
    const s = Object.assign({ id: uid(), type: "rect", x: minX, y: minY, w, h }, meta);
    computeBBox(s);
    return s;
  }
  return null;
}

function drawBackground(ctx, vw, vh) {
  ctx.fillStyle = "#ffffff";
  ctx.fillRect(0, 0, vw, vh);
  if (bg === "plain") return;
  const step = 28;
  const startX = Math.floor(-cam.x / cam.z / step) * step;
  const endX = startX + vw / cam.z + step * 2;
  const startY = Math.floor(-cam.y / cam.z / step) * step;
  const endY = startY + vh / cam.z + step * 2;

  ctx.save();
  ctx.translate(cam.x, cam.y);
  ctx.scale(cam.z, cam.z);
  if (bg === "dotted") {
    ctx.fillStyle = "#c9d1d9";
    const r = Math.max(1.2, 1.5 / Math.sqrt(cam.z));
    for (let x = startX; x <= endX; x += step) {
      for (let y = startY; y <= endY; y += step) {
        ctx.fillRect(x - r / 2, y - r / 2, r, r);
      }
    }
  } else if (bg === "lined" || bg === "grid") {
    ctx.strokeStyle = "#e6ebf1";
    ctx.lineWidth = 1 / cam.z;
    ctx.beginPath();
    for (let y = startY; y <= endY; y += step) {
      ctx.moveTo(startX, y);
      ctx.lineTo(endX, y);
    }
    if (bg === "grid") {
      for (let x = startX; x <= endX; x += step) {
        ctx.moveTo(x, startY);
        ctx.lineTo(x, endY);
      }
    }
    ctx.stroke();
  }
  ctx.restore();
}
function drawItem(ctx, item) {
  ctx.save();
  const dashArr = item.dashed
    ? Array.of(Math.max(6, (item.width || 3) * 3), Math.max(4, (item.width || 3) * 2))
    : new Array();
  ctx.setLineDash(dashArr);
  ctx.lineCap = "round";
  ctx.lineJoin = "round";

  if (item.type === "stroke" || item.type === "highlight") {
    if (!item.pts.length) { ctx.restore(); return; }
    ctx.globalAlpha = item.type === "highlight" ? 0.32 : 1;
    ctx.strokeStyle = item.color;
    ctx.lineWidth = item.width;
    ctx.beginPath();
    const p0 = item.pts.at(0);
    ctx.moveTo(p0.x, p0.y);
    for (let i = 1; i < item.pts.length; i++) {
      const pi = item.pts.at(i);
      ctx.lineTo(pi.x, pi.y);
    }
    if (item.pts.length === 1) ctx.lineTo(p0.x + 0.1, p0.y);
    ctx.stroke();
  } else if (item.type === "line") {
    ctx.strokeStyle = item.color;
    ctx.lineWidth = item.width;
    ctx.beginPath();
    ctx.moveTo(item.x1, item.y1);
    ctx.lineTo(item.x2, item.y2);
    ctx.stroke();
  } else if (item.type === "rect") {
    ctx.strokeStyle = item.color;
    ctx.lineWidth = item.width;
    ctx.strokeRect(item.x, item.y, item.w, item.h);
  } else if (item.type === "circle") {
    ctx.strokeStyle = item.color;
    ctx.lineWidth = item.width;
    ctx.beginPath();
    ctx.ellipse(item.cx, item.cy, Math.max(1, Math.abs(item.rx)), Math.max(1, Math.abs(item.ry)), 0, 0, Math.PI * 2);
    ctx.stroke();
  } else if (item.type === "text") {
    ctx.setLineDash(new Array());
    ctx.fillStyle = item.color || "#1f2328";
    const fs = item.size || 18;
    ctx.font = `${fs}px system-ui, sans-serif`;
    ctx.textBaseline = "top";
    (item.text || "").split("\n").forEach((line, idx) => {
      ctx.fillText(line, item.x, item.y + idx * fs * 1.3);
    });
  } else if (item.type === "image") {
    ctx.setLineDash(new Array());
    const bmp = bitmapCache.get(item.blobId);
    if (bmp) {
      ctx.drawImage(bmp, item.x, item.y, item.w, item.h);
    } else {
      ctx.strokeStyle = "#8c959f";
      ctx.strokeRect(item.x, item.y, item.w, item.h);
      ensureBitmap(item.blobId);
    }
  } else if (item.type === "table") {
    ctx.setLineDash(new Array());
    ctx.strokeStyle = item.color || "#1f2328";
    ctx.lineWidth = 1.5;
    ctx.strokeRect(item.x, item.y, item.w, item.h);
    const cw = item.w / item.cols;
    const ch = item.h / item.rows;
    ctx.beginPath();
    for (let c = 1; c < item.cols; c++) {
      ctx.moveTo(item.x + c * cw, item.y);
      ctx.lineTo(item.x + c * cw, item.y + item.h);
    }
    for (let r = 1; r < item.rows; r++) {
      ctx.moveTo(item.x, item.y + r * ch);
      ctx.lineTo(item.x + item.w, item.y + r * ch);
    }
    ctx.stroke();
    ctx.fillStyle = "#1f2328";
    const fs = Math.max(11, Math.min(16, ch * 0.42));
    ctx.font = `${fs}px system-ui, sans-serif`;
    ctx.textBaseline = "middle";
    for (let r = 0; r < item.rows; r++) {
      const rowArr = item.cells && item.cells.at(r);
      for (let c = 0; c < item.cols; c++) {
        const val = (rowArr && rowArr.at(c)) || "";
        if (val) ctx.fillText(val, item.x + c * cw + 6, item.y + r * ch + ch / 2, Math.max(8, cw - 10));
      }
    }
  }
  ctx.restore();
}
async function ensureBitmap(blobId) {
  if (bitmapCache.has(blobId)) return;
  bitmapCache.set(blobId, null);
  const blob = await dbGet(STORE_BLOBS, blobId);
  if (!blob) return;
  const bmp = await createImageBitmap(blob);
  bitmapCache.set(blobId, bmp);
  baseDirty = true;
  scheduleRender();
}

function resizeCanvases() {
  const r = stage.getBoundingClientRect();
  dpr = Math.min(window.devicePixelRatio || 1, 2);
  const w = Math.max(1, Math.round(r.width * dpr));
  const h = Math.max(1, Math.round(r.height * dpr));
  if (baseCanvas.width !== w || baseCanvas.height !== h) {
    baseCanvas.width = activeCanvas.width = w;
    baseCanvas.height = activeCanvas.height = h;
  }
  baseDirty = true;
  activeDirty = true;
  scheduleRender();
}

function scheduleRender() {
  if (rafId !== null) return;
  rafId = requestAnimationFrame(() => {
    rafId = null;
    const vw = baseCanvas.width / dpr;
    const vh = baseCanvas.height / dpr;
    if (baseDirty) {
      baseDirty = false;
      bctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      drawBackground(bctx, vw, vh);
      const viewBox = {
        minX: -cam.x / cam.z - 40,
        minY: -cam.y / cam.z - 40,
        maxX: (vw - cam.x) / cam.z + 40,
        maxY: (vh - cam.y) / cam.z + 40
      };
      bctx.save();
      bctx.translate(cam.x, cam.y);
      bctx.scale(cam.z, cam.z);
      for (const it of items) {
        if (it.type === "highlight" && boxesOverlap(it.bbox || computeBBox(it), viewBox)) drawItem(bctx, it);
      }
      for (const it of items) {
        if (it.type !== "highlight" && boxesOverlap(it.bbox || computeBBox(it), viewBox)) drawItem(bctx, it);
      }
      bctx.restore();
    }
    if (activeDirty) {
      activeDirty = false;
      actx.setTransform(dpr, 0, 0, dpr, 0, 0);
      actx.clearRect(0, 0, vw, vh);
      actx.save();
      actx.translate(cam.x, cam.y);
      actx.scale(cam.z, cam.z);
      if (snappedPreview) drawItem(actx, snappedPreview);
      else if (currentStroke) drawItem(actx, currentStroke);
      if (selection) {
        actx.strokeStyle = "#0969da";
        actx.lineWidth = 1.5 / cam.z;
        actx.setLineDash(Array.of(6 / cam.z, 4 / cam.z));
        actx.strokeRect(selection.x, selection.y, selection.w, selection.h);
        actx.setLineDash(new Array());
        const hs = 12 / cam.z;
        actx.fillStyle = "#0969da";
        actx.fillRect(selection.x + selection.w - hs / 2, selection.y + selection.h - hs / 2, hs, hs);
      }
      actx.restore();
    }
  });
}
function distToSegment(p, a, b) {
  const dx = b.x - a.x, dy = b.y - a.y;
  const lenSq = dx * dx + dy * dy;
  if (lenSq === 0) return Math.hypot(p.x - a.x, p.y - a.y);
  const t = Math.max(0, Math.min(1, ((p.x - a.x) * dx + (p.y - a.y) * dy) / lenSq));
  return Math.hypot(p.x - (a.x + t * dx), p.y - (a.y + t * dy));
}

function hitEraser(wp, rad) {
  const box = { minX: wp.x - rad, minY: wp.y - rad, maxX: wp.x + rad, maxY: wp.y + rad };
  const removed = new Array();
  items = items.filter((it) => {
    const bb = it.bbox || computeBBox(it);
    if (!boxesOverlap(bb, box)) return true;
    if (it.type === "stroke" || it.type === "highlight") {
      for (let i = 1; i < it.pts.length; i++) {
        if (distToSegment(wp, it.pts.at(i - 1), it.pts.at(i)) <= rad + (it.width || 3) / 2) {
          removed.push(it);
          return false;
        }
      }
      const first = it.pts.at(0);
      if (it.pts.length === 1 && Math.hypot(wp.x - first.x, wp.y - first.y) <= rad + 4) {
        removed.push(it);
        return false;
      }
      return true;
    }
    removed.push(it);
    return false;
  });
  if (removed.length) {
    pushUndo({ kind: "remove", items: removed });
    baseDirty = true;
    saveState();
    scheduleRender();
  }
}

function scaleItem(it, ox, oy, sx, sy) {
  if (it.type === "stroke" || it.type === "highlight") {
    it.pts.forEach((p) => { p.x = ox + (p.x - ox) * sx; p.y = oy + (p.y - oy) * sy; });
    it.width = Math.max(1, it.width * ((Math.abs(sx) + Math.abs(sy)) / 2));
  } else if (it.type === "line") {
    it.x1 = ox + (it.x1 - ox) * sx; it.y1 = oy + (it.y1 - oy) * sy;
    it.x2 = ox + (it.x2 - ox) * sx; it.y2 = oy + (it.y2 - oy) * sy;
  } else if (it.type === "rect" || it.type === "image" || it.type === "table") {
    it.x = ox + (it.x - ox) * sx; it.y = oy + (it.y - oy) * sy;
    it.w *= sx; it.h *= sy;
  } else if (it.type === "circle") {
    it.cx = ox + (it.cx - ox) * sx; it.cy = oy + (it.cy - oy) * sy;
    it.rx *= Math.abs(sx); it.ry *= Math.abs(sy);
  } else if (it.type === "text") {
    it.x = ox + (it.x - ox) * sx; it.y = oy + (it.y - oy) * sy;
    it.size = Math.max(8, (it.size || 18) * ((Math.abs(sx) + Math.abs(sy)) / 2));
  }
  computeBBox(it);
}

function moveItem(it, dx, dy) {
  if (it.type === "stroke" || it.type === "highlight") {
    it.pts.forEach((p) => { p.x += dx; p.y += dy; });
  } else if (it.type === "line") {
    it.x1 += dx; it.y1 += dy; it.x2 += dx; it.y2 += dy;
  } else if (it.type === "rect" || it.type === "image" || it.type === "table" || it.type === "text") {
    it.x += dx; it.y += dy;
  } else if (it.type === "circle") {
    it.cx += dx; it.cy += dy;
  }
  computeBBox(it);
}

function resetHoldTimer() {
  clearTimeout(holdTimer);
  snappedPreview = null;
  if (!autoShape || !currentStroke || currentStroke.type !== "stroke") return;
  holdTimer = setTimeout(() => {
    if (!currentStroke) return;
    const meta = { color: currentStroke.color, width: currentStroke.width, dashed: currentStroke.dashed };
    snappedPreview = detectShape(currentStroke.pts, meta);
    activeDirty = true;
    scheduleRender();
  }, 250);
}
function beginSinglePointer(sp) {
  const wp = toWorld(sp.x, sp.y);
  if (tool === "pan") { dragMode = { kind: "pan", last: sp }; return; }
  if (tool === "eraser") { dragMode = { kind: "erase" }; hitEraser(wp, 12 / cam.z); return; }
  if (tool === "text") {
    const txt = window.prompt("Enter text:");
    if (txt && txt.trim()) {
      const it = { id: uid(), type: "text", x: wp.x, y: wp.y, text: txt, color, size: Math.max(14, strokeWidth * 5) };
      computeBBox(it);
      items.push(it);
      pushUndo({ kind: "add", items: Array.of(it) });
      baseDirty = true;
      saveState();
      scheduleRender();
    }
    return;
  }
  if (tool === "select") {
    if (selection) {
      const hx = selection.x + selection.w, hy = selection.y + selection.h;
      if (Math.hypot(wp.x - hx, wp.y - hy) <= 18 / cam.z && selection.ids.length) {
        dragMode = { kind: "scaleSel", sel0: clone(selection), before: items.filter((i) => selection.ids.includes(i.id)).map(clone) };
        return;
      }
      if (wp.x >= selection.x && wp.x <= selection.x + selection.w && wp.y >= selection.y && wp.y <= selection.y + selection.h && selection.ids.length) {
        dragMode = { kind: "moveSel", last: wp, before: items.filter((i) => selection.ids.includes(i.id)).map(clone) };
        return;
      }
    }
    const hitTable = items.slice().reverse().find((it) => it.type === "table" && boxesOverlap(it.bbox || computeBBox(it), { minX: wp.x, minY: wp.y, maxX: wp.x, maxY: wp.y }));
    if (hitTable) {
      const c = Math.min(hitTable.cols - 1, Math.max(0, Math.floor(((wp.x - hitTable.x) / hitTable.w) * hitTable.cols)));
      const r = Math.min(hitTable.rows - 1, Math.max(0, Math.floor(((wp.y - hitTable.y) / hitTable.h) * hitTable.rows)));
      const rowArr = hitTable.cells.at(r);
      const prev = (rowArr && rowArr.at(c)) || "";
      const next = window.prompt(`Cell (Row ${r + 1}, Col ${c + 1}):`, prev);
      if (next !== null && next !== prev) {
        const before = clone(hitTable);
        rowArr.splice(c, 1, next);
        pushUndo({ kind: "replace", before: Array.of(before), after: Array.of(clone(hitTable)) });
        baseDirty = true;
        saveState();
        scheduleRender();
        return;
      }
    }
    selection = { x: wp.x, y: wp.y, w: 0, h: 0, ids: new Array() };
    dragMode = { kind: "boxSel", origin: wp };
    activeDirty = true;
    scheduleRender();
    return;
  }
  if (tool === "pen" || tool === "highlighter") {
    currentStroke = {
      id: uid(),
      type: tool === "highlighter" ? "highlight" : "stroke",
      color,
      width: tool === "highlighter" ? Math.max(14, strokeWidth * 4) : strokeWidth,
      dashed,
      pts: Array.of(wp)
    };
    activeDirty = true;
    scheduleRender();
    return;
  }
  if (tool === "line" || tool === "rect" || tool === "circle") {
    dragMode = { kind: "shape", origin: wp };
    currentStroke =
      tool === "line"
        ? { id: uid(), type: "line", x1: wp.x, y1: wp.y, x2: wp.x, y2: wp.y, color, width: strokeWidth, dashed }
        : tool === "rect"
        ? { id: uid(), type: "rect", x: wp.x, y: wp.y, w: 0, h: 0, color, width: strokeWidth, dashed }
        : { id: uid(), type: "circle", cx: wp.x, cy: wp.y, rx: 1, ry: 1, color, width: strokeWidth, dashed };
    activeDirty = true;
    scheduleRender();
  }
}
activeCanvas.addEventListener("pointerdown", (e) => {
  e.preventDefault();
  activeCanvas.setPointerCapture(e.pointerId);
  const sp = stagePoint(e);
  pointers.set(e.pointerId, sp);

  if (pointers.size === 2) {
    clearTimeout(holdTimer);
    pendingTouch = null;
    currentStroke = null;
    snappedPreview = null;
    dragMode = null;
    const vals = Array.from(pointers.values());
    const a = vals.at(0), b = vals.at(1);
    pinchState = {
      dist: Math.max(1, Math.hypot(b.x - a.x, b.y - a.y)),
      mid: { x: (a.x + b.x) / 2, y: (a.y + b.y) / 2 },
      cam: { x: cam.x, y: cam.y, z: cam.z }
    };
    activeDirty = true;
    scheduleRender();
    return;
  }
  if (pointers.size > 2) return;

  if (e.pointerType === "touch" && (tool === "pen" || tool === "highlighter")) {
    pendingTouch = {
      id: e.pointerId,
      start: sp,
      timer: setTimeout(() => {
        if (pendingTouch && pendingTouch.id === e.pointerId && pointers.size === 1) {
          const p0 = pendingTouch.start;
          pendingTouch = null;
          beginSinglePointer(p0);
        }
      }, 35)
    };
  } else {
    beginSinglePointer(sp);
  }
});

activeCanvas.addEventListener("pointermove", (e) => {
  if (!pointers.has(e.pointerId)) return;
  const sp = stagePoint(e);
  pointers.set(e.pointerId, sp);

  if (pinchState && pointers.size === 2) {
    const vals = Array.from(pointers.values());
    const a = vals.at(0), b = vals.at(1);
    const dist = Math.max(1, Math.hypot(b.x - a.x, b.y - a.y));
    const mid = { x: (a.x + b.x) / 2, y: (a.y + b.y) / 2 };
    const newZ = Math.min(5, Math.max(0.25, pinchState.cam.z * (dist / pinchState.dist)));
    const wx = (pinchState.mid.x - pinchState.cam.x) / pinchState.cam.z;
    const wy = (pinchState.mid.y - pinchState.cam.y) / pinchState.cam.z;
    cam.z = newZ;
    cam.x = mid.x - wx * newZ;
    cam.y = mid.y - wy * newZ;
    baseDirty = true;
    activeDirty = true;
    scheduleRender();
    return;
  }

  if (pendingTouch && pendingTouch.id === e.pointerId) {
    if (Math.hypot(sp.x - pendingTouch.start.x, sp.y - pendingTouch.start.y) >= 4) {
      clearTimeout(pendingTouch.timer);
      const p0 = pendingTouch.start;
      pendingTouch = null;
      beginSinglePointer(p0);
    } else {
      return;
    }
  }
  const wp = toWorld(sp.x, sp.y);
  if (dragMode && dragMode.kind === "pan") {
    cam.x += sp.x - dragMode.last.x;
    cam.y += sp.y - dragMode.last.y;
    dragMode.last = sp;
    baseDirty = true;
    activeDirty = true;
    scheduleRender();
  } else if (dragMode && dragMode.kind === "erase") {
    hitEraser(wp, 12 / cam.z);
  } else if (currentStroke && (currentStroke.type === "stroke" || currentStroke.type === "highlight")) {
    currentStroke.pts.push(wp);
    resetHoldTimer();
    activeDirty = true;
    scheduleRender();
  } else if (dragMode && dragMode.kind === "shape" && currentStroke) {
    const o = dragMode.origin;
    if (currentStroke.type === "line") {
      currentStroke.x2 = wp.x;
      currentStroke.y2 = wp.y;
    } else if (currentStroke.type === "rect") {
      currentStroke.x = Math.min(o.x, wp.x);
      currentStroke.y = Math.min(o.y, wp.y);
      currentStroke.w = Math.abs(wp.x - o.x);
      currentStroke.h = Math.abs(wp.y - o.y);
    } else if (currentStroke.type === "circle") {
      currentStroke.cx = (o.x + wp.x) / 2;
      currentStroke.cy = (o.y + wp.y) / 2;
      currentStroke.rx = Math.max(1, Math.abs(wp.x - o.x) / 2);
      currentStroke.ry = Math.max(1, Math.abs(wp.y - o.y) / 2);
    }
    activeDirty = true;
    scheduleRender();
  } else if (dragMode && dragMode.kind === "boxSel" && selection) {
    const o = dragMode.origin;
    selection.x = Math.min(o.x, wp.x);
    selection.y = Math.min(o.y, wp.y);
    selection.w = Math.abs(wp.x - o.x);
    selection.h = Math.abs(wp.y - o.y);
    activeDirty = true;
    scheduleRender();
  } else if (dragMode && dragMode.kind === "moveSel" && selection) {
    const dx = wp.x - dragMode.last.x, dy = wp.y - dragMode.last.y;
    dragMode.last = wp;
    selection.x += dx;
    selection.y += dy;
    items.forEach((it) => { if (selection.ids.includes(it.id)) moveItem(it, dx, dy); });
    baseDirty = true;
    activeDirty = true;
    scheduleRender();
  } else if (dragMode && dragMode.kind === "scaleSel" && selection) {
    const s0 = dragMode.sel0;
    const sx = Math.max(0.15, (wp.x - s0.x) / Math.max(10, s0.w));
    const sy = Math.max(0.15, (wp.y - s0.y) / Math.max(10, s0.h));
    selection.w = s0.w * sx;
    selection.h = s0.h * sy;
    dragMode.before.forEach((orig) => {
      const target = items.find((i) => i.id === orig.id);
      if (!target) return;
      Object.assign(target, clone(orig));
      scaleItem(target, s0.x, s0.y, sx, sy);
    });
    baseDirty = true;
    activeDirty = true;
    scheduleRender();
  }
});
function finishPointer(e) {
  if (!pointers.has(e.pointerId)) return;
  pointers.delete(e.pointerId);
  clearTimeout(holdTimer);

  if (pendingTouch && pendingTouch.id === e.pointerId) {
    clearTimeout(pendingTouch.timer);
    const p0 = pendingTouch.start;
    pendingTouch = null;
    beginSinglePointer(p0);
  }
  if (pinchState) {
    if (pointers.size < 2) { pinchState = null; saveState(); }
    return;
  }
  if (currentStroke) {
    const finalItem = snappedPreview || currentStroke;
    snappedPreview = null;
    currentStroke = null;
    computeBBox(finalItem);
    items.push(finalItem);
    pushUndo({ kind: "add", items: Array.of(finalItem) });
    baseDirty = true;
    activeDirty = true;
    saveState();
    scheduleRender();
  } else if (dragMode && dragMode.kind === "boxSel" && selection) {
    const box = { minX: selection.x, minY: selection.y, maxX: selection.x + selection.w, maxY: selection.y + selection.h };
    selection.ids = items.filter((it) => boxesOverlap(it.bbox || computeBBox(it), box)).map((it) => it.id);
    if (!selection.ids.length) selection = null;
    activeDirty = true;
    scheduleRender();
  } else if (dragMode && (dragMode.kind === "moveSel" || dragMode.kind === "scaleSel") && selection) {
    pushUndo({ kind: "replace", before: dragMode.before, after: items.filter((i) => selection.ids.includes(i.id)).map(clone) });
    saveState();
  } else if (dragMode && dragMode.kind === "pan") {
    saveState();
  }
  dragMode = null;
}

activeCanvas.addEventListener("pointerup", finishPointer);
activeCanvas.addEventListener("pointercancel", finishPointer);

document.querySelectorAll("button.tool").forEach((btn) => {
  btn.onclick = () => {
    tool = btn.dataset.tool;
    document.querySelectorAll("button.tool").forEach((b) => b.classList.toggle("active", b === btn));
    if (tool !== "select") { selection = null; activeDirty = true; scheduleRender(); }
  };
});

document.getElementById("dashBtn").onclick = (e) => {
  dashed = !dashed;
  e.currentTarget.textContent = dashed ? "Dash: On" : "Dash: Off";
  e.currentTarget.classList.toggle("active", dashed);
};
document.getElementById("autoShapeBtn").onclick = (e) => {
  autoShape = !autoShape;
  e.currentTarget.classList.toggle("active", autoShape);
};
document.getElementById("sizeInput").oninput = (e) => { strokeWidth = Number(e.target.value); };
document.getElementById("colorInput").oninput = (e) => { color = e.target.value; };
document.getElementById("bgSelect").onchange = (e) => {
  bg = e.target.value;
  baseDirty = true;
  saveState();
  scheduleRender();
};
document.getElementById("dockSelect").onchange = (e) => {
  appEl.classList.remove("dock-top", "dock-bottom", "dock-left", "dock-right");
  dock = e.target.value;
  appEl.classList.add(dock);
  saveState();
  resizeCanvases();
};
document.getElementById("focusBtn").onclick = () => {
  appEl.classList.toggle("focus");
  resizeCanvases();
};
const imgInput = document.getElementById("imgInput");
document.getElementById("imgBtn").onclick = () => imgInput.click();
imgInput.onchange = async () => {
  const file = imgInput.files && imgInput.files.item(0);
  imgInput.value = "";
  if (!file) return;
  let storedBlob = file, natW = 320, natH = 220;
  try {
    const bmp = await createImageBitmap(file);
    natW = bmp.width;
    natH = bmp.height;
    const keepOriginal = file.type === "image/gif" || file.type === "image/svg+xml";
    if (!keepOriginal && Math.max(natW, natH) > MAX_IMG_DIM) {
      const scale = MAX_IMG_DIM / Math.max(natW, natH);
      const off = document.createElement("canvas");
      off.width = Math.round(natW * scale);
      off.height = Math.round(natH * scale);
      off.getContext("2d").drawImage(bmp, 0, 0, off.width, off.height);
      bmp.close();
      storedBlob = (await new Promise((res) => off.toBlob(res, "image/webp", 0.85))) || file;
      natW = off.width;
      natH = off.height;
    } else {
      bmp.close();
    }
  } catch (_) {}
  const blobId = uid();
  await dbPut(STORE_BLOBS, blobId, storedBlob);
  await ensureBitmap(blobId);
  const center = toWorld(stage.clientWidth / 2, stage.clientHeight / 2);
  const drawW = Math.min(340, natW);
  const drawH = drawW * (natH / Math.max(1, natW));
  const it = { id: uid(), type: "image", blobId, x: center.x - drawW / 2, y: center.y - drawH / 2, w: drawW, h: drawH };
  computeBBox(it);
  items.push(it);
  selection = { x: it.x, y: it.y, w: it.w, h: it.h, ids: Array.of(it.id) };
  pushUndo({ kind: "add", items: Array.of(it) });
  baseDirty = true;
  activeDirty = true;
  saveState();
  scheduleRender();
};
document.getElementById("tableBtn").onclick = () => {
  const rows = Math.max(1, Math.min(20, Number(window.prompt("Rows (1-20):", "3")) || 0));
  const cols = Math.max(1, Math.min(12, Number(window.prompt("Columns (1-12):", "3")) || 0));
  if (!rows || !cols) return;
  const center = toWorld(stage.clientWidth / 2, stage.clientHeight / 2);
  const w = cols * 100, h = rows * 38;
  const cells = Array.from({ length: rows }, () => Array.from({ length: cols }, () => ""));
  const it = { id: uid(), type: "table", x: center.x - w / 2, y: center.y - h / 2, w, h, rows, cols, cells, color };
  computeBBox(it);
  items.push(it);
  selection = { x: it.x, y: it.y, w: it.w, h: it.h, ids: Array.of(it.id) };
  pushUndo({ kind: "add", items: Array.of(it) });
  baseDirty = true;
  activeDirty = true;
  saveState();
  scheduleRender();
};

document.getElementById("copyBtn").onclick = () => {
  if (!selection || !selection.ids.length) return;
  clipboard = items.filter((i) => selection.ids.includes(i.id)).map(clone);
};
document.getElementById("pasteBtn").onclick = () => {
  if (!clipboard || !clipboard.length) return;
  const copies = clipboard.map((orig) => {
    const c = clone(orig);
    c.id = uid();
    moveItem(c, 24 / cam.z, 24 / cam.z);
    return c;
  });
  items.push(...copies);
  pushUndo({ kind: "add", items: copies });
  baseDirty = true;
  saveState();
  scheduleRender();
};

function applyUndoEntry(entry, reverse) {
  if (entry.kind === "add") {
    if (reverse) {
      const ids = new Set(entry.items.map((i) => i.id));
      items = items.filter((i) => !ids.has(i.id));
    } else {
      items.push(...entry.items.map(clone));
    }
  } else if (entry.kind === "remove") {
    if (reverse) {
      items.push(...entry.items.map(clone));
    } else {
      const ids = new Set(entry.items.map((i) => i.id));
      items = items.filter((i) => !ids.has(i.id));
    }
  } else if (entry.kind === "replace") {
    const src = reverse ? entry.before : entry.after;
    src.forEach((snap) => {
      const idx = items.findIndex((i) => i.id === snap.id);
      if (idx >= 0) items.splice(idx, 1, clone(snap));
    });
  }
  baseDirty = true;
  activeDirty = true;
  saveState();
  scheduleRender();
}

document.getElementById("undoBtn").onclick = () => {
  const e = undoStack.pop();
  if (!e) return;
  redoStack.push(e);
  applyUndoEntry(e, true);
};
document.getElementById("redoBtn").onclick = () => {
  const e = redoStack.pop();
  if (!e) return;
  undoStack.push(e);
  applyUndoEntry(e, false);
};
document.getElementById("clearBtn").onclick = () => {
  if (!items.length || !window.confirm("Clear entire canvas?")) return;
  pushUndo({ kind: "remove", items: items.map(clone) });
  items = new Array();
  selection = null;
  baseDirty = true;
  activeDirty = true;
  saveState();
  scheduleRender();
};

window.addEventListener("resize", resizeCanvases);

(async () => {
  const saved = await dbGet(STORE_STATE, "doc").catch(() => null);
  if (saved) {
    items = saved.items || new Array();
    bg = saved.bg || "dotted";
    dock = saved.dock || "dock-top";
    cam = saved.cam || { x: 0, y: 0, z: 1 };
    document.getElementById("bgSelect").value = bg;
    document.getElementById("dockSelect").value = dock;
    appEl.classList.remove("dock-top", "dock-bottom", "dock-left", "dock-right");
    appEl.classList.add(dock);
  }
  resizeCanvases();
})();

if ("serviceWorker" in navigator) {
  navigator.serviceWorker.register("./sw.js");
}
document.getElementById("pdfBtn").onclick = () => {
  if (!items.length) {
    window.alert("Nothing on the canvas to export yet.");
    return;
  }
  let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
  for (const it of items) {
    const bb = it.bbox || computeBBox(it);
    if (bb.minX < minX) minX = bb.minX;
    if (bb.minY < minY) minY = bb.minY;
    if (bb.maxX > maxX) maxX = bb.maxX;
    if (bb.maxY > maxY) maxY = bb.maxY;
  }
  const pad = 28;
  const w = Math.max(100, Math.ceil(maxX - minX + pad * 2));
  const h = Math.max(100, Math.ceil(maxY - minY + pad * 2));
  const scale = Math.min(2, 2400 / Math.max(w, h));

  const off = document.createElement("canvas");
  off.width = Math.round(w * scale);
  off.height = Math.round(h * scale);
  const octx = off.getContext("2d");
  octx.scale(scale, scale);
  octx.fillStyle = "#ffffff";
  octx.fillRect(0, 0, w, h);
  octx.translate(-minX + pad, -minY + pad);

  for (const it of items) {
    if (it.type === "highlight") drawItem(octx, it);
  }
  for (const it of items) {
    if (it.type !== "highlight") drawItem(octx, it);
  }

  const dataUrl = off.toDataURL("image/png");
  const win = window.open("", "_blank");
  if (!win) {
    window.alert("Allow pop-ups for this app once to save as PDF.");
    return;
  }
  win.document.write(
    "<!doctype html><title>canvas-note</title>" +
    "<style>@page{margin:8mm}body{margin:0;text-align:center}img{max-width:100%;height:auto}</style>" +
    "<img id='out' />"
  );
  win.document.close();
  const imgEl = win.document.getElementById("out");
  imgEl.onload = () => win.print();
  imgEl.src = dataUrl;
};
const A4_W = 794;
const A4_H = 1123;
const PAGE_GAP = 32;
let pageCount = 1;

drawBackground = function (ctx, vw, vh) {
  ctx.fillStyle = "#e6ebf1";
  ctx.fillRect(0, 0, vw, vh);

  ctx.save();
  ctx.translate(cam.x, cam.y);
  ctx.scale(cam.z, cam.z);

  const step = 28;
  for (let p = 0; p < pageCount; p++) {
    const py = p * (A4_H + PAGE_GAP);
    ctx.fillStyle = "#ffffff";
    ctx.fillRect(0, py, A4_W, A4_H);
    ctx.strokeStyle = "#adb5bd";
    ctx.lineWidth = 1.5 / cam.z;
    ctx.strokeRect(0, py, A4_W, A4_H);

    if (bg === "dotted") {
      ctx.fillStyle = "#c9d1d9";
      const r = Math.max(1.2, 1.5 / Math.sqrt(cam.z));
      for (let x = step; x < A4_W; x += step) {
        for (let y = py + step; y < py + A4_H; y += step) {
          ctx.fillRect(x - r / 2, y - r / 2, r, r);
        }
      }
    } else if (bg === "lined" || bg === "grid") {
      ctx.strokeStyle = "#e6ebf1";
      ctx.lineWidth = 1 / cam.z;
      ctx.beginPath();
      for (let y = py + step; y < py + A4_H; y += step) {
        ctx.moveTo(0, y);
        ctx.lineTo(A4_W, y);
      }
      if (bg === "grid") {
        for (let x = step; x < A4_W; x += step) {
          ctx.moveTo(x, py);
          ctx.lineTo(x, py + A4_H);
        }
      }
      ctx.stroke();
    }
  }
  ctx.restore();
};

const origSaveState = saveState;
saveState = function () {
  dbPut(STORE_STATE, "doc", { items, bg, dock, cam, pageCount }).catch(() => {});
};

dbGet(STORE_STATE, "doc").then((saved) => {
  if (saved && saved.pageCount && saved.pageCount > 1) {
    pageCount = saved.pageCount;
    baseDirty = true;
    scheduleRender();
  }
}).catch(() => {});

document.getElementById("addPageBtn").onclick = () => {
  pageCount += 1;
  const targetY = (pageCount - 1) * (A4_H + PAGE_GAP);
  cam.x = Math.max(16, (stage.clientWidth - A4_W * cam.z) / 2);
  cam.y = 20 - targetY * cam.z;
  baseDirty = true;
  activeDirty = true;
  saveState();
  scheduleRender();
};

document.getElementById("pdfBtn").onclick = () => {
  const scale = 2;
  const pageUrls = new Array();

  for (let p = 0; p < pageCount; p++) {
    const py = p * (A4_H + PAGE_GAP);
    const pageBox = { minX: 0, minY: py, maxX: A4_W, maxY: py + A4_H };
    const off = document.createElement("canvas");
    off.width = A4_W * scale;
    off.height = A4_H * scale;
    const octx = off.getContext("2d");
    octx.scale(scale, scale);
    octx.fillStyle = "#ffffff";
    octx.fillRect(0, 0, A4_W, A4_H);
    octx.save();
    octx.beginPath();
    octx.rect(0, 0, A4_W, A4_H);
    octx.clip();
    octx.translate(0, -py);

    for (const it of items) {
      if (it.type === "highlight" && boxesOverlap(it.bbox || computeBBox(it), pageBox)) {
        drawItem(octx, it);
      }
    }
    for (const it of items) {
      if (it.type !== "highlight" && boxesOverlap(it.bbox || computeBBox(it), pageBox)) {
        drawItem(octx, it);
      }
    }
    octx.restore();
    pageUrls.push(off.toDataURL("image/png"));
  }
  if (!pageUrls || pageUrls.length === 0) {
    window.alert("No pages to export.");
    return;
  }
  const win = window.open("", "_blank");
  if (!win) {
    window.alert("Allow pop-ups for this app once to save as PDF.");
    return;
  }
  win.document.open();
  win.document.write(
    "<!doctype html><html><head><meta charset=\"utf-8\"><title>canvas-notes-a4</title>" +
    "<style>@page{size:A4 portrait;margin:0}body{margin:0}img{display:block;width:210mm;height:297mm;page-break-after:always}img:last-child{page-break-after:auto}</style>" +
    "</head><body></body></html>"
  );
  win.document.close();

  let done = 0;
  const finishOne = () => {
    done += 1;
    if (done === pageUrls.length) {
      win.focus();
      win.print();
    }
  };

  pageUrls.forEach((url) => {
    const img = win.document.createElement("img");
    img.onload = finishOne;
    img.onerror = finishOne;
    img.src = url;
    win.document.body.appendChild(img);
  });
};

(() => {
  const root = document.getElementById("layeredPagesRoot");
  const openPdfBtn = document.getElementById("openPdfBtn");
  const pdfFileInput = document.getElementById("pdfFileInput");
  const saveProjectBtn = document.getElementById("saveProjectBtn");
  const loadProjectBtn = document.getElementById("loadProjectBtn");
  const projectFileInput = document.getElementById("projectFileInput");
  const exportBtn = document.getElementById("exportLayeredPdfBtn");
    if (!root || !pdfFileInput) return;

  const PAGE_W = 1240;
  const PDFJS_VERSION = "4.8.69";
  const PDFJS_BASE = `https://jsdelivr.net{PDFJS_VERSION}/build`;

  const state = {
    pages: [],
    tool: { color: "#1d4ed8", size: 4, eraser: false },
  };
let lastEditedPageIndex = -1;

document.getElementById("layeredPenBtn")?.addEventListener("click", () => {
  state.tool.eraser = false;
});

document.getElementById("layeredEraserBtn")?.addEventListener("click", () => {
  state.tool.eraser = true;
});

document.getElementById("layeredColorInput")?.addEventListener("input", (e) => {
  state.tool.color = e.target.value;
  state.tool.eraser = false;
});

document.getElementById("layeredSizeInput")?.addEventListener("input", (e) => {
  state.tool.size = Number(e.target.value) || 4;
});

document.getElementById("layeredUndoBtn")?.addEventListener("click", () => {
  const page = state.pages[lastEditedPageIndex];
  if (!page || !page.strokes.length) return;
  page.strokes.pop();
  renderAllPages();
});

  let pdfjsPromise = null;
   const loadPdfJs = () => {
    if (!pdfjsPromise) {
      pdfjsPromise = import("./pdf.mjs")
        .then((lib) => {
          lib.GlobalWorkerOptions.workerSrc = new URL(
            "./pdf.worker.min.mjs",
            window.location.href
          ).href;
          return lib;
        })
        .catch((err) => {
          pdfjsPromise = null;
          throw err;
        });
    }
    return pdfjsPromise;
  };

  const redrawInk = (canvas, strokes) => {
    const ctx = canvas.getContext("2d");
    ctx.clearRect(0, 0, canvas.width, canvas.height);
    ctx.lineCap = "round";
    ctx.lineJoin = "round";

    for (const s of strokes) {
      if (!s.points || s.points.length === 0) continue;
      ctx.save();
      ctx.globalCompositeOperation = s.eraser ? "destination-out" : "source-over";
      if (s.points.length === 1) {
        ctx.fillStyle = s.color;
        ctx.beginPath();
        ctx.arc(s.points[0].x, s.points[0].y, s.size / 2, 0, Math.PI * 2);
        ctx.fill();
      } else {
        ctx.strokeStyle = s.color;
        ctx.lineWidth = s.size;
        ctx.beginPath();
        ctx.moveTo(s.points[0].x, s.points[0].y);
        for (let i = 1; i < s.points.length; i += 1) {
          ctx.lineTo(s.points[i].x, s.points[i].y);
        }
        ctx.stroke();
      }
      ctx.restore();
    }
  };

  const renderAllPages = () => {
    root.innerHTML = "";
    state.pages.forEach((page) => {
      const wrap = document.createElement("div");
      wrap.style.position = "relative";
      wrap.style.width = "100%";
      wrap.style.maxWidth = "794px";
      wrap.style.aspectRatio = `${page.width} / ${page.height}`;
      wrap.style.margin = "12px auto";
      wrap.style.background = "#ffffff";
      wrap.style.boxShadow = "0 2px 10px rgba(0,0,0,0.18)";

      if (page.bgDataUrl) {
        const bg = document.createElement("img");
        bg.src = page.bgDataUrl;
        bg.alt = "PDF page layer";
        bg.style.position = "absolute";
        bg.style.inset = "0";
        bg.style.width = "100%";
        bg.style.height = "100%";
        bg.style.pointerEvents = "none";
        wrap.appendChild(bg);
      }

      const ink = document.createElement("canvas");
      ink.width = page.width;
      ink.height = page.height;
      ink.style.position = "absolute";
      ink.style.inset = "0";
      ink.style.width = "100%";
      ink.style.height = "100%";
      ink.style.touchAction = "none";
      redrawInk(ink, page.strokes);

      let activeStroke = null;
      const getPos = (e) => {
        const r = ink.getBoundingClientRect();
        return {
          x: ((e.clientX - r.left) / r.width) * ink.width,
          y: ((e.clientY - r.top) / r.height) * ink.height,
        };
      };

      ink.addEventListener("pointerdown", (e) => {
        ink.setPointerCapture(e.pointerId);
        activeStroke = {
          color: state.tool.color,
          size: e.shiftKey || state.tool.eraser ? 22 : state.tool.size,
          eraser: e.shiftKey || state.tool.eraser,
          points: [getPos(e)],
        };
        page.strokes.push(activeStroke);
        redrawInk(ink, page.strokes);
      });

      ink.addEventListener("pointermove", (e) => {
        if (!activeStroke) return;
        activeStroke.points.push(getPos(e));
        redrawInk(ink, page.strokes);
      });

      const endStroke = () => {
        activeStroke = null;
      };
      ink.addEventListener("pointerup", endStroke);
      ink.addEventListener("pointercancel", endStroke);

      wrap.appendChild(ink);
      root.appendChild(wrap);
    });
  };

  openPdfBtn?.addEventListener("click", () => {
    pdfFileInput.value = "";
    pdfFileInput.click();
  });

  pdfFileInput.addEventListener("change", async (e) => {
    const file = e.target.files?.[0];
    if (!file) return;
    try {
      const pdfjsLib = await loadPdfJs();
      const data = new Uint8Array(await file.arrayBuffer());
      const pdf = await pdfjsLib.getDocument({ data }).promise;
      const imported = [];

      for (let p = 1; p <= pdf.numPages; p += 1) {
        const page = await pdf.getPage(p);
        const base = page.getViewport({ scale: 1 });
        const viewport = page.getViewport({ scale: PAGE_W / base.width });
        const off = document.createElement("canvas");
        off.width = Math.round(viewport.width);
        off.height = Math.round(viewport.height);
        await page.render({ canvasContext: off.getContext("2d"), viewport }).promise;
        imported.push({
          width: off.width,
          height: off.height,
          bgDataUrl: off.toDataURL("image/png"),
          strokes: [],
        });
      }

      state.pages = imported;
      renderAllPages();
    } catch (err) {
      console.error("Multi-page PDF import failed:", err);
      window.alert("Could not import this PDF.");
    }
  });

  saveProjectBtn?.addEventListener("click", () => {
    if (!state.pages.length) {
      window.alert("Import a PDF first.");
      return;
    }
    const payload = JSON.stringify({
      format: "canvas-notes-layered",
      version: 1,
      pages: state.pages,
    });
    const blob = new Blob([payload], { type: "application/json" });
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = "annotated-notes.cnotes.json";
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
  });

  loadProjectBtn?.addEventListener("click", () => {
    projectFileInput.value = "";
    projectFileInput.click();
  });

  projectFileInput?.addEventListener("change", async (e) => {
    const file = e.target.files?.[0];
    if (!file) return;
    try {
      const parsed = JSON.parse(await file.text());
      if (!Array.isArray(parsed.pages)) throw new Error("Invalid file format");
      state.pages = parsed.pages.map((p) => ({
        width: Number(p.width) || PAGE_W,
        height: Number(p.height) || 1754,
        bgDataUrl: p.bgDataUrl || "",
        strokes: Array.isArray(p.strokes) ? p.strokes : [],
      }));
      renderAllPages();
    } catch (err) {
      console.error("Failed to open editable file:", err);
      window.alert("Invalid .cnotes.json file.");
    }
  });

  exportBtn?.addEventListener("click", async () => {
    if (!state.pages.length) {
      window.alert("No layered pages to export.");
      return;
    }
    const win = window.open("", "_blank");
    if (!win) {
      window.alert("Allow pop-ups for this app once to save as PDF.");
      return;
    }
    win.document.open();
    win.document.write(
      "<!doctype html><html><head><meta charset=\"utf-8\"><title>canvas-notes-a4</title>" +
      "<style>@page{size:A4 portrait;margin:0}body{margin:0}img{display:block;width:210mm;height:297mm;page-break-after:always}img:last-child{page-break-after:auto}</style>" +
      "</head><body></body></html>"
    );
    win.document.close();

    for (const page of state.pages) {
      const flat = document.createElement("canvas");
      flat.width = page.width;
      flat.height = page.height;
      const ctx = flat.getContext("2d");
      ctx.fillStyle = "#ffffff";
      ctx.fillRect(0, 0, flat.width, flat.height);

      if (page.bgDataUrl) {
        const bgImg = new Image();
        await new Promise((resolve) => {
          bgImg.onload = resolve;
          bgImg.onerror = resolve;
          bgImg.src = page.bgDataUrl;
        });
        ctx.drawImage(bgImg, 0, 0, flat.width, flat.height);
      }

      const inkLayer = document.createElement("canvas");
      inkLayer.width = page.width;
      inkLayer.height = page.height;
      redrawInk(inkLayer, page.strokes);
      ctx.drawImage(inkLayer, 0, 0);

      const outImg = win.document.createElement("img");
      await new Promise((resolve) => {
        outImg.onload = resolve;
        outImg.onerror = resolve;
        outImg.src = flat.toDataURL("image/png");
        win.document.body.appendChild(outImg);
      });
    }

    win.focus();
    win.print();
  });
})();
(() => {
  const toggleBtn = document.getElementById("pdfMenuToggleBtn");
  const panel = document.getElementById("pdfMenuPanel");
  if (!toggleBtn || !panel) return;

  toggleBtn.addEventListener("click", () => {
    const isHidden = panel.style.display === "none";
    panel.style.display = isHidden ? "flex" : "none";
    toggleBtn.setAttribute("aria-expanded", String(isHidden));
  });
})();


