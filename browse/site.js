(() => {
  const up = document.documentElement.dataset.up, box = document.getElementById("q"), hits = document.getElementById("hits");
  const fold = s => s.normalize("NFD").replace(/[\u0300-\u036f]/g, "").replace(/[–—-]/g, " ").toLowerCase();
  let rows = null, asked = false;
  const load = () => {
    if (asked) return;
    asked = true;
    const tag = document.createElement("script");
    tag.src = up + "search.js";
    tag.onload = () => {
      const S = window.SEARCH, id = encodeURIComponent;
      rows = [
        ...S.p.map(([t, p]) => [t, "pinnacle", "p/" + id(p) + ".html"]),
        ...S.r.map(([t, p, r]) => [t, "result", "p/" + id(p) + ".html#" + id(r)]),
        ...S.d.map(([t, n, m]) => [t, n, "d/" + id(S.m[m]) + ".html#" + id(n)]),
        ...S.s.map(([t, k]) => [t, "source", "s/" + id(k) + ".html"]),
      ].map(r => [...r, fold(r[0] + " " + r[1])]);
      show();
    };
    document.head.append(tag);
  };
  const show = () => {
    const words = fold(box.value).split(/\s+/).filter(Boolean);
    hits.hidden = !words.length;
    if (!words.length) return;
    hits.replaceChildren();
    const line = text => { const li = document.createElement("li"); li.textContent = text; hits.append(li); };
    if (!rows) return line("Loading…");
    let n = 0;
    for (const [title, kind, url, key] of rows) {
      if (!words.every(w => key.includes(w))) continue;
      const li = document.createElement("li"), a = document.createElement("a"), small = document.createElement("small");
      a.href = up + url; a.textContent = title; small.textContent = kind;
      a.append(small); li.append(a); hits.append(li);
      if (++n === 40) break;
    }
    if (!n) line("Nothing found.");
  };
  box.addEventListener("focus", load);
  box.addEventListener("input", () => { load(); show(); });
  box.addEventListener("keydown", e => {
    if (e.key === "Enter") hits.querySelector("a")?.click();
    if (e.key === "Escape") { box.value = ""; show(); }
  });
  document.addEventListener("click", e => { if (!e.target.closest(".search")) hits.hidden = true; });
})();
