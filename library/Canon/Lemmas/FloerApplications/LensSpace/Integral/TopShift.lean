/-
Lemmas only: the top of a product over a surface with rim is moved off a disc, rel the bottom.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.DiscShrink
import Canon.Lemmas.Jordan.Arc

/-!
# Moving the top of a product off a disc

In the product of a compact surface `Y` with an interval, a square map of a collar of the rim
bends the upper half of the side onto the top, so a closed disc of the top that may reach the rim
becomes one inside a larger disc that does not.  Shrinking inside this larger disc then gives a
map of the product, fixed on the bottom and keeping the boundary, after which the vertical
walls over a given set miss the disc.

## Main definitions

* `FarFloer.LensSpace.bendSquare`: the square maps, `bendFwd` and `bendBack` giving the profiles.
* `FarFloer.LensSpace.IsRimCollar`: a collar of the rim.
* `FarFloer.LensSpace.collarPush`: the retraction into the surface along the collar.

## Main results

* `FarFloer.LensSpace.exists_topShift`: the map of the product.
-/

open Set Metric Filter Function
open scoped Topology

noncomputable section

namespace FarFloer.LensSpace

/-- The profile that bends the top onto the upper half of the side. -/
def bendFwd (N L : ℝ) : ℝ :=
  max (L / 2) (max (L - N / 2) (2 * L - 2 * N))

/-- The inverse profile. -/
def bendBack (N L : ℝ) : ℝ :=
  min (2 * L) (min (L + N / 2) (L / 2 + N))

/-- The map of the square that keeps the larger coordinate and moves along its level by `f`. -/
def bendSquare (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (min (max p.1 p.2) (2 * max p.1 p.2 - f (max p.1 p.2) (max p.1 p.2 + p.2 - p.1)),
    min (max p.1 p.2) (f (max p.1 p.2) (max p.1 p.2 + p.2 - p.1)))

theorem bendFwd_mem {N L : ℝ} (hL : L ∈ Icc 0 (2 * N)) : bendFwd N L ∈ Icc 0 (2 * N) := by
  obtain ⟨h0, h1⟩ := hL
  exact ⟨le_max_of_le_left (by linarith), max_le (by linarith) (max_le (by linarith) (by linarith))⟩

theorem bendBack_mem {N L : ℝ} (hL : L ∈ Icc 0 (2 * N)) : bendBack N L ∈ Icc 0 (2 * N) := by
  obtain ⟨h0, h1⟩ := hL
  exact ⟨le_min (by linarith) (le_min (by linarith) (by linarith)),
    min_le_of_right_le (min_le_of_right_le (by linarith))⟩

theorem bendBack_bendFwd {N L : ℝ} (hL : L ∈ Icc 0 (2 * N)) : bendBack N (bendFwd N L) = L := by
  obtain ⟨h0, h1⟩ := hL
  grind [bendBack, bendFwd]

theorem bendFwd_bendBack {N L : ℝ} (hL : L ∈ Icc 0 (2 * N)) : bendFwd N (bendBack N L) = L := by
  obtain ⟨h0, h1⟩ := hL
  grind [bendBack, bendFwd]

theorem bendSquare_spec {f : ℝ → ℝ → ℝ} (hf : ∀ N L, L ∈ Icc 0 (2 * N) → f N L ∈ Icc 0 (2 * N))
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (bendSquare f (a, b)).1 ∈ Icc 0 1 ∧ (bendSquare f (a, b)).2 ∈ Icc 0 1 ∧
      max (bendSquare f (a, b)).1 (bendSquare f (a, b)).2 = max a b ∧
      max a b + (bendSquare f (a, b)).2 - (bendSquare f (a, b)).1 =
        f (max a b) (max a b + b - a) := by
  obtain ⟨h0, h1⟩ := hf (max a b) (max a b + b - a)
    ⟨by linarith [le_max_left a b, hb.1], by linarith [le_max_right a b, ha.1]⟩
  have hN : max a b ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans (le_max_left _ _), max_le ha.2 hb.2⟩
  simp only [bendSquare]
  set N := max a b
  set L := f N (N + b - a)
  refine ⟨⟨le_min hN.1 (by linarith), (min_le_left _ _).trans hN.2⟩,
    ⟨le_min hN.1 h0, (min_le_left _ _).trans hN.2⟩, ?_, ?_⟩ <;>
    rcases le_total L N with h | h
  · rw [min_eq_left (by linarith), max_eq_left (min_le_left _ _)]
  · rw [min_eq_left h, max_eq_right (min_le_left _ _)]
  · rw [min_eq_left (by linarith : N ≤ 2 * N - L), min_eq_right h]
    ring
  · rw [min_eq_right (by linarith : 2 * N - L ≤ N), min_eq_left h]
    ring

theorem bendSquare_bendSquare {f g : ℝ → ℝ → ℝ}
    (hf : ∀ N L, L ∈ Icc 0 (2 * N) → f N L ∈ Icc 0 (2 * N))
    (hgf : ∀ N L, L ∈ Icc 0 (2 * N) → g N (f N L) = L)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    bendSquare g (bendSquare f (a, b)) = (a, b) := by
  obtain ⟨-, -, hm, hL⟩ := bendSquare_spec hf ha hb
  have hg := hgf (max a b) (max a b + b - a)
    ⟨by linarith [le_max_left a b, hb.1], by linarith [le_max_right a b, ha.1]⟩
  set v := bendSquare f (a, b)
  simp only [bendSquare, hm, hL, hg]
  rcases le_total a b with h | h
  · rw [max_eq_right h, Prod.mk.injEq, min_eq_right (by linarith), min_eq_left (by linarith)]
    constructor <;> linarith
  · rw [max_eq_left h, Prod.mk.injEq, min_eq_left (by linarith), min_eq_right (by linarith)]
    constructor <;> linarith

theorem bendSquare_profiles_apply {f : ℝ → ℝ → ℝ} (hf : f = bendFwd ∨ f = bendBack) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bendSquare f (a, 0) = (a, 0) ∧ bendSquare f (0, b) = (0, b) := by
  rcases hf with rfl | rfl <;> constructor <;>
    grind [bendSquare, bendFwd, bendBack]

variable {X : Type*}

/-- A collar `c` of the rim `R` of the surface `Y`. -/
structure IsRimCollar [TopologicalSpace X] (Y R : Set X) (c : X × ℝ → X) : Prop where
  isCompact_surface : IsCompact Y
  isCompact_rim : IsCompact R
  continuousOn : ContinuousOn c (R ×ˢ Icc 0 1)
  injOn : InjOn c (R ×ˢ Icc 0 1)
  mapsTo : MapsTo c (R ×ˢ Icc 0 1) Y
  apply_zero : ∀ r ∈ R, c (r, 0) = r
  isClosed_off : IsClosed (Y \ c '' (R ×ˢ Ico 0 1))

open Classical in
/-- A square map read in the collar, times the interval, the identity off the collar. -/
def collarBend [Nonempty X] (c : X × ℝ → X) (R : Set X) (f : ℝ → ℝ → ℝ) (p : X × ℝ) : X × ℝ :=
  if p.1 ∈ c '' (R ×ˢ Icc 0 1) then
    (c ((invFunOn c (R ×ˢ Icc 0 1) p.1).1,
        1 - (bendSquare f (1 - (invFunOn c (R ×ˢ Icc 0 1) p.1).2, p.2)).1),
      (bendSquare f (1 - (invFunOn c (R ×ˢ Icc 0 1) p.1).2, p.2)).2)
  else p

open Classical in
/-- The retraction along the collar onto the surface off its outer half. -/
def collarPush [Nonempty X] (c : X × ℝ → X) (R : Set X) (q : X) : X :=
  if q ∈ c '' (R ×ˢ Icc 0 1) then
    c ((invFunOn c (R ×ˢ Icc 0 1) q).1, (1 + (invFunOn c (R ×ˢ Icc 0 1) q).2) / 2)
  else q

variable [TopologicalSpace X] [T2Space X] [Nonempty X] {Y R : Set X} {c : X × ℝ → X}

namespace IsRimCollar

variable (h : IsRimCollar Y R c)

include h

omit [T2Space X] [Nonempty X] in
theorem rim_subset : R ⊆ Y := fun r hr =>
  h.apply_zero r hr ▸ h.mapsTo (mk_mem_prod hr ⟨le_rfl, zero_le_one⟩)

omit [T2Space X] [Nonempty X] in
theorem snd_eq_zero {r : X} {u : ℝ} (hr : r ∈ R) (hu : u ∈ Icc (0 : ℝ) 1) (hm : c (r, u) ∈ R) :
    u = 0 :=
  (Prod.ext_iff.1 (h.injOn (mk_mem_prod hr hu) (mk_mem_prod hm ⟨le_rfl, zero_le_one⟩)
    (h.apply_zero _ hm).symm)).2

omit [T2Space X] in
theorem collarBend_apply (f : ℝ → ℝ → ℝ) {r : X} {u : ℝ} (hr : r ∈ R)
    (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    collarBend c R f (c (r, u), s) =
      (c (r, 1 - (bendSquare f (1 - u, s)).1), (bendSquare f (1 - u, s)).2) := by
  have hm : c (r, u) ∈ c '' (R ×ˢ Icc 0 1) := mem_image_of_mem c (mk_mem_prod hr hu)
  simp only [collarBend, if_pos hm, h.injOn.leftInvOn_invFunOn (mk_mem_prod hr hu)]

omit [TopologicalSpace X] [T2Space X] h in
theorem collarBend_of_notMem {f : ℝ → ℝ → ℝ} {p : X × ℝ}
    (hp : p.1 ∉ c '' (R ×ˢ Icc 0 1)) : collarBend c R f p = p :=
  if_neg hp

omit [T2Space X] in
/-- On the top the inverse bend is the retraction. -/
theorem collarBend_back_one {q : X} :
    collarBend c R bendBack (q, 1) = (collarPush c R q, 1) := by
  by_cases hq : q ∈ c '' (R ×ˢ Icc 0 1)
  · obtain ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩ := hq
    rw [h.collarBend_apply _ hr hu, collarPush, if_pos (mem_image_of_mem c (mk_mem_prod hr hu)),
      h.injOn.leftInvOn_invFunOn (mk_mem_prod hr hu)]
    have he : bendSquare bendBack (1 - u, 1) = ((1 - u) / 2, 1) := by
      obtain ⟨h0, h1⟩ : u ∈ Icc (0 : ℝ) 1 := hu
      simp only [bendSquare, bendBack, max_eq_right (by linarith : 1 - u ≤ 1)]
      rw [min_eq_right (by linarith : (1 + 1 - (1 - u)) / 2 + 1 ≤ 1 + 1 - (1 - u) + 1 / 2),
        min_eq_right (by linarith : (1 + 1 - (1 - u)) / 2 + 1 ≤ 2 * (1 + 1 - (1 - u))),
        min_eq_right (by linarith), min_eq_left (by linarith)]
      ext <;> linarith
    rw [he]
    dsimp only
    rw [show 1 - (1 - u) / 2 = (1 + u) / 2 by ring]
  · simp [collarBend, collarPush, hq]

theorem continuousOn_collarBend {f : ℝ → ℝ → ℝ} (hf : f = bendFwd ∨ f = bendBack) :
    ContinuousOn (collarBend c R f) (Y ×ˢ Icc 0 1) := by
  have hfc : Continuous (bendSquare f) := by
    rcases hf with rfl | rfl <;> · unfold bendSquare; simp only [bendFwd, bendBack]; fun_prop
  set C := c '' (R ×ˢ Icc 0 1) with hC
  have hCc : IsClosed C :=
    ((h.isCompact_rim.prod isCompact_Icc).image_of_continuousOn h.continuousOn).isClosed
  have hinv := Jordan.continuousOn_invFunOn (h.isCompact_rim.prod isCompact_Icc) h.continuousOn
    h.injOn
  have hcov : Y ×ˢ Icc (0 : ℝ) 1 ⊆
      C ×ˢ Icc (0 : ℝ) 1 ∪ (Y \ c '' (R ×ˢ Ico 0 1)) ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨q, s⟩ ⟨hq, hs⟩
    by_cases hqC : q ∈ c '' (R ×ˢ Ico 0 1)
    · exact Or.inl ⟨image_mono (prod_mono_right Ico_subset_Icc_self) hqC, hs⟩
    · exact Or.inr ⟨⟨hq, hqC⟩, hs⟩
  refine (ContinuousOn.union_of_isClosed ?_ ?_ (hCc.prod isClosed_Icc)
    (h.isClosed_off.prod isClosed_Icc)).mono hcov
  · -- on the collar
    have hw : ContinuousOn (fun p : X × ℝ => invFunOn c (R ×ˢ Icc 0 1) p.1)
        (C ×ˢ Icc (0 : ℝ) 1) := hinv.comp continuousOn_fst fun p hp => hp.1
    have hv : ContinuousOn
        (fun p : X × ℝ => bendSquare f (1 - (invFunOn c (R ×ˢ Icc 0 1) p.1).2, p.2))
        (C ×ˢ Icc (0 : ℝ) 1) :=
      hfc.comp_continuousOn ((continuousOn_const.sub hw.snd).prodMk continuousOn_snd)
    have hmem : MapsTo (fun p : X × ℝ => ((invFunOn c (R ×ˢ Icc 0 1) p.1).1,
        1 - (bendSquare f (1 - (invFunOn c (R ×ˢ Icc 0 1) p.1).2, p.2)).1))
        (C ×ˢ Icc (0 : ℝ) 1) (R ×ˢ Icc (0 : ℝ) 1) := fun p hp => by
      obtain ⟨⟨r, u⟩, ⟨hr, hu⟩, he⟩ := hp.1
      simp only [← he, h.injOn.leftInvOn_invFunOn (mk_mem_prod hr hu)]
      have hv' := (bendSquare_spec (f := f) (fun N L hL => by
        rcases hf with rfl | rfl
        exacts [bendFwd_mem hL, bendBack_mem hL])
        (a := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ hp.2).1
      exact mk_mem_prod hr ⟨by linarith [hv'.2], by linarith [hv'.1]⟩
    exact ((h.continuousOn.comp (hw.fst.prodMk (continuousOn_const.sub hv.fst)) hmem).prodMk
      hv.snd).congr fun p hp => if_pos hp.1
  · -- off the open collar
    refine continuousOn_id.congr fun p hp => ?_
    by_cases hm : p.1 ∈ C
    · obtain ⟨⟨r, u⟩, ⟨hr, hu⟩, he⟩ := hm
      have h1 : u = 1 := le_antisymm hu.2 (not_lt.1 fun h1 =>
        hp.1.2 ⟨(r, u), ⟨hr, hu.1, h1⟩, he⟩)
      obtain ⟨q, s⟩ := p
      obtain rfl : c (r, u) = q := he
      rw [h.collarBend_apply f hr hu, h1, sub_self,
        (bendSquare_profiles_apply hf le_rfl hp.2.1).2]
      simp
    · exact collarBend_of_notMem hm

omit [T2Space X] in
theorem mapsTo_collarBend {f : ℝ → ℝ → ℝ} (hf : f = bendFwd ∨ f = bendBack) :
    MapsTo (collarBend c R f) (Y ×ˢ Icc 0 1) (Y ×ˢ Icc 0 1) := by
  rintro ⟨q, s⟩ ⟨hq, hs⟩
  by_cases hm : q ∈ c '' (R ×ˢ Icc 0 1)
  · obtain ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩ := hm
    rw [h.collarBend_apply f hr hu]
    obtain ⟨hv1, hv2, -, -⟩ := bendSquare_spec (f := f) (fun N L hL => by
      rcases hf with rfl | rfl
      exacts [bendFwd_mem hL, bendBack_mem hL])
      (a := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ hs
    exact ⟨h.mapsTo (mk_mem_prod hr ⟨by linarith [hv1.2], by linarith [hv1.1]⟩), hv2⟩
  · rw [collarBend_of_notMem (p := (q, s)) hm]
    exact ⟨hq, hs⟩

omit [T2Space X] in
theorem collarBend_collarBend {f g : ℝ → ℝ → ℝ}
    (hf : ∀ N L, L ∈ Icc 0 (2 * N) → f N L ∈ Icc 0 (2 * N))
    (hgf : ∀ N L, L ∈ Icc 0 (2 * N) → g N (f N L) = L) {p : X × ℝ}
    (hp : p.2 ∈ Icc (0 : ℝ) 1) : collarBend c R g (collarBend c R f p) = p := by
  obtain ⟨q, s⟩ := p
  by_cases hm : q ∈ c '' (R ×ˢ Icc 0 1)
  · obtain ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩ := hm
    have ha : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    obtain ⟨hv1, -, -, -⟩ := bendSquare_spec hf ha hp
    rw [h.collarBend_apply f hr hu,
      h.collarBend_apply g hr ⟨by linarith [hv1.2], by linarith [hv1.1]⟩, sub_sub_cancel,
      Prod.mk.eta, bendSquare_bendSquare hf hgf ha hp, sub_sub_cancel]
  · rw [collarBend_of_notMem (p := (q, s)) hm, collarBend_of_notMem (p := (q, s)) hm]

omit [T2Space X] in
theorem collarBend_zero {f : ℝ → ℝ → ℝ} (hf : f = bendFwd ∨ f = bendBack) (q : X) :
    collarBend c R f (q, 0) = (q, 0) := by
  by_cases hm : q ∈ c '' (R ×ˢ Icc 0 1)
  · obtain ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩ := hm
    rw [h.collarBend_apply f hr hu,
      (bendSquare_profiles_apply hf (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u) le_rfl).1,
      sub_sub_cancel]
  · exact collarBend_of_notMem (p := (q, 0)) hm

omit [T2Space X] in
/-- The bends keep the boundary of the product. -/
theorem collarBend_boundary {f : ℝ → ℝ → ℝ} (hf : f = bendFwd ∨ f = bendBack) {p : X × ℝ}
    (hp : p.2 ∈ Icc (0 : ℝ) 1) (hb : p.1 ∈ R ∨ p.2 = 0 ∨ p.2 = 1) :
    (collarBend c R f p).1 ∈ R ∨ (collarBend c R f p).2 = 0 ∨ (collarBend c R f p).2 = 1 := by
  obtain ⟨q, s⟩ := p
  by_cases hm : q ∈ c '' (R ×ˢ Icc 0 1)
  · obtain ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩ := hm
    rcases eq_or_ne s 0 with rfl | hs
    · rw [h.collarBend_zero hf]
      exact Or.inr (Or.inl rfl)
    have ha : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    obtain ⟨-, -, hv, -⟩ := bendSquare_spec (f := f) (fun N L hL => by
      rcases hf with rfl | rfl
      exacts [bendFwd_mem hL, bendBack_mem hL]) ha hp
    have h1 : max (1 - u) s = 1 := by
      rcases hb with hb | hb | hb
      · have h0 : u = 0 := h.snd_eq_zero hr hu hb
        rw [h0, sub_zero, max_eq_left hp.2]
      · exact absurd hb hs
      · rw [show s = 1 from hb, max_eq_right ha.2]
    rw [h.collarBend_apply f hr hu]
    rw [h1] at hv
    rcases max_choice (bendSquare f (1 - u, s)).1 (bendSquare f (1 - u, s)).2 with hc | hc <;>
      rw [hc] at hv
    · left
      simpa [hv, h.apply_zero r hr] using hr
    · exact Or.inr (Or.inr hv)
  · rw [collarBend_of_notMem (p := (q, s)) hm]
    exact hb

end IsRimCollar

omit [Nonempty X] in
/-- **A shrink inside a disc of the surface**, times the interval. -/
theorem exists_discIsotopy {δ : ℂ → X} (hδc : ContinuousOn δ (closedBall 0 1))
    (hδi : InjOn δ (closedBall 0 1)) (hδY : MapsTo δ (closedBall 0 1) Y)
    (hδo : IsClosed (Y \ δ '' ball 0 1)) (hδR : Disjoint R (δ '' ball 0 1)) {K : Set X}
    (hK : IsCompact K) (hKδ : K ⊆ δ '' ball 0 1) {A : Set X} (hA : IsClosed A)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, δ z ∉ A) :
    ∃ σ : X × ℝ → X × ℝ, ContinuousOn σ (Y ×ˢ Icc 0 1) ∧
      BijOn σ (Y ×ˢ Icc 0 1) (Y ×ˢ Icc 0 1) ∧ (∀ p ∈ Y ×ˢ Icc (0 : ℝ) 1, (σ p).2 = p.2) ∧
      (∀ q ∈ Y, σ (q, 0) = (q, 0)) ∧ (∀ q ∈ R, ∀ t ∈ Icc (0 : ℝ) 1, σ (q, t) = (q, t)) ∧
      ∀ q ∈ K, (σ (q, 1)).1 ∉ A := by
  classical
  obtain ⟨c₀, hc₀, hc₀A⟩ := hne
  set g := invFunOn δ (closedBall (0 : ℂ) 1) with hg
  have hgc := Jordan.continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hδc hδi
  have hgl : ∀ z ∈ closedBall (0 : ℂ) 1, g (δ z) = z := fun z hz => hδi.leftInvOn_invFunOn hz
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ q ∈ K, ‖g q‖ ≤ ρ := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, zero_lt_one, fun q hq => hq.elim⟩
    obtain ⟨q₀, hq₀, hmax⟩ := hK.exists_isMaxOn hne
      ((hgc.mono (hKδ.trans (image_mono ball_subset_closedBall))).norm)
    obtain ⟨z, hz, rfl⟩ := hKδ hq₀
    refine ⟨‖z‖, norm_nonneg z, mem_ball_zero_iff.1 hz, fun q hq => ?_⟩
    exact (hmax hq).trans_eq (congrArg norm (hgl z (ball_subset_closedBall hz)))
  obtain ⟨τ, hτc, hτb, hτ0, hτs, hτU⟩ := exists_discShrink hρ0 hρ1 (mem_ball_zero_iff.1 hc₀)
    ((hδc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hc₀) ball_subset_closedBall))
      (hA.isOpen_compl.mem_nhds hc₀A))
  set σ : X × ℝ → X × ℝ := fun p =>
    if p.1 ∈ δ '' closedBall 0 1 then (δ (τ (g p.1, p.2)), p.2) else p with hσ
  have hσδ : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t, σ (δ z, t) = (δ (τ (z, t)), t) := fun z hz t => by
    simp only [hσ, if_pos (mem_image_of_mem δ hz), hgl z hz]
  have hσfix : ∀ q ∈ Y \ δ '' ball 0 1, ∀ t ∈ Icc (0 : ℝ) 1, σ (q, t) = (q, t) :=
      fun q hq t ht => by
    by_cases hm : q ∈ δ '' closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hm
      rw [hσδ z hz, hτs z (le_antisymm (mem_closedBall_zero_iff.1 hz)
        (not_lt.1 fun h => hq.2 (mem_image_of_mem δ (mem_ball_zero_iff.2 h)))) t ht]
    · simp only [hσ, if_neg hm]
  refine ⟨σ, ?_, ⟨?_, ?_, ?_⟩, fun p _ => ?_, fun q hq => ?_, fun q hq t ht => ?_, fun q hq => ?_⟩
  · have hcov : Y ×ˢ Icc (0 : ℝ) 1 ⊆
        (δ '' closedBall 0 1) ×ˢ Icc (0 : ℝ) 1 ∪ (Y \ δ '' ball 0 1) ×ˢ Icc (0 : ℝ) 1 := by
      rintro ⟨q, s⟩ ⟨hq, hs⟩
      by_cases hqb : q ∈ δ '' ball 0 1
      · exact Or.inl ⟨image_mono ball_subset_closedBall hqb, hs⟩
      · exact Or.inr ⟨⟨hq, hqb⟩, hs⟩
    refine (ContinuousOn.union_of_isClosed ?_ ?_
      (((isCompact_closedBall _ _).image_of_continuousOn hδc).isClosed.prod isClosed_Icc)
      (hδo.prod isClosed_Icc)).mono hcov
    · refine ((hδc.comp (hτc.comp ((hgc.comp continuousOn_fst fun p hp => hp.1).prodMk
        continuousOn_snd) fun p hp => ⟨?_, hp.2⟩) fun p hp => ?_).prodMk continuousOn_snd).congr
        fun p hp => if_pos hp.1
      all_goals obtain ⟨z, hz, he⟩ := hp.1
      · show g p.1 ∈ _
        rwa [← he, hgl z hz]
      · refine (hτb p.2 hp.2).mapsTo ?_
        show g p.1 ∈ _
        rwa [← he, hgl z hz]
    · exact continuousOn_id.congr fun p hp => hσfix _ hp.1 _ hp.2
  · rintro ⟨q, t⟩ ⟨hq, ht⟩
    by_cases hm : q ∈ δ '' closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hm
      rw [hσδ z hz]
      exact ⟨hδY ((hτb t ht).mapsTo hz), ht⟩
    · simp only [hσ, if_neg hm]
      exact ⟨hq, ht⟩
  · rintro ⟨q, t⟩ ⟨hq, ht⟩ ⟨q', t'⟩ ⟨hq', ht'⟩ he
    by_cases hm : q ∈ δ '' closedBall 0 1 <;> by_cases hm' : q' ∈ δ '' closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hm
      obtain ⟨z', hz', rfl⟩ := hm'
      rw [hσδ z hz, hσδ z' hz', Prod.ext_iff] at he
      obtain ⟨he1, rfl⟩ := he
      rw [(hτb t ht).injOn hz hz' (hδi ((hτb t ht).mapsTo hz) ((hτb t ht).mapsTo hz') he1)]
    · obtain ⟨z, hz, rfl⟩ := hm
      rw [hσδ z hz] at he
      simp only [hσ, if_neg hm', Prod.ext_iff] at he
      exact absurd (he.1 ▸ mem_image_of_mem δ ((hτb t ht).mapsTo hz)) hm'
    · obtain ⟨z, hz, rfl⟩ := hm'
      rw [hσδ z hz] at he
      simp only [hσ, if_neg hm, Prod.ext_iff] at he
      exact absurd (he.1.symm ▸ mem_image_of_mem δ ((hτb t' ht').mapsTo hz)) hm
    · simp only [hσ, if_neg hm, if_neg hm'] at he
      exact he
  · rintro ⟨q, t⟩ ⟨hq, ht⟩
    by_cases hm : q ∈ δ '' closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hm
      obtain ⟨z', hz', he⟩ := (hτb t ht).surjOn hz
      refine ⟨(δ z', t), ⟨hδY hz', ht⟩, ?_⟩
      rw [hσδ z' hz']
      exact Prod.ext (congrArg δ he) rfl
    · exact ⟨(q, t), ⟨hq, ht⟩, by simp only [hσ, if_neg hm]⟩
  · simp only [hσ]
    split_ifs <;> rfl
  · by_cases hm : q ∈ δ '' closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hm
      rw [hσδ z hz, hτ0 z hz]
    · simp only [hσ, if_neg hm]
  · by_cases hqY : q ∈ δ '' closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hqY
      rw [hσδ z hz, hτs z (le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun h =>
        disjoint_left.1 hδR hq (mem_image_of_mem δ (mem_ball_zero_iff.2 h)))) t ht]
    · simp only [hσ, if_neg hqY]
  · obtain ⟨z, hz, rfl⟩ := hKδ hq
    have hzρ := hρ _ hq
    rw [hgl z (ball_subset_closedBall hz)] at hzρ
    rw [hσδ z (ball_subset_closedBall hz)]
    exact hτU z hzρ

/-- **The top moved off a disc.**  A map of the product, fixed on the bottom and keeping its
boundary, after which the walls over `A` miss the compact set `D` of the top. -/
theorem exists_topShift (h : IsRimCollar Y R c) {δ : ℂ → X}
    (hδc : ContinuousOn δ (closedBall 0 1))
    (hδi : InjOn δ (closedBall 0 1)) (hδY : MapsTo δ (closedBall 0 1) Y)
    (hδo : IsClosed (Y \ δ '' ball 0 1)) (hδR : Disjoint R (δ '' ball 0 1)) {D : Set X}
    (hD : IsCompact D) (hDY : D ⊆ Y) (hpush : ∀ q ∈ D, collarPush c R q ∈ δ '' ball 0 1)
    {A : Set X} (hA : IsClosed A) (hne : ∃ z ∈ ball (0 : ℂ) 1, δ z ∉ A) :
    ∃ Ξ : X × ℝ → X × ℝ, ContinuousOn Ξ (Y ×ˢ Icc 0 1) ∧
      BijOn Ξ (Y ×ˢ Icc 0 1) (Y ×ˢ Icc 0 1) ∧ (∀ q ∈ Y, Ξ (q, 0) = (q, 0)) ∧
      (∀ p ∈ Y ×ˢ Icc (0 : ℝ) 1,
        ((Ξ p).1 ∈ R ∨ (Ξ p).2 = 0 ∨ (Ξ p).2 = 1) ↔ (p.1 ∈ R ∨ p.2 = 0 ∨ p.2 = 1)) ∧
      ∀ q ∈ A ∩ Y, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, Ξ (q, t) ≠ (x, 1) := by
  set β := collarBend c R bendBack with hβ
  have hbij : BijOn β (Y ×ˢ Icc 0 1) (Y ×ˢ Icc 0 1) :=
    InvOn.bijOn (f' := collarBend c R bendFwd)
      ⟨fun p hp => h.collarBend_collarBend (fun N L => bendBack_mem) (fun N L => bendFwd_bendBack)
        hp.2, fun p hp => h.collarBend_collarBend (fun N L => bendFwd_mem)
          (fun N L => bendBack_bendFwd) hp.2⟩
      (h.mapsTo_collarBend (Or.inr rfl)) (h.mapsTo_collarBend (Or.inl rfl))
  have hβc := h.continuousOn_collarBend (f := bendBack) (Or.inr rfl)
  have hK : IsCompact (collarPush c R '' D) := by
    refine hD.image_of_continuousOn ?_
    refine (hβc.fst.comp (f := fun q : X => (q, (1 : ℝ))) (by fun_prop) fun q hq =>
      ⟨hDY hq, zero_le_one, le_rfl⟩).congr fun q _ => ?_
    exact (congrArg Prod.fst (h.collarBend_back_one (q := q))).symm
  obtain ⟨σ, hσc, hσb, hσs, hσ0, hσR, hσA⟩ := exists_discIsotopy
    hδc hδi hδY hδo hδR hK (image_subset_iff.2 hpush) hA hne
  set Ψ := σ ∘ β with hΨ
  have hΨb : BijOn Ψ (Y ×ˢ Icc 0 1) (Y ×ˢ Icc 0 1) := hσb.comp hbij
  have hI : IsCompact (Y ×ˢ Icc (0 : ℝ) 1) := h.isCompact_surface.prod isCompact_Icc
  set Ξ := invFunOn Ψ (Y ×ˢ Icc 0 1) with hΞ
  have hinv : InvOn Ξ Ψ (Y ×ˢ Icc 0 1) (Y ×ˢ Icc 0 1) := hΨb.invOn_invFunOn
  have hΞb : BijOn Ξ (Y ×ˢ Icc 0 1) (Y ×ˢ Icc 0 1) :=
    hinv.symm.bijOn (hΨb.surjOn.mapsTo_invFunOn) hΨb.mapsTo
  -- both maps keep the boundary
  have hkeep : ∀ p ∈ Y ×ˢ Icc (0 : ℝ) 1,
      ((Ψ p).1 ∈ R ∨ (Ψ p).2 = 0 ∨ (Ψ p).2 = 1) ↔ (p.1 ∈ R ∨ p.2 = 0 ∨ p.2 = 1) := fun p hp => by
    have hβp := hbij.mapsTo hp
    have hσiff : ((Ψ p).1 ∈ R ∨ (Ψ p).2 = 0 ∨ (Ψ p).2 = 1) ↔
        ((β p).1 ∈ R ∨ (β p).2 = 0 ∨ (β p).2 = 1) := by
      simp only [hΨ, comp_apply, hσs _ hβp]
      refine or_congr ⟨fun hm => ?_, fun hm => by rw [hσR _ hm _ hβp.2]; exact hm⟩ Iff.rfl
      have hfix := hσR _ hm _ hβp.2
      rw [show ((σ (β p)).1, (β p).2) = σ (β p) from Prod.ext rfl (hσs _ hβp).symm] at hfix
      rwa [← hσb.injOn (hσb.mapsTo hβp) hβp hfix]
    refine hσiff.trans ⟨fun hb => ?_, h.collarBend_boundary (Or.inr rfl) hp.2⟩
    have := h.collarBend_boundary (f := bendFwd) (Or.inl rfl) hβp.2 hb
    rwa [h.collarBend_collarBend (fun N L => bendBack_mem) (fun N L => bendFwd_bendBack) hp.2]
      at this
  refine ⟨Ξ, ?_, hΞb, fun q hq => ?_, fun p hp => ?_, fun q hq t ht x hx he => ?_⟩
  · have hc := Jordan.continuousOn_invFunOn hI (hσc.comp hβc hbij.mapsTo) hΨb.injOn
    rwa [hΨb.image_eq] at hc
  · have h0 : Ψ (q, 0) = (q, 0) := by
      rw [hΨ, comp_apply, hβ, h.collarBend_zero (Or.inr rfl), hσ0 q hq]
    conv_lhs => rw [← h0]
    exact hinv.1 ⟨hq, le_rfl, zero_le_one⟩
  · conv_rhs => rw [← hinv.2 hp]
    exact (hkeep _ (hΞb.mapsTo hp)).symm
  · have h1 := congrArg Ψ he
    rw [hinv.2 ⟨hq.2, ht⟩, hΨ, comp_apply, hβ, h.collarBend_back_one] at h1
    exact hσA _ (mem_image_of_mem _ hx) ((congrArg Prod.fst h1).symm ▸ hq.1)

end FarFloer.LensSpace
