/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookScreen
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Drawing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowLegs

/-!
# The columns of the coupons

After the squeeze the coupon of a window is tiny about the moved middle of the window and, by the
last two rows of the table, seen as an upright rectangle with the incoming faces below.  Its depth
is affine across and in the height, so the column at that middle and time with these two slopes
brings it into the middle plane.  The width of the columns and their stretch of time do not depend
on the factor of the squeeze.

## Main definitions

* `Cell.columnPoint`, `Cell.columnSlope`: the column of a window.
* `Cell.IsColumned`: squeezed windows with columns.

## Main results

* `Cell.IsColumned.shownSquare_eq`, `Cell.IsColumned.upright`: the coupons are upright rectangles.
* `Cell.IsColumned.plaque_mem`, `Cell.IsColumned.plaque_apart`: they are in the cube and apart.
* `Cell.abs_columnDepth_le`: the columns correct little and nothing near the seam.
* `Cell.columns_apart`, `Cell.exists_columnSize`: the columns are apart and may be thin.
* `Cell.eventually_isColumned`: then every small factor of the squeeze will do.
-/

open Set Filter Function Topology RibbonGraphB
open scoped ContDiff Topology
open RibbonGraphB.ScreenShear (state)
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary)
open MoveBall (solid squeezeTo)
open Coordinates (screen screenTime screenPage flatScreen columnDepth straightScale straightPos
  slant openHexagon offSlits_of_mem_straightDomain)

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)}

/-! ### Columns -/

/-- **The place of the column of a window**: the slanted moved middle. -/
def columnPoint (n : ℕ) (B : Coordinates.SpiderMove) : ℂ :=
  slant (straightPos n (straightPoint (Coordinates.screenUnframe B.origin B.shiftVec)))

/-- **The slopes of the column of a window**, across and in time, from the depth form and the
factors `ν` of the last two rows. -/
def columnSlope (hr : Schedule W T l) (k : Fin l.length) (ν : ℝ × ℝ) : ℝ × ℝ :=
  let D := depthForm (position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex)
  (-(D.1 + D.2.1) / (2 * ν.1), straightScale n * D.2.2 * outward l[k.1].positive / ν.2)

theorem screenPage_columnPoint (n : ℕ) (ε : ℝ) (B : Coordinates.SpiderMove) :
    screenPage n (screen n ε (Coordinates.screenUnframe B.origin B.shiftVec)) = columnPoint n B :=
  Coordinates.screenPage_screen n ε _

/-- The middles of two windows are a window apart in every turn. -/
theorem one_le_mul_abs_windowTime_sub {F : ℕ} {i j : Fin F} (hij : i ≠ j) (m : ℤ) :
    1 ≤ (F : ℝ) * |windowTime F i.1 0 - windowTime F j.1 0 - m| := by
  have hF : (0 : ℝ) < F := Nat.cast_pos.2 i.pos
  rw [show windowTime F i.1 0 - windowTime F j.1 0 - m =
      ((i.1 : ℤ) - j.1 - m * F : ℤ) / (F : ℝ) by
    simp only [windowTime, Prod.snd_zero]
    push_cast
    field_simp
    ring,
    abs_div, abs_of_pos hF, mul_div_cancel₀ _ hF.ne', ← Int.cast_abs, ← Int.cast_one,
    Int.cast_le]
  refine Int.one_le_abs fun h => ?_
  have hi : (i.1 : ℤ) < F := by exact_mod_cast i.isLt
  have hj : (j.1 : ℤ) < F := by exact_mod_cast j.isLt
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · nlinarith [mul_le_mul_of_nonneg_right (show m ≤ -1 by omega) (show (0 : ℤ) ≤ F by omega)]
  · exact hij (Fin.ext (by omega))
  · nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (show (0 : ℤ) ≤ F by omega)]

/-- **The columns are apart in time.** -/
theorem columns_apart {F : ℕ} (qc : Fin F → ℂ) (ρ : ℝ) {v : ℝ} (hv : v ≤ 1 / (40 * F)) :
    Pairwise fun i j : Fin F => 3 * ρ ≤ |(qc i).re - (qc j).re| ∨
      ∀ m : ℤ, 3 * v ≤ |windowTime F i.1 0 - windowTime F j.1 0 - m| :=
  fun i j hij => Or.inr fun m => by
  have hF : (0 : ℝ) < F := Nat.cast_pos.2 i.pos
  have h := one_le_mul_abs_windowTime_sub hij m
  rw [le_div_iff₀ (by positivity)] at hv
  refine le_of_mul_le_mul_left ?_ hF
  nlinarith

/-- A bump of the time does nothing off its stretch and little in it. -/
theorem abs_bumpOffset_le {v u : ℝ} (hv : 0 < v) (hv' : v ≤ 1 / 4) :
    |Coordinates.bumpOffset v u| ≤ 2 * v := by
  by_cases h : ∀ m : ℤ, 2 * v ≤ |u - m|
  · rw [Coordinates.bumpOffset, Coordinates.seamBump_eq_zero_of_forall hv hv' h, zero_mul]
    simp [hv.le]
  · push Not at h
    obtain ⟨m, hm⟩ := h
    obtain ⟨h₀, h₁⟩ := Coordinates.seamBump_mem v u
    rw [Coordinates.bumpOffset, abs_mul, abs_of_nonneg h₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans ((round_le u m).trans hm.le)

/-- **The columns correct by at most a quarter** and, away from the seam, nothing near it. -/
theorem abs_columnDepth_le {F : ℕ} (qc : Fin F → ℂ) (a : Fin F → ℝ × ℝ) {ε' ρ v : ℝ} (hρ : 0 < ρ)
    (hv₀ : 0 < v) (hv : v ≤ 1 / (40 * F)) (hε' : ε' ≤ 1 / (8 * F))
    (hsize : ∀ k, |(qc k).im| + 2 * ρ * |(a k).1| + 2 * v * |(a k).2| ≤ 1 / 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    |columnDepth qc (fun k : Fin F => windowTime F k.1 0) a ρ v t x| ≤ 1 / 4 ∧
      (t ∉ Icc (2 * ε') (1 - 2 * ε') →
        columnDepth qc (fun k : Fin F => windowTime F k.1 0) a ρ v t x = 0) := by
  set t₀ : Fin F → ℝ := fun k => windowTime F k.1 0
  by_cases hoff : ∀ k, ∀ m : ℤ, 2 * v ≤ |t - t₀ k - m|
  · have h0 : columnDepth qc t₀ a ρ v t x = 0 := Finset.sum_eq_zero fun k _ => by
      have hF : (1 : ℝ) ≤ F := by exact_mod_cast Nat.succ_le_of_lt k.pos
      have hv' : v ≤ 1 / 4 := hv.trans (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
      simp [Coordinates.bumpOffset, Coordinates.seamBump_eq_zero_of_forall hv₀ hv' (hoff k)]
    exact ⟨by rw [h0]; norm_num, fun _ => h0⟩
  push Not at hoff
  obtain ⟨k, m, hkm⟩ := hoff
  have hF : (1 : ℝ) ≤ F := by exact_mod_cast Nat.succ_le_of_lt k.pos
  have hv' : v ≤ 1 / 4 := hv.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  rw [le_div_iff₀ (by positivity)] at hv hε'
  have honly : ∀ j ≠ k, ∀ m' : ℤ, 2 * v ≤ |t - t₀ j - m'| := fun j hj m' => by
    have h := one_le_mul_abs_windowTime_sub (Ne.symm hj) (m' - m)
    push_cast at h
    rw [show windowTime F k.1 0 - windowTime F j.1 0 - ((m' : ℝ) - m) =
      (t - t₀ j - m') - (t - t₀ k - m) by ring] at h
    have := abs_sub (t - t₀ j - m') (t - t₀ k - m)
    by_contra hlt
    nlinarith
  have hval : columnDepth qc t₀ a ρ v t x = Coordinates.plateau ρ (x - (qc k).re) *
      (Coordinates.seamBump v (t - t₀ k) * ((qc k).im + (a k).1 * (x - (qc k).re)) +
        (a k).2 * Coordinates.bumpOffset v (t - t₀ k)) := by
    refine Finset.sum_eq_single k (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ k) h
    simp [Coordinates.bumpOffset, Coordinates.seamBump_eq_zero_of_forall hv₀ hv' (honly j hj)]
  refine ⟨?_, fun hout => ?_⟩
  · rw [hval]
    set P := Coordinates.plateau ρ (x - (qc k).re) with hPdef
    have hP : P ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    obtain ⟨b₀, b₁⟩ := Coordinates.seamBump_mem v (t - t₀ k)
    have hx : P * |x - (qc k).re| ≤ 2 * ρ := by
      rcases le_or_gt (2 * ρ) |x - (qc k).re| with h | h
      · rw [hPdef, Coordinates.plateau_eq_zero hρ h, zero_mul]
        positivity
      · exact (mul_le_of_le_one_left (abs_nonneg _) hP.2).trans h.le
    have e₁ : |Coordinates.seamBump v (t - t₀ k) * ((qc k).im + (a k).1 * (x - (qc k).re))| ≤
        |(qc k).im| + |(a k).1| * |x - (qc k).re| := by
      rw [abs_mul, abs_of_nonneg b₀, ← abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) b₁).trans (abs_add_le _ _)
    have e₂ : |(a k).2 * Coordinates.bumpOffset v (t - t₀ k)| ≤ |(a k).2| * (2 * v) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_bumpOffset_le hv₀ hv') (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg hP.1]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add e₁ e₂)) hP.1).trans ?_
    nlinarith [hsize k, mul_le_of_le_one_left (abs_nonneg (qc k).im) hP.2,
      mul_le_mul_of_nonneg_left hx (abs_nonneg (a k).1),
      mul_le_of_le_one_left (mul_nonneg (abs_nonneg (a k).2) (by linarith : (0 : ℝ) ≤ 2 * v)) hP.2]
  · exfalso
    refine hout ?_
    have hk : (k.1 : ℝ) + 1 ≤ F := by exact_mod_cast k.isLt
    have e : (F : ℝ) * t₀ k = k.1 + 1 / 2 := by
      simp only [t₀, windowTime, Prod.snd_zero]
      field_simp
      ring
    obtain ⟨h₀, h₁⟩ := abs_lt.1 hkm
    have hm0 : m = 0 := by
      have a₀ : (-1 : ℝ) < m := by
        by_contra hc
        nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) (show (0 : ℝ) ≤ F by linarith), ht.1]
      have a₁ : (m : ℝ) < 1 := by
        by_contra hc
        nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) (show (0 : ℝ) ≤ F by linarith), ht.2]
      have a₀' : (-1 : ℤ) < m := by exact_mod_cast a₀
      have a₁' : m < 1 := by exact_mod_cast a₁
      omega
    subst hm0
    simp only [Int.cast_zero, sub_zero] at h₀ h₁
    constructor
    · refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < F by linarith)
      nlinarith [(k.1.cast_nonneg : (0 : ℝ) ≤ k.1)]
    · refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < F by linarith)
      nlinarith

/-- The correction in the columns is at most a quarter at every time and vanishes next to every
turn of the seam. -/
theorem abs_columnDepth_le_periodic {F : ℕ} (qc : Fin F → ℂ) (a : Fin F → ℝ × ℝ) {ε' ρ v : ℝ}
    (hρ : 0 < ρ) (hv₀ : 0 < v) (hv : v ≤ 1 / (40 * F)) (hε' : ε' ≤ 1 / (8 * F))
    (hsize : ∀ k, |(qc k).im| + 2 * ρ * |(a k).1| + 2 * v * |(a k).2| ≤ 1 / 4) (t x : ℝ) :
    |columnDepth qc (fun k : Fin F => windowTime F k.1 0) a ρ v t x| ≤ 1 / 4 ∧
      ((∃ j : ℤ, |t - j| < 2 * ε') →
        columnDepth qc (fun k : Fin F => windowTime F k.1 0) a ρ v t x = 0) := by
  rw [show t = Int.fract t + ⌊t⌋ from (Int.fract_add_floor t).symm, Coordinates.columnDepth_add_int]
  obtain ⟨h₀, h₁⟩ := abs_columnDepth_le qc a hρ hv₀ hv hε' hsize
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ x
  refine ⟨h₀, fun ⟨j, hj⟩ => h₁ fun hmem => ?_⟩
  obtain ⟨a₀, a₁⟩ := abs_lt.1 hj
  rcases le_or_gt (j : ℤ) ⌊t⌋ with h | h
  · have : (j : ℝ) ≤ ⌊t⌋ := Int.cast_le.2 h
    linarith [hmem.1, Int.fract_add_floor t]
  · have : (⌊t⌋ : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [hmem.2, Int.fract_add_floor t]

/-- **Thin columns exist**, whatever the factor of the squeeze. -/
theorem exists_columnSize {F : ℕ} (hF : 0 < F) {qc : Fin F → ℂ} (a : Fin F → ℝ × ℝ)
    (h : ∀ k, |(qc k).im| < 1 / 4) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ v : ℝ, 0 < v ∧ v ≤ 1 / (40 * F) ∧
      ∀ k, |(qc k).im| + 2 * ρ * |(a k).1| + 2 * v * |(a k).2| ≤ 1 / 4 := by
  have key : ∀ k, ∀ᶠ x : ℝ in 𝓝 0, |(qc k).im| + 2 * x * (|(a k).1| + |(a k).2|) < 1 / 4 :=
    fun k => ((continuous_const.add ((continuous_const.mul continuous_id).mul
      continuous_const)).continuousAt).eventually_lt continuousAt_const (by simpa using h k)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 key)
  have hF' : (0 : ℝ) < F := Nat.cast_pos.2 hF
  refine ⟨δ / 2, half_pos hδ, min (δ / 2) (1 / (40 * F)), lt_min (half_pos hδ) (by positivity),
    min_le_right _ _, fun k => ?_⟩
  have := hd (show dist (δ / 2) 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith) k
  nlinarith [min_le_left (δ / 2) (1 / (40 * (F : ℝ))), abs_nonneg (a k).2]

/-! ### The coupons -/

variable {hr : Schedule W T l}

theorem IsWindowMove.frame_eq {k : Fin l.length} {μ : Fin 4 → ℝ} {B : Coordinates.SpiderMove}
    (hB : IsWindowMove hr k μ B) : B.frame = windowFrame hr k := by
  ext1
  funext u
  rw [← hB.frame_apply u, hB.origin_eq, screenFrame_window]

/-- **The shears that give a window the rows of the table stand its coupon upright.** -/
theorem state_four_of_gains {k : Fin l.length} {kk : Fin 9} {back : Bool}
    (h : IsTabled hr k kk back) {g : ℕ → ℝ × ℝ} {ν : ℕ → ℝ}
    (hg : ∀ v, ∀ t < 4,
      ScreenShear.kept t (state g (windowFrame hr k (slot l[k.1].order v)) t) =
        ν t * dot3 (realRow kk back t) v ∧
      ScreenShear.moved t (state g (windowFrame hr k (slot l[k.1].order v)) (t + 1)) =
        ν (t + 1) * dot3 (realRow kk back (t + 1)) v ∧
      ScreenShear.moved (t + 1) (state g (windowFrame hr k (slot l[k.1].order v)) (t + 1)) =
        ν t * dot3 (realRow kk back t) v) (v : ℝ × ℝ × ℝ) :
    (state g (windowFrame hr k (slot l[k.1].order v)) 4).2 =
      (ν 3 * (v.1 + v.2.1), ν 4 * (outward l[k.1].positive * v.2.2)) := by
  obtain ⟨-, e₁, e₂⟩ := hg v 3 (by norm_num)
  have e : outward l[k.1].positive = ((flipSign kk back : ℤ) : ℝ) := by
    rw [h.positive_eq, flipSign]
    cases (planFlip kk back).positive <;> simp [outward]
  obtain ⟨r₃, r₄⟩ := planRow_last kk back
  refine Prod.ext ?_ ?_
  · simpa [ScreenShear.moved, dot3, realRow, r₃] using e₂
  · simpa [ScreenShear.moved, dot3, realRow, r₄, e] using e₁

/-- **Squeezed windows with columns**: the straightenings fix the middle, the shears end at the
last two rows of the table with the factors `ν`, and the squeezed middles are inside all ranges
and within the columns. -/
structure IsColumned (hr : Schedule W T l) (μ : Fin l.length → Fin 4 → ℝ)
    (S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (B : Fin l.length → Coordinates.SpiderMove)
    (ν : Fin l.length → ℝ × ℝ) (ε' ρ v b : ℝ) : Prop where
  fixed : ∀ k w, (∀ i, (1 / 400 : ℝ) ≤ bary w i) → S k w = w
  move : ∀ k, IsWindowMove hr k (μ k) (B k)
  ν_pos : ∀ k, 0 < (ν k).1 ∧ 0 < (ν k).2
  rows : ∀ k w, (state (B k).forms ((B k).frame (slot l[k.1].order w)) 4).2 =
    ((ν k).1 * (w.1 + w.2.1), (ν k).2 * (outward l[k.1].positive * w.2.2))
  inner : ∀ k, IsInner (B k) b
  le_corner : ∀ k, b ≤ (B k).corner * (B k).height
  le_width : straightScale n * b ≤ ρ
  le_time : b ≤ v
  width_pos : 0 < ρ
  time_pos : 0 < v
  time_le : v ≤ 1 / (40 * l.length)
  seam_pos : 0 < ε'
  seam_le : ε' ≤ 1 / (8 * l.length)

/-- The square of a flip, with the incoming faces below, reordered. -/
private def couponPoint (k : Fin l.length) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  DualModel.square (q.1, if l[k.1].positive then q.2 else 1 - q.2)

variable {μ : Fin l.length → Fin 4 → ℝ} {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {B : Fin l.length → Coordinates.SpiderMove} {ν : Fin l.length → ℝ × ℝ} {ε' ρ v b : ℝ}

/-- **The coupon of a window is in the part of the picture in it.** -/
theorem square_mem_windowPart (hid : ∀ k w, (∀ i, (1 / 400 : ℝ) ≤ bary w i) → S k w = w)
    (k : Fin l.length) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    spider (centres W (hr.depth (k.1 + 1))) l[k.1] (S k) l.length k (DualModel.square q) ∈
      windowPart hr S k := by
  have hs : slot l[k.1].order (DualModel.square q) ∈ solid :=
    slot_mem_solid _ fun i => (DualModel.square_mem_openTetrahedron hq i).le
  have hS := straighten_square l[k.1].order (hid k) le_rfl hq
  refine ⟨Or.inl (mem_iUnion.2 ⟨k, DualModel.square q, Or.inl (mem_image_of_mem _ hq), ?_⟩),
    ?_, ?_⟩
  · rw [show (centres W ∘ hr.time) (((k.1 : ℝ) + 1 / 2) / l.length) =
      centres W (hr.depth (k.1 + 1)) from centres_time_middle hr k]
  · exact ⟨_, hs, by simp [spider, straightPoint, toSpace, hS, quadCorner]⟩
  · simp only [spider, toSpace, hS]
    exact (abs_windowTime_sub_le k hs).1.trans (by norm_num)

/-- **The moved middle of a window is inside the page.** -/
theorem columnPoint_mem {B : Coordinates.SpiderMove} {k : Fin l.length} {μ : Fin 4 → ℝ}
    (hB : IsWindowMove hr k μ B) (hid : ∀ k w, (∀ i, (1 / 400 : ℝ) ≤ bary w i) → S k w = w)
    (hmaps : ∀ p ∈ windowPart hr S k, B.apply 1 p ∈ windowRoom hr k (1 / 20) ∨ p ∈ B.still) :
    straightPoint (Coordinates.screenUnframe B.origin B.shiftVec) ∈ openHexagon n := by
  have hq : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ unitSquare := by norm_num [unitSquare]
  have hp := square_mem_windowPart (hr := hr) hid k hq
  have h0 : slot l[k.1].order (0 : ℝ × ℝ × ℝ) = 0 := DualModel.bary_injective (funext fun i => by
    simp only [bary_slot]
    have hb : ∀ m, bary (0 : ℝ × ℝ × ℝ) m = 1 / 4 := fun m => by fin_cases m <;> simp [bary]
    simp only [hb])
  have e0 : DualModel.square (1 / 2, 1 / 2) = 0 := by simp [DualModel.square, Prod.ext_iff]
  have hs : S k (0 : ℝ × ℝ × ℝ) = 0 := hid k 0 fun m => by fin_cases m <;> norm_num [bary]
  have horig : spider (centres W (hr.depth (k.1 + 1))) l[k.1] (S k) l.length k
      (DualModel.square (1 / 2, 1 / 2)) = B.origin := by
    rw [hB.origin_eq, e0]
    simp only [spider, h0, hs, quadCorner]
  rw [horig] at hp
  have hf : Coordinates.screenFrame B.origin B.origin = 0 := by
    simp [Coordinates.screenFrame, Prod.ext_iff]
  rcases hmaps _ hp with h | h
  · have e : B.apply 1 B.origin = Coordinates.screenUnframe B.origin B.shiftVec := by
      have hst : ScreenShear.staged B.forms B.ratio B.range 1 (0 : ℝ × ℝ × ℝ) = 0 := by
        have := ScreenShear.staged_core (g := B.forms) (v := (0 : ℝ × ℝ × ℝ)) (s := 0)
          (zero_lt_one.trans_le hB.one_le_ratio) hB.range_pos
          (fun i _ => by simpa using (ScreenShear.reach_pos (zero_lt_one.trans_le hB.one_le_ratio)
            hB.range_pos i).le)
          (fun i _ => by simpa using (ScreenShear.width_pos (zero_lt_one.trans_le hB.one_le_ratio)
            hB.range_pos i).le)
        simpa using this
      rw [Coordinates.SpiderMove.apply, Coordinates.SpiderMove.inFrame, hf, map_zero,
        squeezeTo, smul_zero, map_zero, hst,
        Coordinates.SpiderMove.bend_of_abs_le hB.toIsFit (by
          simpa using (mul_pos hB.corner_pos hB.height_pos).le), one_smul, zero_add]
    rw [← e]
    exact (offSlits_of_mem_straightDomain
      (windowRoom_mem_straightDomain hr (by norm_num) h).2).2
  · have h' := h.2.1
    rw [hf] at h'
    simp at h'
    linarith [hB.range_pos]

/-- The depth of a column is inside. -/
theorem abs_columnPoint_im_lt {B : Coordinates.SpiderMove}
    (h : straightPoint (Coordinates.screenUnframe B.origin B.shiftVec) ∈ openHexagon n) :
    |(columnPoint n B).im| < 1 / 4 := by
  simpa [columnPoint, slant] using Coordinates.abs_im_straightPos_lt h


/-- **With given columns every small factor of the squeeze will do.** -/
theorem eventually_isColumned (hid : ∀ k w, (∀ i, (1 / 400 : ℝ) ≤ bary w i) → S k w = w)
    (hB : ∀ k, IsWindowMove hr k (μ k) (B k)) (hν : ∀ k, 0 < (ν k).1 ∧ 0 < (ν k).2)
    (hrows : ∀ k w, (state (B k).forms ((B k).frame (slot l[k.1].order w)) 4).2 =
      ((ν k).1 * (w.1 + w.2.1), (ν k).2 * (outward l[k.1].positive * w.2.2)))
    (hρ : 0 < ρ) (hv₀ : 0 < v) (hv : v ≤ 1 / (40 * l.length)) (hε'₀ : 0 < ε')
    (hε' : ε' ≤ 1 / (8 * l.length)) :
    ∃ b > 0, ∀ᶠ x in 𝓝[>] (0 : ℝ),
      IsColumned hr μ S (fun k => { B k with factor := x }) ν ε' ρ v b := by
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun k => (ge_mem_nhds (mul_pos (hB k).corner_pos (hB k).height_pos) :
      ∀ᶠ c in 𝓝 (0 : ℝ), c ≤ (B k).corner * (B k).height))
  have hs := Coordinates.straightScale_pos n
  set b := min (δ / 2) (min (ρ / straightScale n) v)
  have hb₀ : 0 < b := lt_min (half_pos hδ) (lt_min (div_pos hρ hs) hv₀)
  refine ⟨b, hb₀, ?_⟩
  have hin : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ k, IsInner { B k with factor := x } b :=
    eventually_all.2 fun k => nhdsWithin_le_nhds
      (eventually_isInner (B k) (zero_lt_one.trans_le (hB k).one_le_ratio) (hB k).range_pos hb₀)
  filter_upwards [hin, Ioc_mem_nhdsGT zero_lt_one] with x hx hx₁
  exact {
    fixed := hid
    move := fun k => ⟨⟨(hB k).one_le_ratio, (hB k).range_pos, hx₁, (hB k).height_pos,
      (hB k).corner_pos, (hB k).corner_le⟩, (hB k).origin_eq, (hB k).frame_apply, (hB k).shift_eq,
      (hB k).height_eq⟩
    ν_pos := hν
    rows := hrows
    inner := hx
    le_corner := fun k => hb (show dist b 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hb₀]
      linarith [min_le_left (δ / 2) (min (ρ / straightScale n) v)]) k
    le_width := (le_div_iff₀' hs).1 ((min_le_right _ _).trans (min_le_left _ _))
    le_time := (min_le_right _ _).trans (min_le_right _ _)
    width_pos := hρ
    time_pos := hv₀
    time_le := hv
    seam_pos := hε'₀
    seam_le := hε' }

/-- Off half the margins are positive. -/
private theorem one_sub_pos {ε : ℝ} (k : Fin l.length) (hε : ε ≤ 1 / (4 * l.length)) :
    0 < 1 - 2 * ε := by
  have hF : (1 : ℝ) ≤ l.length := by exact_mod_cast Nat.succ_le_of_lt k.pos
  have : ε ≤ 1 / 4 := hε.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  linarith

namespace IsColumned

variable (h : IsColumned hr μ S B ν ε' ρ v b) {M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  (hM : IsMoved hr S B M) {ι : Type*} [Fintype ι] {q : ι → ℂ} {m : ι → ℝ} {ρ' η ε : ℝ}

include h

/-- The columns are apart. -/
theorem apart (qc : Fin l.length → ℂ) : Pairwise fun i j : Fin l.length =>
    3 * ρ ≤ |(qc i).re - (qc j).re| ∨
      ∀ m : ℤ, 3 * v ≤ |windowTime l.length i.1 0 - windowTime l.length j.1 0 - m| :=
  columns_apart qc ρ h.time_le

theorem bounds (k : Fin l.length) : ε' ≤ 1 / 4 ∧ v < 1 / 4 := by
  have hF : (1 : ℝ) ≤ l.length := by exact_mod_cast Nat.succ_le_of_lt k.pos
  refine ⟨h.seam_le.trans ?_, h.time_le.trans_lt ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- A time within the stretch of a column keeps off the seam and off the margins. -/
private theorem time_near (k : Fin l.length) {u : ℝ} (hu : |u| < b)
    (hε : ε ≤ 1 / (4 * l.length)) :
    windowTime l.length k.1 0 - u ∈ Icc (2 * ε') (1 - 2 * ε') ∧
      windowTime l.length k.1 0 - u ∈ Ioo ε (1 - ε) := by
  have hF : (1 : ℝ) ≤ l.length := by exact_mod_cast Nat.succ_le_of_lt k.pos
  have hk : (k.1 : ℝ) + 1 ≤ l.length := by exact_mod_cast k.isLt
  have ht : (l.length : ℝ) * windowTime l.length k.1 0 = k.1 + 1 / 2 := by
    simp only [windowTime, Prod.snd_zero]
    field_simp
    ring
  have hv := h.time_le
  have hs := h.seam_le
  rw [le_div_iff₀ (by positivity)] at hv hs hε
  obtain ⟨a₀, a₁⟩ := abs_lt.1 (hu.trans_le h.le_time)
  have hL : (0 : ℝ) < l.length := zero_lt_one.trans_le hF
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine le_of_mul_le_mul_left ?_ hL
    nlinarith [(k.1.cast_nonneg : (0 : ℝ) ≤ k.1)]
  · refine le_of_mul_le_mul_left ?_ hL
    nlinarith
  · refine lt_of_mul_lt_mul_left ?_ hL.le
    nlinarith [(k.1.cast_nonneg : (0 : ℝ) ≤ k.1)]
  · refine lt_of_mul_lt_mul_left ?_ hL.le
    nlinarith

/-- The time of a height about a moved middle. -/
private theorem time_centre (k : Fin l.length) (hε : 1 - 2 * ε ≠ 0) (u : ℝ) :
    1 - ε - (1 - 2 * ε) * ((windowCentre n ε (B k)).2 + (windowScale n ε).2 * u) =
      windowTime l.length k.1 0 - u := by
  have h0 := Coordinates.screenTime_screen n hε (B k).origin
  simp only [screenTime] at h0
  rw [(h.move k).origin_eq] at h0
  simp only [windowCentre, windowScale, (h.move k).origin_eq]
  rw [mul_add (1 - 2 * ε), ← mul_assoc (1 - 2 * ε), mul_one_div, div_self hε, one_mul]
  simp only [toSpace] at h0 ⊢
  linarith

include hM

/-- The moved coupon on the screen before the columns. -/
private theorem screen_coupon (ε : ℝ) (k : Fin l.length) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    let x := spider (centres W (hr.depth (k.1 + 1))) l[k.1] (S k) l.length k (couponPoint k p)
    let Y := (B k).factor * ((ν k).1 * (3 / 5 * Real.sqrt 2 * (p.1 - 1 / 2)))
    let Z := (B k).factor * ((ν k).2 * ((p.2 - 1 / 2) / 10))
    x ∈ straightSupport hr S ∧ |Y| < b ∧ |Z| < b ∧ screen n ε (M x) =
      ((screen n ε (B k).origin).1 + straightScale n * ((B k).factor *
          dot3 (depthForm (position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex))
            (couponPoint k p) + (B k).shift.1),
        (windowCentre n ε (B k)).1 + (windowScale n ε).1 * Y,
        (windowCentre n ε (B k)).2 + (windowScale n ε).2 * Z) := by
  intro x Y Z
  have hB := h.move k
  set σ := l[k.1].order
  set w := couponPoint k p with hw
  have hq' : ((p.1, if l[k.1].positive then p.2 else 1 - p.2) : ℝ × ℝ) ∈ unitSquare := by
    obtain ⟨h₁, h₂, h₃⟩ := hp
    refine ⟨h₁, ?_⟩
    cases l[k.1].positive <;> constructor <;> simp <;> linarith
  have hwin := square_mem_windowPart (hr := hr) h.fixed k hq'
  obtain ⟨hxr, hgn, hst⟩ := h.inner k (slot σ w)
    (slot_mem_solid σ fun i => (DualModel.square_mem_openTetrahedron hq' i).le)
  set v₀ := (B k).frame (slot σ w)
  set z := state (B k).forms v₀ 4
  have hz : (B k).factor • z = ((B k).factor * v₀.1, (B k).factor * z.2.1,
      (B k).factor * z.2.2) := by
    simp [z, ← ScreenShear.state_fst (g := (B k).forms) (v := v₀) 4, Prod.ext_iff]
  have hinF : (B k).inFrame 1 (Coordinates.screenFrame (B k).origin x) =
      (B k).factor • z + (B k).shiftVec := by
    have hsq : squeezeTo (B k).factor 1 (S k (slot σ w)) = (B k).factor • slot σ w :=
      squeezeTo_straighten_square _ (h.fixed k) le_rfl _ hq'
    rw [screenFrame_spider hB, Coordinates.SpiderMove.inFrame,
      ContinuousLinearEquiv.symm_apply_apply, hsq, map_smul,
      ScreenShear.staged_core (zero_lt_one.trans_le hB.one_le_ratio) hB.range_pos hxr hgn,
      Coordinates.SpiderMove.bend_of_abs_le hB.toIsFit ?_, one_smul]
    have := ((norm_snd_le _).trans (norm_snd_le _)).trans (hst.le.trans (h.le_corner k))
    simpa [Real.norm_eq_abs] using this
  have hw₁ : w.1 + w.2.1 = 3 / 5 * Real.sqrt 2 * (p.1 - 1 / 2) := by
    simp only [hw, couponPoint, DualModel.square]
    ring
  have hw₂ : outward l[k.1].positive * w.2.2 = (p.2 - 1 / 2) / 10 := by
    simp only [hw, couponPoint, DualModel.square]
    cases l[k.1].positive
    · simp [outward]
      ring
    · simp [outward]
  have hrow : z.2 = ((ν k).1 * (w.1 + w.2.1), (ν k).2 * (outward l[k.1].positive * w.2.2)) :=
    h.rows k w
  rw [hw₁, hw₂] at hrow
  have hfst : v₀.1 = dot3 (depthForm (position (centres W (hr.depth (k.1 + 1))) ∘
      l[k.1].vertex)) w := by
    simp only [v₀, hB.frame_eq]
    rw [show windowFrame hr k (slot σ w) = _ from windowFrame_slot hr k w]
    rfl
  have hn : |(B k).factor * z.2.1| < b ∧ |(B k).factor * z.2.2| < b := by
    have h₁ := ((norm_fst_le _).trans (norm_snd_le ((B k).factor • z))).trans_lt hst
    have h₂ := ((norm_snd_le _).trans (norm_snd_le ((B k).factor • z))).trans_lt hst
    exact ⟨by simpa [Real.norm_eq_abs] using h₁, by simpa [Real.norm_eq_abs] using h₂⟩
  rw [hrow] at hn
  refine ⟨hwin.1, hn.1, hn.2, ?_⟩
  rw [(hM.eventually_move k x hwin).self_of_nhds, (B k).screen_apply, hinF, hz, hfst, hrow]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Coordinates.SpiderMove.shiftVec, windowCentre, windowScale, Y, Z] <;> ring

variable (hρ' : 0 < ρ') (hε : ε ≤ 1 / (4 * l.length))

include hρ' hε

/-- **The coupon on the screen is an upright rectangle** about the moved middle. -/
theorem shownSquare_eq (k : Fin l.length) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    shownSquare (centres W ∘ hr.time) l S
        (flatScreen n ε q m ε' ρ' η (fun k => columnPoint n (B k))
          (fun k : Fin l.length => windowTime l.length k.1 0)
          (fun k => columnSlope hr k (ν k)) ρ v ∘ screen n ε ∘ M) k p =
      (1 / 2,
        (windowCentre n ε (B k)).1 + (windowScale n ε).1 *
          ((B k).factor * ((ν k).1 * (3 / 5 * Real.sqrt 2 * (p.1 - 1 / 2)))),
        (windowCentre n ε (B k)).2 + (windowScale n ε).2 *
          ((B k).factor * ((ν k).2 * ((p.2 - 1 / 2) / 10)))) := by
  obtain ⟨hε'4, hv4⟩ := h.bounds k
  have hε2 := one_sub_pos k hε
  obtain ⟨-, hn₁, hn₂, hscreen⟩ := h.screen_coupon hM ε k hp
  set w := couponPoint k p with hw
  set X₀ := (screen n ε (B k).origin).1
  set Y := (B k).factor * ((ν k).1 * (3 / 5 * Real.sqrt 2 * (p.1 - 1 / 2))) with hY
  set Z := (B k).factor * ((ν k).2 * ((p.2 - 1 / 2) / 10)) with hZ
  show flatScreen n ε q m ε' ρ' η _ _ _ ρ v (screen n ε (M (spider _ _ _ _ _ _))) = _
  rw [show (centres W ∘ hr.time) (((k.1 : ℝ) + 1 / 2) / l.length) =
    centres W (hr.depth (k.1 + 1)) from centres_time_middle hr k]
  rw [show DualModel.square (p.1, if l[k.1].positive then p.2 else 1 - p.2) = w from rfl, hscreen]
  set y : ℝ × ℝ × ℝ := (X₀ + straightScale n * ((B k).factor *
      dot3 (depthForm (position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex)) w +
        (B k).shift.1),
    (windowCentre n ε (B k)).1 + (windowScale n ε).1 * Y,
    (windowCentre n ε (B k)).2 + (windowScale n ε).2 * Z) with hy
  have hcentre : screen n ε (Coordinates.screenUnframe (B k).origin (B k).shiftVec) =
      (X₀ + straightScale n * (B k).shift.1,
        (windowCentre n ε (B k)).1, (windowCentre n ε (B k)).2) := by
    rw [Coordinates.screen_eq_add n ε (B k).origin, Coordinates.screenFrame_screenUnframe]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [Coordinates.SpiderMove.shiftVec, windowCentre, X₀]
  have hdY : mid n + 3 / 4 * (y.2.1 - 1 / 2) - (columnPoint n (B k)).re =
      straightScale n * Y := by
    rw [← screenPage_columnPoint n ε, hcentre, hy]
    simp only [screenPage, windowScale]
    ring
  have hqim : (columnPoint n (B k)).im = 1 / 2 - (X₀ + straightScale n * (B k).shift.1) := by
    rw [← screenPage_columnPoint n ε, hcentre]
    rfl
  have hdH : 1 - ε - (1 - 2 * ε) * y.2.2 - windowTime l.length k.1 0 - ((0 : ℤ) : ℝ) = -Z := by
    rw [hy, Int.cast_zero]
    linarith [h.time_centre k hε2.ne' Z]
  rw [Coordinates.flatScreen_of_still n ε q m ε' ρ' η _ _ _ ρ v hρ' h.seam_pos hε'4
      (Or.inl (by
        rw [screenTime, hy, h.time_centre k hε2.ne' Z]
        exact (h.time_near k hn₂ hε).1)),
    Coordinates.columnScreen_near n ε _ _ _ ρ v h.width_pos h.time_pos hv4.le (h.apart _)
      (i := k) (k := 0) (x := y)
      (by
        rw [hdY, abs_mul, abs_of_pos (Coordinates.straightScale_pos n)]
        exact (mul_le_mul_of_nonneg_left hn₁.le (Coordinates.straightScale_pos n).le).trans
          h.le_width)
      (by rw [hdH, abs_neg]; exact hn₂.le.trans h.le_time),
    hdY, hdH, hqim, hy]
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  simp only [columnSlope, hY, hZ]
  set D := depthForm (position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex)
  obtain ⟨hν₁, hν₂⟩ := h.ν_pos k
  simp only [hw, couponPoint, DualModel.square, dot3]
  cases l[k.1].positive
  · simp only [outward, Bool.false_eq_true, if_false]
    field_simp
    ring
  · simp only [outward, if_true]
    field_simp
    ring

/-- **The coupons stand upright**, the incoming faces below and left before right. -/
theorem upright (k : Fin l.length) :
    let G := flatScreen n ε q m ε' ρ' η (fun k => columnPoint n (B k))
      (fun k : Fin l.length => windowTime l.length k.1 0)
      (fun k => columnSlope hr k (ν k)) ρ v ∘ screen n ε ∘ M
    (shownSquare (centres W ∘ hr.time) l S G k (0, 0)).2.1 <
        (shownSquare (centres W ∘ hr.time) l S G k (1, 1)).2.1 ∧
      (shownSquare (centres W ∘ hr.time) l S G k (0, 0)).2.2 <
        (shownSquare (centres W ∘ hr.time) l S G k (1, 1)).2.2 ∧
      ∀ p ∈ unitSquare, shownSquare (centres W ∘ hr.time) l S G k p =
        shownPlaque (centres W ∘ hr.time) l S G k p := by
  intro G
  have h00 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by norm_num [unitSquare]
  have h11 : ((1, 1) : ℝ × ℝ) ∈ unitSquare := by norm_num [unitSquare]
  have e := fun p (hp : p ∈ unitSquare) =>
    h.shownSquare_eq hM (q := q) (m := m) (η := η) hρ' hε k hp
  obtain ⟨hY, hH⟩ := windowScale_pos (n := n) (ε := ε) (by linarith [one_sub_pos k hε])
  obtain ⟨hν₁, hν₂⟩ := h.ν_pos k
  have hl := (h.move k).factor_mem.1
  have hs : 0 < Real.sqrt 2 := by positivity
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · rw [e _ h00, e _ h11]
    have := mul_pos hY (mul_pos hl (mul_pos hν₁ hs))
    simp only
    linarith
  · rw [e _ h00, e _ h11]
    have := mul_pos hH (mul_pos hl hν₂)
    simp only
    linarith
  · rw [shownPlaque, e _ h00, e _ h11, e _ hp]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- **The rectangles are in the cube.** -/
theorem plaque_mem (k : Fin l.length) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    shownPlaque (centres W ∘ hr.time) l S
      (flatScreen n ε q m ε' ρ' η (fun k => columnPoint n (B k))
        (fun k : Fin l.length => windowTime l.length k.1 0)
        (fun k => columnSlope hr k (ν k)) ρ v ∘ screen n ε ∘ M) k p ∈ openCube := by
  rw [← (h.upright hM (q := q) (m := m) (η := η) hρ' hε k).2.2 p hp,
    h.shownSquare_eq hM hρ' hε k hp]
  obtain ⟨hx, -, hZ, hscreen⟩ := h.screen_coupon hM ε k hp
  obtain ⟨-, hY₀, hY₁⟩ := Coordinates.screen_mem (ε := ε) (hM.mem_hexagon _ hx)
  rw [hscreen] at hY₀ hY₁
  simp only at hY₀ hY₁
  have hε2 := one_sub_pos k hε
  obtain ⟨t₀, t₁⟩ := (h.time_near k hZ hε).2
  rw [← h.time_centre k hε2.ne'] at t₀ t₁
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · constructor <;> simp only <;> linarith
  · constructor <;> simp only <;> refine lt_of_mul_lt_mul_left ?_ hε2.le <;> linarith

/-- **Two rectangles are apart in height.** -/
theorem plaque_apart (k k' : Fin l.length) {p p' : ℝ × ℝ} (hp : p ∈ unitSquare)
    (hp' : p' ∈ unitSquare) :
    let G := flatScreen n ε q m ε' ρ' η (fun k => columnPoint n (B k))
      (fun k : Fin l.length => windowTime l.length k.1 0)
      (fun k => columnSlope hr k (ν k)) ρ v ∘ screen n ε ∘ M
    shownPlaque (centres W ∘ hr.time) l S G k p = shownPlaque (centres W ∘ hr.time) l S G k' p' →
      k = k' := by
  intro G e
  by_contra hne
  have hε2 := one_sub_pos k hε
  rw [← (h.upright hM (q := q) (m := m) (η := η) hρ' hε k).2.2 p hp,
    ← (h.upright hM (q := q) (m := m) (η := η) hρ' hε k').2.2 p' hp',
    h.shownSquare_eq hM (q := q) (m := m) (η := η) hρ' hε k hp,
    h.shownSquare_eq hM (q := q) (m := m) (η := η) hρ' hε k' hp'] at e
  have eH := congrArg (fun x : ℝ × ℝ × ℝ => 1 - ε - (1 - 2 * ε) * x.2.2) e
  simp only [h.time_centre _ hε2.ne'] at eH
  obtain ⟨-, -, h₁, -⟩ := h.screen_coupon hM ε k hp
  obtain ⟨-, -, h₂, -⟩ := h.screen_coupon hM ε k' hp'
  have hle := h.time_le
  have hF : (1 : ℝ) ≤ l.length := by exact_mod_cast Nat.succ_le_of_lt k.pos
  rw [le_div_iff₀ (by positivity)] at hle
  have hsep := one_le_mul_abs_windowTime_sub hne 0
  rw [Int.cast_zero, sub_zero, show windowTime l.length k.1 0 - windowTime l.length k'.1 0 =
    (B k).factor * ((ν k).2 * ((p.2 - 1 / 2) / 10)) -
      (B k').factor * ((ν k').2 * ((p'.2 - 1 / 2) / 10)) by linarith] at hsep
  nlinarith [abs_sub ((B k).factor * ((ν k).2 * ((p.2 - 1 / 2) / 10)))
    ((B k').factor * ((ν k').2 * ((p'.2 - 1 / 2) / 10))), h₁.trans_le h.le_time,
    h₂.trans_le h.le_time]

end IsColumned

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
