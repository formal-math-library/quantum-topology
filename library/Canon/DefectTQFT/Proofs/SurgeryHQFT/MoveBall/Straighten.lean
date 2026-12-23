/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.System
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LensMap
import Canon.Lemmas.Analysis.SmoothSaturation
import Canon.Lemmas.Analysis.SmoothTransitionBound
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Standing the inward rays of the faces along a direction

A small shift of the model tetrahedron along its faces, near their barycentres only, carries the
rays towards the centre to segments of the given direction `(a, b, 1)`.  Its scale `c` may be any
small enough positive number when `|a|` and `|b|` are below `1 / 2`.  It is a smooth bijection of
the tetrahedron that fixes its boundary and keeps the depth below each face where it moves points.

## Main definitions

* `DefectTQFT.MoveBall.slide`: the direction of the shift at a face.
* `DefectTQFT.MoveBall.IsScale`: the scales fit for a direction.
* `DefectTQFT.MoveBall.straighten`: the map.

## Main results

* `DefectTQFT.MoveBall.straighten_injOn`, `DefectTQFT.MoveBall.straighten_surjOn`: bijectivity.
* `DefectTQFT.MoveBall.straighten_inward`: the rays after the shift.
* `DefectTQFT.MoveBall.det3_straighten_pos`: the orientation is kept.
-/

open Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg)

/-- The linear part of a barycentric coordinate. -/
def baryRate (j : Fin 4) (v : ℝ × ℝ × ℝ) : ℝ :=
  bary v j - 1 / 4

theorem bary_add_smul (j : Fin 4) (w v : ℝ × ℝ × ℝ) (s : ℝ) :
    bary (w + s • v) j = bary w j + s * baryRate j v := by
  fin_cases j <;> simp [baryRate, bary] <;> ring

/-- The bound of a shift: the depth up to which the rays become parallel. -/
def shiftBound : ℝ :=
  1 / 1000000

/-- The cutoff of a shift: one next to the face, zero from the depth `1 / 200` on. -/
def fade (d : ℝ) : ℝ :=
  1 - Real.smoothTransition (400 * d - 1)

/-- The amount of the shift at a depth: the depth saturated at `shiftBound`, back to zero far
from the face.  It never grows faster than the depth. -/
def push (d : ℝ) : ℝ :=
  Real.smoothSaturation (shiftBound / 2) d * fade d

/-- The amount of the shift of scale `c` at a depth: saturated at `c * shiftBound` and back to zero
at the depth `√c / 200`, so that it falls at a rate of order `√c` at most. -/
def scaledPush (c d : ℝ) : ℝ :=
  c * Real.smoothSaturation (shiftBound / 2) (d / c) * fade (d / √c)

/-- The window around the middle of the face opposite `j`. -/
def window (j : Fin 4) (w : ℝ × ℝ × ℝ) : ℝ :=
  Real.smoothTransition (20 * bary w (j.succAbove 0) - 1) *
    Real.smoothTransition (20 * bary w (j.succAbove 1) - 1) *
      Real.smoothTransition (20 * bary w (j.succAbove 2) - 1)

/-- The multiple of the direction `(a, b, 1)` that ends a ray of the face opposite `j`. -/
def rise (e : ℝ × ℝ) (j : Fin 4) : ℝ :=
  1 / (4 * baryRate j (e.1, e.2, 1))

/-- The direction of the shift at the face opposite `j`, in that face. -/
def slide (e : ℝ × ℝ) (j : Fin 4) : ℝ × ℝ × ℝ :=
  leg j 1 + rise e j • (e.1, e.2, 1)

/-- The amount of the shift of scale `c` at the face opposite `j`. -/
def shiftBy (c : ℝ) (j : Fin 4) (w : ℝ × ℝ × ℝ) : ℝ :=
  scaledPush c (4 * bary w j) * window j w

/-- **The shift of scale `c` that stands the inward rays along a direction.** -/
def straighten (c : ℝ) (e : ℝ × ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  w + ∑ j, shiftBy c j w • slide e j

/-- A scale at which the shift along the direction `(a, b, 1)` stays small. -/
structure IsScale (c : ℝ) (e : ℝ × ℝ) : Prop where
  /-- The scale is positive. -/
  pos : 0 < c
  /-- The scale is at most one. -/
  le_one : c ≤ 1
  /-- The scale is small where `|a|` is near `1 / 2`. -/
  abs_fst_le : |e.1| ≤ 1 / 2 - c / 3
  /-- The scale is small where `|b|` is near `1 / 2`. -/
  abs_snd_le : |e.2| ≤ 1 / 2 - c / 3

theorem IsSlope.isScale {e : ℝ × ℝ} (he : IsSlope e) : IsScale 1 e :=
  ⟨one_pos, le_rfl, he.1.trans (by norm_num), he.2.trans (by norm_num)⟩

theorem push_eq {d : ℝ} (h : |d| ≤ shiftBound / 2) : push d = d := by
  have hd : d ≤ 1 / 2000000 := (le_abs_self d).trans (h.trans (by norm_num [shiftBound]))
  rw [push, fade, Real.smoothSaturation.of_abs_le (by norm_num [shiftBound]) h,
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

theorem push_zero : push 0 = 0 :=
  push_eq (by norm_num [shiftBound])

theorem push_eq_zero {d : ℝ} (h : 1 / 200 ≤ d) : push d = 0 := by
  simp [push, fade, Real.smoothTransition.one_of_one_le (show 1 ≤ 400 * d - 1 by linarith)]

theorem fade_mem (d : ℝ) : fade d ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem saturation_mem {d : ℝ} (h : 0 ≤ d) :
    Real.smoothSaturation (shiftBound / 2) d ∈ Icc 0 shiftBound := by
  have hb : (0 : ℝ) < shiftBound / 2 := by norm_num [shiftBound]
  exact ⟨Real.smoothSaturation.nonneg hb h,
    ((le_abs_self _).trans (Real.smoothSaturation.abs_le hb d)).trans (by linarith)⟩

theorem push_mem {d : ℝ} (h : 0 ≤ d) : push d ∈ Icc 0 shiftBound :=
  ⟨mul_nonneg (saturation_mem h).1 (fade_mem d).1,
    (mul_le_of_le_one_right (saturation_mem h).1 (fade_mem d).2).trans (saturation_mem h).2⟩

theorem scaledPush_one (d : ℝ) : scaledPush 1 d = push d := by
  simp [scaledPush, push]

theorem scaledPush_mem {c d : ℝ} (hc : 0 < c) (h : 0 ≤ d) :
    scaledPush c d ∈ Icc 0 (c * shiftBound) := by
  obtain ⟨s₀, s₁⟩ := saturation_mem (div_nonneg h hc.le)
  exact ⟨mul_nonneg (mul_nonneg hc.le s₀) (fade_mem _).1,
    (mul_le_of_le_one_right (mul_nonneg hc.le s₀) (fade_mem _).2).trans
      (mul_le_mul_of_nonneg_left s₁ hc.le)⟩

theorem scaledPush_eq_zero {c d : ℝ} (hc : 0 < c) (h : √c / 200 ≤ d) : scaledPush c d = 0 := by
  have : 1 / 200 ≤ d / √c := by rw [le_div_iff₀ (Real.sqrt_pos.2 hc)]; linarith
  simp [scaledPush, fade, Real.smoothTransition.one_of_one_le
    (show 1 ≤ 400 * (d / √c) - 1 by linarith)]

theorem scaledPush_eq {c d : ℝ} (hc : 0 < c ∧ c ≤ 1) (h : |d| ≤ c * (shiftBound / 2)) :
    scaledPush c d = d := by
  have h₁ : |d / c| ≤ shiftBound / 2 := by
    rw [abs_div, abs_of_pos hc.1, div_le_iff₀ hc.1]
    linarith
  have h₂ : d / √c ≤ 1 / 400 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hc.1)]
    have : c ≤ √c := Real.le_sqrt_of_sq_le (by nlinarith)
    have := le_abs_self d
    simp only [shiftBound] at h
    linarith
  rw [scaledPush, fade, Real.smoothSaturation.of_abs_le (by norm_num [shiftBound]) h₁,
    Real.smoothTransition.zero_of_nonpos (by linarith), mul_div_cancel₀ _ hc.1.ne', sub_zero,
    mul_one]

theorem hasDerivAt_scaledPush {c : ℝ} (hc : 0 < c) (d : ℝ) :
    HasDerivAt (scaledPush c)
      (Real.saturationSlope (shiftBound / 2) (d / c) * fade (d / √c) -
        c * Real.smoothSaturation (shiftBound / 2) (d / c) *
          (deriv Real.smoothTransition (400 * (d / √c) - 1) * (400 / √c))) d := by
  have hT : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (400 * (d / √c) - 1)) (400 * (d / √c) - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hf := (hT.comp d ((((hasDerivAt_id d).div_const √c).const_mul 400).sub_const 1)).const_sub 1
  have hs := ((Real.smoothSaturation.hasDerivAt (shiftBound / 2) (d / c)).comp d
    ((hasDerivAt_id d).div_const c)).const_mul c
  refine (hs.mul hf).congr_deriv ?_
  simp only [fade, Function.comp_apply, id_eq]
  field_simp
  ring

/-- The amount of a shift falls slowly. -/
theorem le_deriv_scaledPush {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) :
    -(√c / 100) ≤ deriv (scaledPush c) d := by
  rw [(hasDerivAt_scaledPush hc d).deriv]
  obtain ⟨s₀, s₁⟩ := saturation_mem (div_nonneg hd hc.le)
  have h₁ := mul_nonneg (Real.smoothSaturation.slope_mem (shiftBound / 2) (d / c)).1
    (fade_mem (d / √c)).1
  have hr := Real.sqrt_pos.2 hc
  have e : c * (400 / √c) = 400 * √c := by
    field_simp
    rw [Real.sq_sqrt hc.le]
  have hD := Real.smoothTransition.deriv_le (400 * (d / √c) - 1)
  have hD₀ : 0 ≤ deriv Real.smoothTransition (400 * (d / √c) - 1) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h₂ : c * Real.smoothSaturation (shiftBound / 2) (d / c) *
      (deriv Real.smoothTransition (400 * (d / √c) - 1) * (400 / √c)) ≤ √c / 100 := by
    rw [show c * Real.smoothSaturation (shiftBound / 2) (d / c) *
      (deriv Real.smoothTransition (400 * (d / √c) - 1) * (400 / √c)) =
      Real.smoothSaturation (shiftBound / 2) (d / c) *
        deriv Real.smoothTransition (400 * (d / √c) - 1) * (c * (400 / √c)) by ring, e]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul s₁ hD hD₀ (s₀.trans s₁))
      (by positivity)).trans ?_
    simp only [shiftBound]
    linarith
  linarith

theorem window_mem (j : Fin 4) (w : ℝ × ℝ × ℝ) : window j w ∈ Icc (0 : ℝ) 1 := by
  have h := fun a => Real.smoothTransition.nonneg a
  have h' := fun a => Real.smoothTransition.le_one a
  exact ⟨mul_nonneg (mul_nonneg (h _) (h _)) (h _),
    mul_le_one₀ (mul_le_one₀ (h' _) (h _) (h' _)) (h _) (h' _)⟩

theorem window_eq_one {j : Fin 4} {w : ℝ × ℝ × ℝ} (h : ∀ i ≠ j, 1 / 10 ≤ bary w i) :
    window j w = 1 := by
  have := fun i => h (j.succAbove i) (Fin.succAbove_ne j i)
  rw [window, Real.smoothTransition.one_of_one_le (by linarith [this 0]),
    Real.smoothTransition.one_of_one_le (by linarith [this 1]),
    Real.smoothTransition.one_of_one_le (by linarith [this 2])]
  norm_num

theorem window_eq_zero {i j : Fin 4} (hij : i ≠ j) {w : ℝ × ℝ × ℝ} (h : bary w i ≤ 1 / 20) :
    window j w = 0 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
  have : Real.smoothTransition (20 * bary w (j.succAbove k) - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  fin_cases k <;> simp at this <;> simp [window, this]

/-- The shift at a face is zero unless the point is near that face and away from the others. -/
theorem shiftBy_ne_zero {c : ℝ} (hc : 0 < c ∧ c ≤ 1) {j : Fin 4} {w : ℝ × ℝ × ℝ}
    (h : shiftBy c j w ≠ 0) : bary w j < 1 / 800 ∧ ∀ i ≠ j, 1 / 20 < bary w i := by
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
  refine ⟨not_le.1 fun hle => h₁ (scaledPush_eq_zero hc.1 ?_),
    fun i hi => not_le.1 fun hle => h₂ (window_eq_zero hi hle)⟩
  linarith [Real.sqrt_le_one.2 hc.2]

/-- Away from its face a shift is zero. -/
theorem shiftBy_eq_zero {c : ℝ} (hc : 0 < c) {j : Fin 4} {w : ℝ × ℝ × ℝ}
    (h : √c / 800 ≤ bary w j) : shiftBy c j w = 0 := by
  rw [shiftBy, scaledPush_eq_zero hc (by linarith), zero_mul]

variable {c : ℝ} {e : ℝ × ℝ}

theorem straighten_eq (hc : 0 < c ∧ c ≤ 1) {j : Fin 4} {w : ℝ × ℝ × ℝ}
    (h : ∀ i ≠ j, 1 / 800 ≤ bary w i) : straighten c e w = w + shiftBy c j w • slide e j := by
  rw [straighten, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)]
  rw [show shiftBy c i w = 0 from
    by_contra fun hne => (h i hi).not_gt (shiftBy_ne_zero hc hne).1, zero_smul]

theorem straighten_eq_self {w : ℝ × ℝ × ℝ} (h : ∀ j, shiftBy c j w = 0) :
    straighten c e w = w := by
  simp [straighten, h]

/-- The boundary of the tetrahedron is fixed. -/
theorem straighten_boundary {w : ℝ × ℝ × ℝ} {i : Fin 4} (h : bary w i = 0) :
    straighten c e w = w :=
  straighten_eq_self fun j => by
    rcases eq_or_ne i j with rfl | hij
    · simp [shiftBy, h, scaledPush, Real.smoothSaturation]
    · simp [shiftBy, window_eq_zero hij (w := w) (by rw [h]; norm_num)]

theorem contDiff_shiftBy (c : ℝ) (j : Fin 4) : ContDiff ℝ ∞ (shiftBy c j) := by
  have hb : ∀ i, ContDiff ℝ ∞ fun w => bary w i := fun i => by
    fin_cases i <;> simp [bary] <;> fun_prop
  have := hb j
  have := hb (j.succAbove 0)
  have := hb (j.succAbove 1)
  have := hb (j.succAbove 2)
  have := Real.smoothSaturation.contDiff (shiftBound / 2)
  unfold shiftBy scaledPush fade window
  fun_prop

theorem contDiff_straighten (c : ℝ) (e : ℝ × ℝ) : ContDiff ℝ ∞ (straighten c e) :=
  contDiff_id.add (ContDiff.sum fun j _ => (contDiff_shiftBy c j).smul contDiff_const)

theorem abs_baryRate_direction {m : ℝ} (h₁ : |e.1| ≤ 1 / 2 - m) (h₂ : |e.2| ≤ 1 / 2 - m)
    (j : Fin 4) : m / 2 ≤ |baryRate j (e.1, e.2, 1)| := by
  obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := And.intro (abs_le.1 h₁) (abs_le.1 h₂)
  rw [le_abs]
  fin_cases j
  · left; simp [baryRate, bary]; linarith
  · right; simp [baryRate, bary]; linarith
  · left; simp [baryRate, bary]; linarith
  · right; simp [baryRate, bary]; linarith

theorem abs_rise_le {m : ℝ} (hm : 0 < m) (h₁ : |e.1| ≤ 1 / 2 - m) (h₂ : |e.2| ≤ 1 / 2 - m)
    (j : Fin 4) : |rise e j| ≤ 1 / (2 * m) := by
  have h := abs_baryRate_direction h₁ h₂ j
  rw [rise, abs_div, abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

variable (he : IsScale c e)

include he in
theorem baryRate_slide (j : Fin 4) : baryRate j (slide e j) = 0 := by
  have h := abs_baryRate_direction he.abs_fst_le he.abs_snd_le j
  have hne : baryRate j (e.1, e.2, 1) ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at h
    linarith [he.pos]
  have hg : baryRate j (leg j 1) = -1 / 4 := by
    rw [baryRate, DualModel.leg_one]
    fin_cases j <;> simp [Fin.sum_univ_four, bary, vertex] <;> norm_num
  have hadd := bary_add_smul j (leg j 1) (e.1, e.2, 1) (rise e j)
  rw [slide, baryRate, hadd]
  rw [baryRate] at hg
  rw [rise]
  field_simp
  linarith

include he in
theorem abs_baryRate_slide (i j : Fin 4) : |baryRate i (slide e j)| ≤ 1 / c := by
  have hc := he.pos
  have hk := abs_rise_le (show 0 < c / 3 by linarith) he.abs_fst_le he.abs_snd_le j
  obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := And.intro (abs_le.1 he.abs_fst_le) (abs_le.1 he.abs_snd_le)
  have hv : |baryRate i (e.1, e.2, 1)| ≤ 1 / 2 := by
    rw [abs_le]
    fin_cases i <;> simp [baryRate, bary] <;> constructor <;> linarith
  have hg : |baryRate i (leg j 1)| ≤ 1 / 4 := by
    rw [abs_le, baryRate, DualModel.leg_one]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, bary, vertex] <;> norm_num
  have hadd := bary_add_smul i (leg j 1) (e.1, e.2, 1) (rise e j)
  have e₁ : baryRate i (slide e j) =
      baryRate i (leg j 1) + rise e j * baryRate i (e.1, e.2, 1) := by
    simp only [slide, baryRate] at hadd ⊢
    rw [hadd]
    ring
  rw [e₁]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h := mul_le_mul hk hv (abs_nonneg _) (by positivity)
  have h' : (1 : ℝ) / (2 * (c / 3)) * (1 / 2) = 3 / 4 * (1 / c) := by field_simp; ring
  have : (1 : ℝ) ≤ 1 / c := (one_le_div hc).2 he.le_one
  linarith

include he in
/-- The shift keeps the depth below its face. -/
theorem bary_add_slide (j : Fin 4) (w : ℝ × ℝ × ℝ) (s : ℝ) :
    bary (w + s • slide e j) j = bary w j := by
  rw [bary_add_smul, baryRate_slide he, mul_zero, add_zero]

include he in
theorem abs_bary_sub_le (i j : Fin 4) (w : ℝ × ℝ × ℝ) (s : ℝ) :
    |bary (w + s • slide e j) i - bary w i| ≤ |s| / c := by
  rw [bary_add_smul, add_sub_cancel_left, abs_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (abs_baryRate_slide he i j) (abs_nonneg _)

include he in
/-- Along the line of the shift its amount varies slowly. -/
theorem abs_shiftBy_sub_le {j : Fin 4} {w : ℝ × ℝ × ℝ} (hw : 0 ≤ bary w j) (s t : ℝ) :
    |shiftBy c j (w + s • slide e j) - shiftBy c j (w + t • slide e j)| ≤ 1 / 100 * |s - t| := by
  have hc := he.pos
  have hst : ∀ i, |bary (w + s • slide e j) i - bary (w + t • slide e j) i| ≤ |s - t| / c :=
    fun i => by
      rw [bary_add_smul, bary_add_smul, add_sub_add_left_eq_sub, ← sub_mul, abs_mul,
        div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (abs_baryRate_slide he i j) (abs_nonneg _)
  have hl : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ 22 * |a - b| :=
    fun a b => by
      have := Real.smoothTransition.lipschitzWith.dist_le_mul a b
      simpa [Real.dist_eq] using this
  set a := fun i => Real.smoothTransition (20 * bary (w + s • slide e j) (j.succAbove i) - 1)
  set b := fun i => Real.smoothTransition (20 * bary (w + t • slide e j) (j.succAbove i) - 1)
  have h : ∀ i, |a i - b i| ≤ 440 * (|s - t| / c) := fun i => by
    refine (hl _ _).trans ?_
    rw [show 20 * bary (w + s • slide e j) (j.succAbove i) - 1 -
      (20 * bary (w + t • slide e j) (j.succAbove i) - 1) =
      20 * (bary (w + s • slide e j) (j.succAbove i) -
        bary (w + t • slide e j) (j.succAbove i)) by ring, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 20)]
    linarith [hst (j.succAbove i)]
  have hm : ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hprod : |a 0 * a 1 * a 2 - b 0 * b 1 * b 2| ≤ 1320 * (|s - t| / c) := by
    rw [show a 0 * a 1 * a 2 - b 0 * b 1 * b 2 = (a 0 - b 0) * (a 1 * a 2) +
      b 0 * (a 1 - b 1) * a 2 + b 0 * b 1 * (a 2 - b 2) by ring]
    refine (abs_add_three _ _ _).trans ?_
    have n : ∀ i, |a i| ≤ 1 ∧ |b i| ≤ 1 := fun i =>
      ⟨abs_le.2 ⟨by linarith [(hm (20 * bary (w + s • slide e j) (j.succAbove i) - 1)).1],
        (hm _).2⟩, abs_le.2 ⟨by linarith [(hm (20 * bary (w + t • slide e j) (j.succAbove i) - 1)).1],
        (hm _).2⟩⟩
    simp only [abs_mul]
    have p₁ : |a 1| * |a 2| ≤ 1 := mul_le_one₀ (n 1).1 (abs_nonneg _) (n 2).1
    have p₃ : |b 0| * |b 1| ≤ 1 := mul_le_one₀ (n 0).2 (abs_nonneg _) (n 1).2
    have p₂ : |b 0| * |a 2| ≤ 1 := mul_le_one₀ (n 0).2 (abs_nonneg _) (n 2).1
    have := mul_le_mul_of_nonneg_left p₁ (abs_nonneg (a 0 - b 0))
    have := mul_le_mul_of_nonneg_left p₂ (abs_nonneg (a 1 - b 1))
    have := mul_le_mul_of_nonneg_left p₃ (abs_nonneg (a 2 - b 2))
    linarith [h 0, h 1, h 2]
  rw [shiftBy, shiftBy, bary_add_slide he, bary_add_slide he, ← mul_sub, abs_mul]
  obtain ⟨p₀, p₁⟩ := scaledPush_mem (d := 4 * bary w j) hc (by linarith)
  rw [abs_of_nonneg p₀]
  refine (mul_le_mul p₁ hprod (abs_nonneg _) (p₀.trans p₁)).trans ?_
  rw [show c * shiftBound * (1320 * (|s - t| / c)) = shiftBound * (1320 * |s - t|) by field_simp]
  simp only [shiftBound]
  linarith [abs_nonneg (s - t)]

include he in
/-- The map at the points of a line of the shift. -/
theorem straighten_line {j : Fin 4} {w : ℝ × ℝ × ℝ} (h : ∀ i ≠ j, 1 / 40 ≤ bary w i) {s : ℝ}
    (hs : |s| ≤ c / 100) : straighten c e (w + s • slide e j) =
      w + (s + shiftBy c j (w + s • slide e j)) • slide e j := by
  rw [straighten_eq ⟨he.pos, he.le_one⟩ (j := j) fun i hi => ?_, add_assoc, ← add_smul]
  have := abs_le.1 ((abs_bary_sub_le he i j w s).trans ((div_le_iff₀ he.pos).2
    (show |s| ≤ 1 / 100 * c by linarith)))
  linarith [h i hi]

theorem shiftBy_mem (hc : 0 < c) {j : Fin 4} {w : ℝ × ℝ × ℝ} (h : 0 ≤ bary w j) :
    shiftBy c j w ∈ Icc 0 (c * shiftBound) := by
  obtain ⟨p₀, p₁⟩ := scaledPush_mem (d := 4 * bary w j) hc (by linarith)
  exact ⟨mul_nonneg p₀ (window_mem j w).1,
    (mul_le_of_le_one_right p₀ (window_mem j w).2).trans p₁⟩

include he in
/-- A shift moves each barycentric coordinate by `shiftBound` at most. -/
theorem abs_bary_shift_le (i j : Fin 4) {w : ℝ × ℝ × ℝ} (hw : 0 ≤ bary w j) :
    |bary (w + shiftBy c j w • slide e j) i - bary w i| ≤ shiftBound := by
  obtain ⟨p₀, p₁⟩ := shiftBy_mem he.pos hw
  refine (abs_bary_sub_le he i j w _).trans ((div_le_iff₀ he.pos).2 ?_)
  rwa [abs_of_nonneg p₀, mul_comm shiftBound]

include he in
theorem straighten_mem {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) : straighten c e w ∈ solid := by
  have hc : 0 < c ∧ c ≤ 1 := ⟨he.pos, he.le_one⟩
  by_cases h : ∀ j, shiftBy c j w = 0
  · rwa [straighten_eq_self h]
  · simp only [not_forall] at h
    obtain ⟨j, hj⟩ := h
    obtain ⟨-, hi⟩ := shiftBy_ne_zero hc hj
    rw [straighten_eq hc (j := j) fun i hne => by linarith [hi i hne]]
    intro i
    rcases eq_or_ne i j with rfl | hne
    · rw [bary_add_slide he]
      exact hw i
    · have := abs_le.1 (abs_bary_shift_le he i j (hw j))
      simp only [shiftBound] at this
      linarith [hi i hne]

include he in
theorem straighten_surjOn : SurjOn (straighten c e) solid solid := by
  have hc : 0 < c ∧ c ≤ 1 := ⟨he.pos, he.le_one⟩
  intro v hv
  by_cases h : ∀ j, shiftBy c j v = 0
  · exact ⟨v, hv, straighten_eq_self h⟩
  simp only [not_forall] at h
  obtain ⟨j, hj⟩ := h
  obtain ⟨-, hi⟩ := shiftBy_ne_zero hc hj
  set f := fun s => s + shiftBy c j (v + s • slide e j) with hf
  have hfc : Continuous f :=
    continuous_id.add ((contDiff_shiftBy c j).continuous.comp (by fun_prop))
  have hmem : ∀ s, shiftBy c j (v + s • slide e j) ∈ Icc 0 (c * shiftBound) := fun s =>
    shiftBy_mem hc.1 (by rw [bary_add_slide he]; exact hv j)
  have hb : 0 ≤ c * shiftBound := mul_nonneg hc.1.le (by norm_num [shiftBound])
  obtain ⟨s, hs, h0⟩ := intermediate_value_Icc
    (show -(c * shiftBound) ≤ c * shiftBound by linarith) hfc.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from
      ⟨by simp only [hf]; linarith [(hmem (-(c * shiftBound))).2],
        by simp only [hf]; linarith [(hmem (c * shiftBound)).1]⟩)
  have hs' : |s| ≤ c / 100 := by
    have : |s| ≤ c * shiftBound := abs_le.2 ⟨by linarith [hs.1], hs.2⟩
    simp only [shiftBound] at this
    linarith [hc.1]
  have hd : |s| / c ≤ 1 / 100 := (div_le_iff₀ hc.1).2 (by linarith)
  refine ⟨v + s • slide e j, fun i => ?_, ?_⟩
  · rcases eq_or_ne i j with rfl | hne
    · rw [bary_add_slide he]
      exact hv i
    · linarith [abs_le.1 (abs_bary_sub_le he i j v s), hi i hne]
  · rw [straighten_line he (fun i hne => by linarith [hi i hne]) hs']
    rw [show s + shiftBy c j (v + s • slide e j) = 0 from h0, zero_smul, add_zero]

include he in
theorem straighten_injOn : InjOn (straighten c e) solid := by
  have hc : 0 < c ∧ c ≤ 1 := ⟨he.pos, he.le_one⟩
  have main : ∀ w ∈ solid, ∀ w' ∈ solid, straighten c e w = straighten c e w' →
      (∃ j, shiftBy c j w ≠ 0) → w = w' := by
    intro w hw w' hw' heq ⟨j, hj⟩
    obtain ⟨hlt, hi⟩ := shiftBy_ne_zero hc hj
    rw [straighten_eq hc (w := w) (j := j) fun i hne => by linarith [hi i hne]] at heq
    -- no other face can shift the second point
    have hz : ∀ i ≠ j, shiftBy c i w' = 0 := by
      intro i hne
      by_contra h
      obtain ⟨hlt', hi'⟩ := shiftBy_ne_zero hc h
      rw [straighten_eq hc (w := w') (j := i) fun k hk => by linarith [hi' k hk]] at heq
      have e₁ := congrArg (fun v => bary v i) heq
      simp only [bary_add_slide he] at e₁
      have := abs_le.1 (abs_bary_shift_le he i j (hw j))
      simp only [shiftBound] at this
      linarith [hi i hne]
    have e' : straighten c e w' = w' + shiftBy c j w' • slide e j := by
      rw [straighten, Finset.sum_eq_single j (fun i _ hne => by rw [hz i hne, zero_smul]) (by simp)]
    rw [e'] at heq
    set s := shiftBy c j w - shiftBy c j w' with hs
    have hw's : w' = w + s • slide e j := by
      rw [hs, sub_smul, ← add_sub_assoc, heq]
      abel
    have := abs_shiftBy_sub_le he (hw j) 0 s
    rw [zero_smul, add_zero, ← hw's, ← hs, zero_sub, abs_neg] at this
    have hs0 : s = 0 := abs_eq_zero.1 (by linarith [abs_nonneg s])
    rw [hw's, hs0, zero_smul, add_zero]
  intro w hw w' hw' heq
  by_cases h : ∃ j, shiftBy c j w ≠ 0
  · exact main w hw w' hw' heq h
  · by_cases h' : ∃ j, shiftBy c j w' ≠ 0
    · exact (main w' hw' w hw heq.symm h').symm
    · simp only [not_exists, not_not] at h h'
      rwa [straighten_eq_self h, straighten_eq_self h'] at heq

include he in
/-- The map keeps the orientation. -/
theorem det3_straighten_pos {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) :
    0 < det3 (fderiv ℝ (straighten c e) w (1, 0, 0)) (fderiv ℝ (straighten c e) w (0, 1, 0))
      (fderiv ℝ (straighten c e) w (0, 0, 1)) := by
  obtain ⟨j, hj⟩ : ∃ j, straighten c e =ᶠ[𝓝 w] fun v => v + shiftBy c j v • slide e j := by
    have hb : ∀ i, Continuous fun v => bary v i := fun i => by
      fin_cases i <;> simp [bary] <;> fun_prop
    by_cases h : ∃ j, bary w j < 1 / 20
    · obtain ⟨j, hj⟩ := h
      refine ⟨j, ((hb j).continuousAt.eventually (gt_mem_nhds hj)).mono fun v hv => ?_⟩
      rw [straighten, Finset.sum_eq_single j (fun i _ hne => ?_) (by simp)]
      rw [shiftBy, window_eq_zero hne.symm hv.le, mul_zero, zero_smul]
    · simp only [not_exists, not_lt] at h
      refine ⟨0, (Filter.eventually_all.2 fun i => (hb i).continuousAt.eventually
        (lt_mem_nhds (show 1 / 800 < bary w i by linarith [h i]))).mono fun v hv => ?_⟩
      exact straighten_eq ⟨he.pos, he.le_one⟩ fun i _ => (hv i).le
  have hd := ((contDiff_shiftBy c j).differentiable (by simp) w).hasFDerivAt
  set L := fderiv ℝ (shiftBy c j) w
  have hD : HasFDerivAt (straighten c e)
      (ContinuousLinearMap.id ℝ _ + L.smulRight (slide e j)) w :=
    ((hasFDerivAt_id w).add (hd.smul_const (slide e j))).congr_of_eventuallyEq hj
  have hL : |L (slide e j)| ≤ 1 / 100 := by
    have h1 : HasDerivAt (fun s : ℝ => shiftBy c j (w + s • slide e j)) (L (slide e j)) 0 := by
      have hl : HasDerivAt (fun s : ℝ => w + s • slide e j) (slide e j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (slide e j)).const_add w
      exact hd.comp_hasDerivAt_of_eq 0 hl (by simp)
    refine h1.le_of_lip' (by norm_num) (Filter.Eventually.of_forall fun s => ?_)
    simpa [Real.norm_eq_abs] using abs_shiftBy_sub_le he (hw j) s 0
  rw [hD.fderiv]
  simp only [add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply]
  set δ := slide e j
  have hsum : L δ = δ.1 * L (1, 0, 0) + δ.2.1 * L (0, 1, 0) + δ.2.2 * L (0, 0, 1) := by
    have hδ : δ = δ.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + δ.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        δ.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
    conv_lhs => rw [hδ]
    simp only [map_add, map_smul, smul_eq_mul]
  have key : 0 < 1 + L δ := by linarith [(abs_le.1 hL).1]
  rw [hsum] at key
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linarith

/-- **The rays after the shift have the direction `(a, b, 1)`.** -/
theorem straighten_inward (hc : 0 < c ∧ c ≤ 1) (j : Fin 4) {u v s : ℝ}
    (hs' : |s| ≤ c * (shiftBound / 2)) (hu : |u| ≤ 1 / 16) (hv : |v| ≤ 1 / 16) :
    straighten c e (TetraSystem.inward j u v s) =
      TetraSystem.inward j u v 0 + (s * rise e j) • (e.1, e.2, 1) := by
  set w := TetraSystem.inward j u v s with hw
  have hsb : s ≤ 1 / 1000 := (le_abs_self s).trans (hs'.trans
    ((mul_le_of_le_one_left (by norm_num [shiftBound]) hc.2).trans (by norm_num [shiftBound])))
  obtain ⟨u₀, u₁⟩ := abs_le.1 hu
  obtain ⟨v₀, v₁⟩ := abs_le.1 hv
  have hj : 4 * bary w j = s := by
    rw [hw, TetraSystem.inward, DualModel.leg_one]
    fin_cases j <;> simp [Fin.sum_univ_four, bary, vertex, Fin.succAbove, Fin.lt_def] <;> ring
  have hi : ∀ i ≠ j, 1 / 10 ≤ bary w i := fun i hne => by
    rw [hw, TetraSystem.inward, DualModel.leg_one]
    fin_cases j <;> fin_cases i <;>
      first
        | exact absurd rfl hne
        | (simp [Fin.sum_univ_four, bary, vertex, Fin.succAbove, Fin.lt_def]; linarith)
  rw [straighten_eq hc (j := j) fun i hne => by linarith [hi i hne], shiftBy, window_eq_one hi,
    hj, mul_one, scaledPush_eq hc hs', slide, hw, TetraSystem.inward,
    TetraSystem.inward, zero_smul, sub_zero, mul_smul, smul_add]
  abel

end DefectTQFT.MoveBall

end
