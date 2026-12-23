/-
Twists of the plane along the confocal ellipses with foci ±2.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Standard
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Twists along confocal ellipses

In the variable `σ` with `w = 2 cos σ` the ellipses with foci `± 2` are the lines `Im σ = ± y`.  A
twist turns each of them by an angle that depends on the ellipse.  If the angle is `k π` on the
segment between the foci the twist is a homeomorphism of the plane, and with a third of the angle
it lifts through the cubic.  A twist by three half turns near the segment and by none outside a
small ellipse is the twist of Montesinos' move; its lift turns by one half turn.

## Main definitions

* `BranchedCover.focalSum`, `BranchedCover.focalDisc η`: the ellipses.
* `BranchedCover.cosTwist a`: the twist by the angle `a y` on the ellipse of `y`.
* `BranchedCover.halfTurns η k`: the angle that is `k π` near the segment and `0` from `η` on.

## Main results

* `BranchedCover.cosTwist_two_mul_cos`, `BranchedCover.cosTwist_cosTwist`,
  `BranchedCover.continuous_cosTwist`, `BranchedCover.cubic_cosTwist`.
-/

open Set Function
open scoped ContDiff Topology

noncomputable section

namespace BranchedCover

/-! ### Confocal ellipses -/

/-- The sum of the distances from `2` and `-2`. -/
def focalSum (w : ℂ) : ℝ := ‖w - 2‖ + ‖w + 2‖

/-- The closed region in the ellipse with the foci `± 2` that is `2 cos` of `|Im σ| ≤ η`. -/
def focalDisc (η : ℝ) : Set ℂ := {w | focalSum w ≤ 4 * Real.cosh η}

/-- The distance of `2 cos σ` from `2`. -/
theorem norm_two_mul_cos_sub_two (σ : ℂ) :
    ‖2 * Complex.cos σ - 2‖ = 2 * (Real.cosh σ.im - Real.cos σ.re) := by
  have hc := Real.one_le_cosh σ.im
  have hc' := Real.cos_le_one σ.re
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_iff_eq_sq (by positivity) (by linarith)]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, add_zero]
  rw [Complex.cos_eq σ]
  simp [Complex.cos_ofReal_re, Complex.cosh_ofReal_re, Complex.sin_ofReal_re,
    Complex.sinh_ofReal_re]
  have h1 := Real.sin_sq_add_cos_sq σ.re
  have h2 := Real.cosh_sq σ.im
  linear_combination 4 * Real.sinh σ.im ^ 2 * h1 - 4 * (1 - Real.cos σ.re ^ 2) * h2

/-- The ellipses are the lines of constant `|Im σ|`. -/
theorem focalSum_two_mul_cos (σ : ℂ) : focalSum (2 * Complex.cos σ) = 4 * Real.cosh σ.im := by
  have h := norm_two_mul_cos_sub_two (σ + Real.pi)
  rw [Complex.cos_add_pi, show 2 * -Complex.cos σ - 2 = -(2 * Complex.cos σ + 2) by ring,
    norm_neg] at h
  rw [focalSum, norm_two_mul_cos_sub_two, h]
  simp [Real.cos_add_pi]
  ring

/-- Every point is `2 cos σ`. -/
theorem exists_two_mul_cos_eq (w : ℂ) : ∃ σ, 2 * Complex.cos σ = w := by
  obtain ⟨σ, hσ⟩ := Complex.cos_surjective (w / 2)
  exact ⟨σ, by rw [hσ]; ring⟩

/-- Membership in an elliptical region in the variable `σ`. -/
theorem two_mul_cos_mem_focalDisc_iff {σ : ℂ} {η : ℝ} (hη : 0 ≤ η) :
    2 * Complex.cos σ ∈ focalDisc η ↔ |σ.im| ≤ η := by
  show focalSum _ ≤ _ ↔ _
  rw [focalSum_two_mul_cos, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4),
    Real.cosh_le_cosh, abs_of_nonneg hη]

/-- The elliptical regions are convex. -/
theorem convex_focalDisc (η : ℝ) : Convex ℝ (focalDisc η) := by
  have h1 : ConvexOn ℝ univ fun w : ℂ => ‖w - 2‖ := by
    simpa [sub_eq_add_neg, add_comm, dist_eq_norm] using convexOn_dist (2 : ℂ) convex_univ
  have h2 : ConvexOn ℝ univ fun w : ℂ => ‖w + 2‖ := by
    simpa [sub_eq_add_neg, add_comm, dist_eq_norm] using convexOn_dist (-2 : ℂ) convex_univ
  simpa [focalDisc, focalSum] using (h1.add h2).convex_le (4 * Real.cosh η)

/-- The focal sum is continuous. -/
theorem continuous_focalSum : Continuous focalSum := by
  unfold focalSum
  fun_prop

/-- The elliptical regions are compact. -/
theorem isCompact_focalDisc (η : ℝ) : IsCompact (focalDisc η) := by
  refine (isCompact_closedBall (0 : ℂ) (2 * Real.cosh η)).of_isClosed_subset
    (isClosed_le continuous_focalSum continuous_const) fun w hw => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h : ‖(w - 2) + (w + 2)‖ ≤ ‖w - 2‖ + ‖w + 2‖ := norm_add_le _ _
  rw [show (w - 2) + (w + 2) = 2 * w by ring, norm_mul, RCLike.norm_ofNat] at h
  have hw' : ‖w - 2‖ + ‖w + 2‖ ≤ 4 * Real.cosh η := hw
  linarith

/-- The centre is in every region. -/
theorem zero_mem_focalDisc (η : ℝ) : (0 : ℂ) ∈ focalDisc η := by
  show focalSum 0 ≤ _
  have := Real.one_le_cosh η
  simp [focalSum]
  linarith

/-- Both foci are in every region. -/
theorem two_mem_focalDisc (η : ℝ) : (2 : ℂ) ∈ focalDisc η ∧ (-2 : ℂ) ∈ focalDisc η := by
  have h := Real.one_le_cosh η
  refine ⟨?_, ?_⟩ <;> show focalSum _ ≤ _ <;> norm_num [focalSum]

/-- Small regions are near the segment. -/
theorem focalDisc_subset_thickening {η δ : ℝ} (hη : 0 ≤ η) (h : 2 * (Real.exp η - 1) < δ) :
    focalDisc η ⊆ Metric.thickening δ (Complex.ofReal '' Icc (-2) 2) := by
  intro w hw
  obtain ⟨σ, rfl⟩ := exists_two_mul_cos_eq w
  have hy := (two_mul_cos_mem_focalDisc_iff hη).1 hw
  refine Metric.mem_thickening_iff.2 ⟨((2 * Real.cos σ.re : ℝ) : ℂ), mem_image_of_mem _
    ⟨by linarith [Real.neg_one_le_cos σ.re], by linarith [Real.cos_le_one σ.re]⟩, ?_⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt (lt_of_le_of_lt ?_ h)
  rw [Complex.cos_eq σ]
  simp [Complex.cos_ofReal_re, Complex.cosh_ofReal_re, Complex.sin_ofReal_re,
    Complex.sinh_ofReal_re]
  have h1 : Real.cosh σ.im ≤ Real.cosh η := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hη]
    exact hy
  have h2 : |Real.sinh σ.im| ≤ Real.sinh η := by
    rw [Real.abs_sinh]
    exact Real.sinh_le_sinh.2 hy
  have h3 := Real.one_le_cosh σ.im
  have h4 : |2 * (Real.cos σ.re * Real.cosh σ.im) - 2 * Real.cos σ.re| ≤
      2 * (Real.cosh η - 1) := by
    rw [show 2 * (Real.cos σ.re * Real.cosh σ.im) - 2 * Real.cos σ.re =
      2 * (Real.cos σ.re * (Real.cosh σ.im - 1)) by ring, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (by linarith : (0 : ℝ) ≤
      Real.cosh σ.im - 1)]
    have := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one σ.re)
      (by linarith : (0 : ℝ) ≤ Real.cosh σ.im - 1)
    linarith
  have h5 : |Real.sin σ.re| * |Real.sinh σ.im| ≤ Real.sinh η :=
    (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one σ.re)).trans h2
  rw [← Real.cosh_add_sinh η]
  linarith

/-- A segment from the centre to a point outside a region leaves it. -/
theorem notMem_focalDisc_div {η t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {w : ℂ}
    (hw : w ∉ focalDisc η) : w / t ∉ focalDisc η := fun h => hw (by
  have := (convex_focalDisc η).smul_mem_of_zero_mem (zero_mem_focalDisc η) h ⟨ht.le, ht1⟩
  rwa [Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ht.ne')] at this)

/-! ### Twists -/

/-- The angle of the twist at `Im σ = y`: odd in `y`. -/
def twistAngle (a : ℝ → ℝ) (y : ℝ) : ℝ := if 0 ≤ y then a y else -a (-y)

/-- The twist by the angle `a y` on the ellipse of `y`. -/
def cosTwist (a : ℝ → ℝ) (w : ℂ) : ℂ :=
  2 * Complex.cos (surjInv exists_two_mul_cos_eq w +
    twistAngle a (surjInv exists_two_mul_cos_eq w).im)

variable {a b : ℝ → ℝ} {k l : ℤ}

/-- The twist in the variable `σ`. -/
theorem cosTwist_two_mul_cos (ha : a 0 = k * Real.pi) (s : ℂ) :
    cosTwist a (2 * Complex.cos s) = 2 * Complex.cos (s + twistAngle a s.im) := by
  unfold cosTwist
  set σ := surjInv exists_two_mul_cos_eq (2 * Complex.cos s)
  have hcos : Complex.cos σ = Complex.cos s :=
    mul_left_cancel₀ two_ne_zero (surjInv_eq exists_two_mul_cos_eq _)
  obtain ⟨m, hm⟩ := Complex.cos_eq_cos_iff.1 hcos
  congr 1
  rcases hm with hm | hm
  · rw [hm]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.intCast_im,
      zero_mul, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, add_zero, zero_add]
    exact Complex.cos_eq_cos_iff.2 ⟨m, Or.inl (by ring)⟩
  · rw [hm]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.intCast_im,
      zero_mul, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, add_zero, zero_sub]
    rcases lt_trichotomy σ.im 0 with hy | hy | hy
    · refine Complex.cos_eq_cos_iff.2 ⟨m, Or.inr ?_⟩
      rw [twistAngle, twistAngle, if_neg (not_le.2 hy), if_pos (neg_nonneg.2 hy.le)]
      push_cast
      ring
    · refine Complex.cos_eq_cos_iff.2 ⟨m + k, Or.inr ?_⟩
      rw [hy, neg_zero, twistAngle, if_pos le_rfl, ha]
      push_cast
      ring
    · refine Complex.cos_eq_cos_iff.2 ⟨m, Or.inr ?_⟩
      rw [twistAngle, twistAngle, if_pos hy.le, if_neg (not_le.2 (neg_lt_zero.2 hy)), neg_neg]
      push_cast
      ring

/-- Twists add. -/
theorem cosTwist_cosTwist (ha : a 0 = k * Real.pi) (hb : b 0 = l * Real.pi) (w : ℂ) :
    cosTwist a (cosTwist b w) = cosTwist (fun y => a y + b y) w := by
  obtain ⟨σ, rfl⟩ := exists_two_mul_cos_eq w
  rw [cosTwist_two_mul_cos hb, cosTwist_two_mul_cos ha,
    cosTwist_two_mul_cos (a := fun y => a y + b y) (k := k + l) (by push_cast; rw [ha, hb]; ring)]
  simp only [Complex.add_im, Complex.ofReal_im, add_zero, twistAngle]
  split_ifs <;> push_cast <;> ring_nf

/-- The twist by no angle. -/
theorem cosTwist_zero (w : ℂ) : cosTwist (fun _ => 0) w = w := by
  simp [cosTwist, twistAngle, surjInv_eq exists_two_mul_cos_eq w]

/-- A twist commutes with `w ↦ -w`. -/
theorem cosTwist_neg (ha : a 0 = k * Real.pi) (w : ℂ) : cosTwist a (-w) = -cosTwist a w := by
  obtain ⟨σ, rfl⟩ := exists_two_mul_cos_eq w
  rw [show -(2 * Complex.cos σ) = 2 * Complex.cos (σ + Real.pi) by rw [Complex.cos_add_pi]; ring,
    cosTwist_two_mul_cos ha, cosTwist_two_mul_cos ha, Complex.add_im, Complex.ofReal_im, add_zero,
    add_right_comm, Complex.cos_add_pi]
  ring

/-- A twist is continuous. -/
theorem continuous_cosTwist (hac : Continuous a) (ha : a 0 = k * Real.pi) :
    Continuous (cosTwist a) := by
  have hq : Continuous fun s : ℂ => 2 * Complex.cos s := by fun_prop
  have hopen : IsOpenMap fun s : ℂ => 2 * Complex.cos s := by
    rcases (AnalyticOnNhd.is_constant_or_isOpen (U := univ) (g := fun s : ℂ => 2 * Complex.cos s)
      (fun z _ => analyticAt_const.mul Complex.analyticAt_cos) isPreconnected_univ) with ⟨w, hw⟩ | h
    · exfalso
      have h0 := hw 0 (mem_univ _)
      have h1 := hw Real.pi (mem_univ _)
      simp at h0 h1
      rw [← h0] at h1
      norm_num at h1
    · exact fun U hU => h U (subset_univ _) hU
  refine (hopen.isQuotientMap hq exists_two_mul_cos_eq).continuous_iff.2 ?_
  show Continuous fun s => cosTwist a (2 * Complex.cos s)
  simp only [cosTwist_two_mul_cos ha, twistAngle]
  have h : (fun s : ℂ => 2 * Complex.cos (s + ((if 0 ≤ s.im then a s.im else -a (-s.im)) : ℝ))) =
      fun s => if 0 ≤ s.im then 2 * Complex.cos (s + (a s.im : ℝ))
        else 2 * Complex.cos (s + (-a (-s.im) : ℝ)) := by
    funext s
    split_ifs <;> rfl
  rw [h]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const Complex.continuous_im
    fun s hs => ?_
  rw [← hs, neg_zero, ha]
  congr 1
  exact Complex.cos_eq_cos_iff.2 ⟨-k, Or.inl (by push_cast; ring)⟩

/-- The cubic carries the twist by a third of the angle to the twist. -/
theorem cubic_cosTwist (ha : a 0 = k * Real.pi) (hb : b 0 = l * Real.pi)
    (hab : ∀ y, a (3 * y) = 3 * b y) (w : ℂ) :
    cubic (cosTwist b w) = cosTwist a (cubic w) := by
  obtain ⟨σ, rfl⟩ := exists_two_mul_cos_eq w
  rw [cosTwist_two_mul_cos hb, cubic_two_mul_cos, cubic_two_mul_cos, cosTwist_two_mul_cos ha]
  have him : (3 * σ).im = 3 * σ.im := by simp
  rw [him, twistAngle, twistAngle]
  congr 2
  by_cases h : 0 ≤ σ.im
  · rw [if_pos h, if_pos (by linarith : (0 : ℝ) ≤ 3 * σ.im), hab]
    push_cast
    ring
  · rw [if_neg h, if_neg (by intro h'; exact h (by linarith)), ← mul_neg, hab]
    push_cast
    ring

/-- The cubic takes a region onto the region of three times the width. -/
theorem cubic_mem_focalDisc_iff {η : ℝ} (hη : 0 ≤ η) (w : ℂ) :
    cubic w ∈ focalDisc η ↔ w ∈ focalDisc (η / 3) := by
  obtain ⟨σ, rfl⟩ := exists_two_mul_cos_eq w
  rw [cubic_two_mul_cos, two_mul_cos_mem_focalDisc_iff hη,
    two_mul_cos_mem_focalDisc_iff (by linarith), le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  simp [abs_mul, mul_comm]

/-- The angle that is `k π` near the segment and `0` from `η` on. -/
def halfTurns (η : ℝ) (k : ℤ) (y : ℝ) : ℝ :=
  k * Real.pi * Real.smoothTransition ((η - y) / (η / 2))

/-- The angle is smooth. -/
theorem contDiff_halfTurns (η : ℝ) (k : ℤ) : ContDiff ℝ ∞ (halfTurns η k) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _))

/-- Near the segment the angle is `k π`. -/
theorem halfTurns_of_le {η y : ℝ} (hη : 0 < η) (hy : y ≤ η / 2) (k : ℤ) :
    halfTurns η k y = k * Real.pi := by
  rw [halfTurns, Real.smoothTransition.one_of_one_le, mul_one]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- From `η` on the angle vanishes. -/
theorem halfTurns_of_ge {η y : ℝ} (hη : 0 < η) (hy : η ≤ y) (k : ℤ) : halfTurns η k y = 0 := by
  rw [halfTurns, Real.smoothTransition.zero_of_nonpos, mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- Outside the region of `η` the twist by `halfTurns η k` is the identity. -/
theorem cosTwist_halfTurns_of_notMem {η : ℝ} (hη : 0 < η) (k : ℤ) {w : ℂ}
    (hw : w ∉ focalDisc η) : cosTwist (halfTurns η k) w = w := by
  obtain ⟨σ, rfl⟩ := exists_two_mul_cos_eq w
  rw [two_mul_cos_mem_focalDisc_iff hη.le, not_le] at hw
  rw [cosTwist_two_mul_cos (halfTurns_of_le hη (by linarith) k), twistAngle]
  rcases lt_abs.1 hw with h | h
  · rw [if_pos (by linarith), halfTurns_of_ge hη h.le]
    simp
  · rw [if_neg (by linarith), halfTurns_of_ge hη h.le]
    simp

/-- On the inner region an odd number of half turns is `w ↦ -w`. -/
theorem cosTwist_halfTurns_of_mem {η : ℝ} (hη : 0 < η) {k : ℤ} (hk : Odd k) {w : ℂ}
    (hw : w ∈ focalDisc (η / 2)) : cosTwist (halfTurns η k) w = -w := by
  obtain ⟨σ, rfl⟩ := exists_two_mul_cos_eq w
  rw [two_mul_cos_mem_focalDisc_iff (by linarith)] at hw
  obtain ⟨h1, h2⟩ := abs_le.1 hw
  obtain ⟨m, rfl⟩ := hk
  rw [cosTwist_two_mul_cos (halfTurns_of_le hη (by linarith) _), twistAngle,
    show -(2 * Complex.cos σ) = 2 * Complex.cos (σ + Real.pi) by rw [Complex.cos_add_pi]; ring]
  congr 1
  split_ifs
  · rw [halfTurns_of_le hη (by linarith)]
    exact Complex.cos_eq_cos_iff.2 ⟨-m, Or.inl (by push_cast; ring)⟩
  · rw [halfTurns_of_le hη (by linarith)]
    exact Complex.cos_eq_cos_iff.2 ⟨m + 1, Or.inl (by push_cast; ring)⟩

end BranchedCover
