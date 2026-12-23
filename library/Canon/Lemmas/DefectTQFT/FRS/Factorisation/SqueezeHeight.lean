/-
Heights which squeeze a band beside a circle onto the outside of small discs at the poles.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Squeezing heights

The height `a` in units of half the width `r` of a band is moved to a height on a cap so that
`|a| = 1` goes to the circle of radius `ρ` around the pole, nothing changes for `|a| ≥ 2`, and
the height increases.

## Main definitions

* `DefectTQFT.FRS.squeezeHalf r ρ`: the height for `a > 0`.
* `DefectTQFT.FRS.squeezeHeight r ρ`: the heights on both sides, `ρ false` for `a > 0`.
-/

open Set Real Filter
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS

/-- For `a > 0`: a line through the height of the circle of radius `ρ` of the lower cap at
`a = 1`, moved to `r / 2 * a` between `1` and `2`. -/
def squeezeHalf (r ρ a : ℝ) : ℝ :=
  (1 - smoothTransition (a - 1)) * ((1 - √(1 - ρ ^ 2)) * (a - 1) - √(1 - ρ ^ 2)) +
    smoothTransition (a - 1) * (r / 2 * a)

/-- The height on either side, with a radius for each. -/
def squeezeHeight (r : ℝ) (ρ : Bool → ℝ) (a : ℝ) : ℝ :=
  if 0 < a then squeezeHalf r (ρ false) a else -squeezeHalf r (ρ true) (-a)

variable {r ρ a : ℝ}

theorem squeezeHalf_one : squeezeHalf r ρ 1 = -√(1 - ρ ^ 2) := by
  simp [squeezeHalf]

theorem squeezeHalf_of_two_le (ha : 2 ≤ a) : squeezeHalf r ρ a = r / 2 * a := by
  simp [squeezeHalf, smoothTransition.one_of_one_le (show 1 ≤ a - 1 by linarith)]

theorem sqrt_one_sub_sq_bounds (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) :
    1 / 2 ≤ √(1 - ρ ^ 2) ∧ √(1 - ρ ^ 2) < 1 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by nlinarith)]
    nlinarith
  · rw [Real.sqrt_lt' one_pos]
    nlinarith

theorem contDiff_squeezeHalf : ContDiff ℝ ∞ (squeezeHalf r ρ) := by
  have hs : ContDiff ℝ ∞ fun a : ℝ => smoothTransition (a - 1) :=
    smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  unfold squeezeHalf
  fun_prop

/-- The line stays at most zero where the height is moved. -/
theorem squeezeHalf_le_max (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) :
    squeezeHalf r ρ a ≤ max 0 (r / 2 * a) := by
  obtain ⟨h1, h2⟩ := sqrt_one_sub_sq_bounds hρ hρ'
  have hn := smoothTransition.nonneg (a - 1)
  have hl := smoothTransition.le_one (a - 1)
  rcases le_or_gt 2 a with ha | ha
  · rw [squeezeHalf_of_two_le ha]
    exact le_max_right _ _
  have hL : (1 - √(1 - ρ ^ 2)) * (a - 1) - √(1 - ρ ^ 2) ≤ 0 := by nlinarith
  unfold squeezeHalf
  nlinarith [le_max_left 0 (r / 2 * a), le_max_right 0 (r / 2 * a)]

theorem neg_one_lt_squeezeHalf (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) (ha : 1 / 2 < a) :
    -1 < squeezeHalf r ρ a := by
  obtain ⟨h1, h2⟩ := sqrt_one_sub_sq_bounds hρ hρ'
  have hn := smoothTransition.nonneg (a - 1)
  have hl := smoothTransition.le_one (a - 1)
  have hra : 0 < r / 2 * a := by positivity
  have hL : -1 < (1 - √(1 - ρ ^ 2)) * (a - 1) - √(1 - ρ ^ 2) := by nlinarith
  unfold squeezeHalf
  rcases hn.eq_or_lt with h | h
  · rw [← h]
    linarith
  · nlinarith [mul_pos h hra]

/-- The height increases. -/
theorem deriv_squeezeHalf_pos (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) (ha : 1 / 2 < a) :
    0 < deriv (squeezeHalf r ρ) a := by
  obtain ⟨h1, h2⟩ := sqrt_one_sub_sq_bounds hρ hρ'
  set c := √(1 - ρ ^ 2) with hc
  have hs : HasDerivAt (fun x => smoothTransition (x - 1))
      (deriv (fun x => smoothTransition (x - 1)) a) a :=
    ((smoothTransition.contDiff (n := 1)).comp (contDiff_id.sub contDiff_const)
      |>.differentiable (by simp) a).hasDerivAt
  have hd0 : 0 ≤ deriv (fun x => smoothTransition (x - 1)) a :=
    Monotone.deriv_nonneg fun x y hxy => smoothTransition.monotone (by linarith)
  set d := deriv (fun x => smoothTransition (x - 1)) a
  have hL : HasDerivAt (fun x => (1 - c) * (x - 1) - c) (1 - c) a := by
    simpa using (((hasDerivAt_id a).sub_const 1).const_mul (1 - c)).sub_const c
  have hR : HasDerivAt (fun x => r / 2 * x) (r / 2) a := by
    simpa using (hasDerivAt_id a).const_mul (r / 2)
  have hd : HasDerivAt (squeezeHalf r ρ) _ a := ((hs.const_sub 1).mul hL).add (hs.mul hR)
  rw [hd.deriv]
  have hn := smoothTransition.nonneg (a - 1)
  have hl := smoothTransition.le_one (a - 1)
  have hkey : 0 < (1 - smoothTransition (a - 1)) * (1 - c) +
      smoothTransition (a - 1) * (r / 2) := by
    rcases hn.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_pos h (half_pos hr)]
  rcases le_or_gt 2 a with h2a | h2a
  · have hd2 : d = 0 := by
      refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => ?_)
      simp only [smoothTransition.one_of_one_le (show 1 ≤ a - 1 by linarith)]
      exact smoothTransition.le_one _
    rw [hd2]
    linarith
  · have hLle : (1 - c) * (a - 1) - c ≤ 0 := by nlinarith
    have hRnn : 0 ≤ r / 2 * a := by nlinarith
    nlinarith [mul_nonneg hd0 (sub_nonneg.2 (hLle.trans hRnn))]

theorem strictMonoOn_squeezeHalf (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) :
    StrictMonoOn (squeezeHalf r ρ) (Ioi (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _) contDiff_squeezeHalf.continuous.continuousOn
    fun _ hx => deriv_squeezeHalf_pos hr hρ hρ' (interior_subset hx)

variable {ρ : Bool → ℝ}

theorem squeezeHeight_of_pos (ha : 0 < a) : squeezeHeight r ρ a = squeezeHalf r (ρ false) a :=
  if_pos ha

theorem squeezeHeight_of_nonpos (ha : a ≤ 0) :
    squeezeHeight r ρ a = -squeezeHalf r (ρ true) (-a) :=
  if_neg ha.not_gt

theorem contDiffAt_squeezeHeight (ha : a ≠ 0) : ContDiffAt ℝ ∞ (squeezeHeight r ρ) a := by
  rcases ha.lt_or_gt with h | h
  · have hn : ContDiff ℝ ∞ fun x => -squeezeHalf r (ρ true) (-x) :=
      (contDiff_squeezeHalf.comp contDiff_neg).neg
    exact hn.contDiffAt.congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun x hx => squeezeHeight_of_nonpos hx.le)
  · exact contDiff_squeezeHalf.contDiffAt.congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun x hx => squeezeHeight_of_pos hx)

theorem deriv_squeezeHeight_pos (hr : 0 < r) (hρ : ∀ b, ρ b ∈ Ioc 0 (1 / 2)) (ha : 1 / 2 < |a|) :
    0 < deriv (squeezeHeight r ρ) a := by
  rcases lt_or_ge 0 a with h | h
  · rw [Filter.EventuallyEq.deriv_eq ((eventually_gt_nhds h).mono
      fun x hx => squeezeHeight_of_pos hx)]
    exact deriv_squeezeHalf_pos hr (hρ false).1 (hρ false).2 (abs_of_pos h ▸ ha)
  · have h0 : a < 0 := lt_of_le_of_ne h fun e => by simp [e] at ha; linarith
    rw [Filter.EventuallyEq.deriv_eq ((eventually_lt_nhds h0).mono
      fun x hx => squeezeHeight_of_nonpos hx.le), deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact deriv_squeezeHalf_pos hr (hρ true).1 (hρ true).2 (abs_of_neg h0 ▸ ha)

theorem squeezeHeight_of_two_le (ha : 2 ≤ |a|) : squeezeHeight r ρ a = r / 2 * a := by
  rcases lt_or_ge 0 a with h | h
  · rw [squeezeHeight_of_pos h, squeezeHalf_of_two_le (abs_of_pos h ▸ ha)]
  · rw [squeezeHeight_of_nonpos h, squeezeHalf_of_two_le (abs_of_nonpos h ▸ ha)]
    ring

end DefectTQFT.FRS

end
