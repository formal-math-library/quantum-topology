import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The profile of a zigzag

A smooth function of one variable that rises from `-∞` to a local maximum, falls to a local minimum
and rises to `∞` again. Its graph, read as a curve over the vertical axis, is the zigzag which
shows that two points of opposite signs are dual to each other. To the right of `-2` it is
`x ^ 2 - 1`, so that its reflection has the same local minimum.

## Main definitions

* `AdditionalLemmas.FramedCurves.profile`: the function.
* `AdditionalLemmas.FramedCurves.profileSlope`: its derivative.
-/

open Set
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.FramedCurves

/-- The derivative of the profile: `2 * x` to the right of `-2` and `-2 * x` to the left of `-3`. -/
def profileSlope (x : ℝ) : ℝ := 2 * x * (1 - 2 * Real.smoothTransition (-x - 2))

/-- The profile of the zigzag. -/
def profile (x : ℝ) : ℝ := (∫ u in (0 : ℝ)..x, profileSlope u) - 1

theorem contDiff_profileSlope : ContDiff ℝ ∞ profileSlope := by
  unfold profileSlope
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  fun_prop

theorem hasDerivAt_profile (x : ℝ) : HasDerivAt profile (profileSlope x) x :=
  (contDiff_profileSlope.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.sub_const 1

theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_profile x).differentiableAt,
    (funext fun x => (hasDerivAt_profile x).deriv : deriv profile = profileSlope) ▸
      contDiff_profileSlope⟩

theorem profileSlope_of_ge {x : ℝ} (h : -2 ≤ x) : profileSlope x = 2 * x := by
  rw [profileSlope, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem profileSlope_of_le {x : ℝ} (h : x ≤ -3) : profileSlope x = -(2 * x) := by
  rw [profileSlope, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- To the right of `-2` the profile is a parabola. -/
theorem profile_of_ge {x : ℝ} (h : -2 ≤ x) : profile x = x ^ 2 - 1 := by
  have : ∫ u in (0 : ℝ)..x, profileSlope u = ∫ u in (0 : ℝ)..x, 2 * u :=
    intervalIntegral.integral_congr fun u hu => profileSlope_of_ge
      ((le_min (by norm_num) h).trans hu.1)
  rw [profile, this, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- To the left of `-3` the profile is a parabola. -/
theorem profile_of_le {x : ℝ} (h : x ≤ -3) : profile x = profile (-3) + 9 - x ^ 2 := by
  have hi (a b : ℝ) : IntervalIntegrable profileSlope MeasureTheory.volume a b :=
    contDiff_profileSlope.continuous.intervalIntegrable a b
  have : ∫ u in (-3 : ℝ)..x, profileSlope u = ∫ u in (-3 : ℝ)..x, -(2 * u) :=
    intervalIntegral.integral_congr fun u hu => profileSlope_of_le (hu.2.trans (max_le le_rfl h))
  rw [profile, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (-3)) (hi _ _), this,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, integral_id, profile]
  ring

/-- Between `-3` and `3` the slope is at most `6`. -/
theorem abs_profileSlope_le {x : ℝ} (h : |x| ≤ 3) : |profileSlope x| ≤ 6 := by
  have h0 := Real.smoothTransition.nonneg (-x - 2)
  have h1 := Real.smoothTransition.le_one (-x - 2)
  rw [profileSlope, abs_mul, abs_mul, abs_two]
  have h2 : |1 - 2 * Real.smoothTransition (-x - 2)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  calc 2 * |x| * |1 - 2 * Real.smoothTransition (-x - 2)| ≤ 2 * 3 * 1 := by gcongr
    _ = 6 := by norm_num

/-- Between `-3` and `3` the profile is at most `19`. -/
theorem abs_profile_le {x : ℝ} (h : |x| ≤ 3) : |profile x| ≤ 19 := by
  have h0 : ∀ u ∈ uIoc 0 x, ‖profileSlope u‖ ≤ 6 := fun u hu => abs_profileSlope_le <| by
    rw [mem_uIoc] at hu
    rw [abs_le] at h ⊢
    rcases hu with hu | hu <;> constructor <;> linarith [h.1, h.2, hu.1, hu.2]
  have h1 : |∫ u in (0 : ℝ)..x, profileSlope u| ≤ 6 * |x - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const h0
  rw [sub_zero] at h1
  rw [abs_le] at h1 ⊢
  constructor <;> rw [profile] <;> linarith [h1.1, h1.2]

/-- To the left of `-2` the profile falls only where it is above `3`. -/
theorem le_profile_of_slope_nonpos {x : ℝ} (hx : x ≤ -2) (h : profileSlope x ≤ 0) :
    3 ≤ profile x := by
  have h1 : 2 * Real.smoothTransition (-x - 2) ≤ 1 := by
    rw [profileSlope] at h
    nlinarith
  have h2 : AntitoneOn profile (Icc x (-2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) contDiff_profile.continuous.continuousOn
      (fun u _ => (hasDerivAt_profile u).differentiableAt.differentiableWithinAt) fun u hu => by
        rw [interior_Icc] at hu
        have h3 : Real.smoothTransition (-u - 2) ≤ Real.smoothTransition (-x - 2) :=
          Real.smoothTransition.monotone (by linarith [hu.1])
        rw [(hasDerivAt_profile u).deriv, profileSlope]
        nlinarith [hu.2]
  have h3 := h2 (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx
  rw [profile_of_ge le_rfl] at h3
  linarith

/-- Far from the origin the slope is positive. -/
theorem profileSlope_pos {x : ℝ} (h : 3 ≤ |x|) : 0 < profileSlope x := by
  rcases le_abs.1 h with h | h
  · rw [profileSlope_of_ge (by linarith)]
    linarith
  · rw [profileSlope_of_le (by linarith)]
    linarith

/-- The slope is larger than `-7`. -/
theorem profileSlope_add_pos (x : ℝ) : 0 < profileSlope x + 7 := by
  rcases le_total 3 |x| with h | h
  · linarith [profileSlope_pos h]
  · linarith [(abs_le.1 (abs_profileSlope_le h)).1]

/-- While the profile is straightened its critical values stay small. -/
theorem abs_profile_add_le {x θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (h : profileSlope x + 7 * θ ≤ 0) :
    |profile x + 7 * θ * x| ≤ 40 := by
  have hx : |x| ≤ 3 := by
    by_contra! h2
    linarith [profileSlope_pos h2.le]
  have h2 := abs_le.1 (abs_profile_le hx)
  have h3 := abs_le.1 hx
  rw [abs_le]
  constructor <;> nlinarith

/-- While the profile is straightened it stays proper. -/
theorem abs_le_of_abs_profile_add_le {x θ C : ℝ} (h0 : 0 ≤ θ) (h : |profile x + 7 * θ * x| ≤ C) :
    |x| ≤ C + 29 := by
  have hC := (abs_nonneg _).trans h
  rcases le_total |x| 3 with hx | hx
  · linarith
  have h2 : x ^ 2 ≤ C + 28 := by
    rcases le_abs.1 hx with hx | hx
    · rw [profile_of_ge (by linarith)] at h
      nlinarith [(abs_le.1 h).2, mul_nonneg h0 (by linarith : 0 ≤ x)]
    · rw [profile_of_le (by linarith)] at h
      have h3 := (abs_le.1 (abs_profile_le (x := -3) (by norm_num))).2
      nlinarith [(abs_le.1 h).1, mul_nonneg h0 (by linarith : 0 ≤ -x)]
  nlinarith [sq_abs x, abs_nonneg x]

end AdditionalLemmas.FramedCurves
