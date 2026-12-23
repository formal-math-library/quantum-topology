/-
The profile of a smooth turn from one coordinate axis to the other.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The profile of a smooth turn

The function `CurveDiagram.turnProfile` is `0` on `(-∞, -1]` and equal to
`(t + 1) / 3 * exp (1 / 3 - 1 / (t + 1))` for `t > -1`. It is smooth, flat to infinite order at
`-1`, strictly increasing on `[-1, ∞)` with positive derivative on `(-1, ∞)`, and takes the value
`1` at `2`. A curve `t ↦ (ρ (-t), ρ t)` built from it runs along the first coordinate axis for
`t ≤ -1`, along the second for `t ≥ 1`, and turns smoothly from the one to the other in between.

## Main results

* `CurveDiagram.contDiff_turnProfile`: the profile is smooth.
* `CurveDiagram.turnProfile_of_le`, `CurveDiagram.turnProfile_of_lt`: its two formulas.
* `CurveDiagram.turnProfile_pos`, `CurveDiagram.turnProfile_two`: it is positive on `(-1, ∞)` and
  `1` at `2`.
* `CurveDiagram.hasDerivAt_turnProfile`, `CurveDiagram.deriv_turnProfile_pos`,
  `CurveDiagram.strictMonoOn_turnProfile`: its derivative on `(-1, ∞)` is positive, so that it
  is strictly increasing on `[-1, ∞)`.
-/

open Set
open scoped ContDiff

namespace CurveDiagram

/-- The profile of a smooth turn: `ρ(t) = 0` for `t ≤ -1` and
`ρ(t) = (t + 1) / 3 * exp (1 / 3 - 1 / (t + 1))` for `t > -1`. -/
noncomputable def turnProfile (t : ℝ) : ℝ :=
  (t + 1) / 3 * Real.exp (1 / 3) * expNegInvGlue (t + 1)

/-- The profile of a smooth turn is a smooth function on the real line. -/
theorem contDiff_turnProfile : ContDiff ℝ ∞ turnProfile :=
  (((contDiff_id.add contDiff_const).div_const 3).mul contDiff_const).mul
    (expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const))

/-- The profile of a smooth turn vanishes on `(-∞, -1]`. -/
theorem turnProfile_of_le {t : ℝ} (h : t ≤ -1) : turnProfile t = 0 := by
  rw [turnProfile, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

/-- The profile of a smooth turn on `(-1, ∞)`: it is `(t + 1) / 3 * exp (1 / 3 - 1 / (t + 1))`. -/
theorem turnProfile_of_lt {t : ℝ} (h : -1 < t) :
    turnProfile t = (t + 1) / 3 * Real.exp (1 / 3 - 1 / (t + 1)) := by
  have h' : ¬ t + 1 ≤ 0 := by linarith
  rw [turnProfile, expNegInvGlue, if_neg h', mul_assoc, ← Real.exp_add, one_div (t + 1),
    sub_eq_add_neg]

/-- The profile of a smooth turn is positive on `(-1, ∞)`. -/
theorem turnProfile_pos {t : ℝ} (h : -1 < t) : 0 < turnProfile t := by
  have ht : 0 < t + 1 := by linarith
  rw [turnProfile_of_lt h]
  positivity

/-- The profile of a smooth turn takes the value `1` at `2`. -/
theorem turnProfile_two : turnProfile 2 = 1 := by
  rw [turnProfile_of_lt (by norm_num)]
  norm_num

/-- The derivative of the profile of a smooth turn at a point `t > -1` is
`exp (1 / 3 - 1 / (t + 1)) * (1 / 3 + 1 / (3 * (t + 1)))`. -/
theorem hasDerivAt_turnProfile {t : ℝ} (h : -1 < t) :
    HasDerivAt turnProfile (Real.exp (1 / 3 - 1 / (t + 1)) * (1 / 3 + 1 / (3 * (t + 1)))) t := by
  have ht : t + 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s : ℝ => (s + 1) / 3) (1 / 3) t :=
    ((hasDerivAt_id t).add_const 1).div_const 3
  have h2 : HasDerivAt (fun s : ℝ => 1 / 3 - 1 / (s + 1)) (1 / (t + 1) ^ 2) t := by
    have h := (((hasDerivAt_id' t).add_const 1).inv ht).const_sub (1 / 3)
    have hfun : (fun s : ℝ => 1 / 3 - 1 / (s + 1)) =
        fun s => 1 / 3 - (fun s : ℝ => s + 1)⁻¹ s := by
      funext s
      simp [one_div]
    rw [hfun]
    exact h.congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ => (s + 1) / 3 * Real.exp (1 / 3 - 1 / (s + 1))) _ t :=
    h1.mul h2.exp
  have h4 : turnProfile =ᶠ[nhds t] fun s : ℝ => (s + 1) / 3 * Real.exp (1 / 3 - 1 / (s + 1)) := by
    filter_upwards [Ioi_mem_nhds h] with s hs using turnProfile_of_lt hs
  refine (h3.congr_of_eventuallyEq h4).congr_deriv ?_
  field_simp

/-- The derivative of the profile of a smooth turn is positive on `(-1, ∞)`. -/
theorem deriv_turnProfile_pos {t : ℝ} (h : -1 < t) : 0 < deriv turnProfile t := by
  have ht : 0 < t + 1 := by linarith
  rw [(hasDerivAt_turnProfile h).deriv]
  positivity

/-- The profile of a smooth turn is strictly increasing on `[-1, ∞)`. -/
theorem strictMonoOn_turnProfile : StrictMonoOn turnProfile (Ici (-1)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) contDiff_turnProfile.continuous.continuousOn
    fun t ht => deriv_turnProfile_pos (by simpa using ht)

end CurveDiagram
