/-
A smooth minimum of two real numbers.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A smooth minimum

The function `Real.softMin e a w = a - e * R ((a - w) / e)`, where `R` is a smooth ramp with
`R s = 0` for `s ≤ -1` and `R s = s` for `s ≥ 1`, is smooth in `(a, w)`, is symmetric in `a` and
`w`, is at most `min a w`, agrees with `min a w` when `|a - w| ≥ e`, and its differential is a
convex combination of the differentials of `a` and `w`.  This file contains auxiliary definitions
for lemmas only.

## Main definitions

* `Real.softStep`: a smooth step from `0` at `-1` to `1` at `1`.
* `Real.softRamp`: its primitive, a smooth ramp.
* `Real.softMin`: the smooth minimum.
-/

open Set Filter Topology

open scoped ContDiff

namespace Real

/-- The smooth step from `0` at `s = -1` to `1` at `s = 1`. -/
noncomputable def softStep (s : ℝ) : ℝ :=
  smoothTransition ((s + 1) / 2)

/-- The smooth step is smooth. -/
theorem contDiff_softStep : ContDiff ℝ ∞ softStep :=
  smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

/-- The smooth step is continuous. -/
theorem continuous_softStep : Continuous softStep :=
  contDiff_softStep.continuous

/-- The smooth step vanishes up to `-1`. -/
theorem softStep_of_le {s : ℝ} (h : s ≤ -1) : softStep s = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The smooth step is `1` from `1` on. -/
theorem softStep_of_ge {s : ℝ} (h : 1 ≤ s) : softStep s = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The smooth step is nonnegative. -/
theorem softStep_nonneg (s : ℝ) : 0 ≤ softStep s :=
  smoothTransition.nonneg _

/-- The smooth step at `-s` and at `s` add up to `1`. -/
theorem softStep_neg (s : ℝ) : softStep (-s) = 1 - softStep s := by
  rw [softStep, softStep, ← smoothTransition_one_sub]
  congr 1
  ring

/-- The smooth step is positive after `-1`. -/
theorem softStep_pos {s : ℝ} (h : -1 < s) : 0 < softStep s :=
  smoothTransition.pos_of_pos (by linarith)

/-- The smooth step is less than `1` before `1`. -/
theorem softStep_lt_one {s : ℝ} (h : s < 1) : softStep s < 1 := by
  have := softStep_pos (s := -s) (by linarith)
  rw [softStep_neg] at this
  linarith

/-- The smooth ramp: the primitive of the smooth step that vanishes at `-1`. -/
noncomputable def softRamp (s : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..s, softStep u

/-- At every point the smooth ramp has the smooth step as its derivative. -/
theorem hasDerivAt_softRamp (s : ℝ) : HasDerivAt softRamp (softStep s) s :=
  intervalIntegral.integral_hasDerivAt_right (continuous_softStep.intervalIntegrable _ _)
    (continuous_softStep.stronglyMeasurableAtFilter _ _) continuous_softStep.continuousAt

/-- The derivative of the smooth ramp is the smooth step. -/
theorem deriv_softRamp : deriv softRamp = softStep :=
  funext fun s => (hasDerivAt_softRamp s).deriv

/-- The smooth ramp is differentiable. -/
theorem differentiable_softRamp : Differentiable ℝ softRamp :=
  fun s => (hasDerivAt_softRamp s).differentiableAt

/-- The smooth ramp is smooth. -/
theorem contDiff_softRamp : ContDiff ℝ ∞ softRamp := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨differentiable_softRamp, deriv_softRamp ▸ contDiff_softStep⟩

/-- The smooth ramp vanishes up to `-1`. -/
theorem softRamp_of_le {s : ℝ} (h : s ≤ -1) : softRamp s = 0 := by
  rw [softRamp]
  have : ∫ u in (-1 : ℝ)..s, softStep u = ∫ u in (-1 : ℝ)..s, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_ge h] at hu
    exact softStep_of_le hu.2
  rw [this, intervalIntegral.integral_zero]

/-- The smooth ramp at `s` exceeds the smooth ramp at `-s` by `s`. -/
theorem softRamp_sub_softRamp_neg (s : ℝ) : softRamp s - softRamp (-s) = s := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => softRamp x - softRamp (-x) - x) 0 x := by
    intro x
    have h1 := hasDerivAt_softRamp x
    have h2 : HasDerivAt (fun x => softRamp (-x)) (softStep (-x) * (-1)) x :=
      (hasDerivAt_softRamp (-x)).comp x (hasDerivAt_neg x)
    have h3 := (h1.sub h2).sub (hasDerivAt_id x)
    have e : softStep x - softStep (-x) * -1 - 1 = 0 := by
      rw [softStep_neg]
      ring
    rw [e] at h3
    exact h3
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv)
    s 0
  have hc' : softRamp s - softRamp (-s) - s = softRamp 0 - softRamp (-0) - 0 := hc
  rw [neg_zero, sub_self, sub_zero] at hc'
  linarith

/-- The smooth ramp is the identity from `1` on. -/
theorem softRamp_of_ge {s : ℝ} (h : 1 ≤ s) : softRamp s = s := by
  have h1 := softRamp_sub_softRamp_neg s
  rw [softRamp_of_le (by linarith : -s ≤ -1)] at h1
  linarith

/-- The smooth ramp is monotone. -/
theorem monotone_softRamp : Monotone softRamp :=
  monotone_of_deriv_nonneg differentiable_softRamp fun s => by
    rw [deriv_softRamp]
    exact softStep_nonneg s

/-- The smooth ramp is nonnegative. -/
theorem softRamp_nonneg (s : ℝ) : 0 ≤ softRamp s := by
  rcases le_total s (-1) with h | h
  · rw [softRamp_of_le h]
  · rw [← softRamp_of_le (le_refl (-1 : ℝ))]
    exact monotone_softRamp h

/-- The smooth ramp is positive after `-1`. -/
theorem softRamp_pos {s : ℝ} (h : -1 < s) : 0 < softRamp s := by
  have hm : StrictMonoOn softRamp (Ici (-1 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) differentiable_softRamp.continuous.continuousOn
      fun x hx => ?_
    rw [interior_Ici] at hx
    rw [deriv_softRamp]
    exact softStep_pos hx
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h
  rwa [softRamp_of_le le_rfl] at this

/-- Before `1` the smooth ramp lies strictly above the identity. -/
theorem lt_softRamp {s : ℝ} (h : s < 1) : s < softRamp s := by
  have h1 := softRamp_sub_softRamp_neg s
  have h2 := softRamp_pos (s := -s) (by linarith)
  linarith

/-- A smooth minimum of `a` and `w` at the scale `e > 0`: it is at most `min a w`, and it is
`min a w` when `|a - w| ≥ e`. -/
noncomputable def softMin (e a w : ℝ) : ℝ :=
  a - e * softRamp ((a - w) / e)

/-- The smooth minimum is symmetric in its two arguments. -/
theorem softMin_comm {e : ℝ} (he : e ≠ 0) (a w : ℝ) : softMin e a w = softMin e w a := by
  have h := softRamp_sub_softRamp_neg ((a - w) / e)
  have h2 : (w - a) / e = -((a - w) / e) := by ring
  rw [softMin, softMin, h2]
  have h3 : e * ((a - w) / e) = a - w := by field_simp
  have : e * softRamp ((a - w) / e) - e * softRamp (-((a - w) / e)) = a - w := by
    rw [← mul_sub, h, h3]
  linarith

/-- The smooth minimum is the first argument when this is smaller by at least the scale. -/
theorem softMin_of_le {e a w : ℝ} (he : 0 < e) (h : a ≤ w - e) : softMin e a w = a := by
  have : (a - w) / e ≤ -1 := by
    rw [div_le_iff₀ he]
    linarith
  rw [softMin, softRamp_of_le this, mul_zero, sub_zero]

/-- The smooth minimum is the second argument when this is smaller by at least the scale. -/
theorem softMin_of_ge {e a w : ℝ} (he : 0 < e) (h : w ≤ a - e) : softMin e a w = w := by
  rw [softMin_comm he.ne', softMin_of_le he h]

/-- The smooth minimum is at most the first argument. -/
theorem softMin_le_left {e : ℝ} (he : 0 < e) (a w : ℝ) : softMin e a w ≤ a := by
  have := mul_nonneg he.le (softRamp_nonneg ((a - w) / e))
  rw [softMin]
  linarith

/-- The smooth minimum is at most the second argument. -/
theorem softMin_le_right {e : ℝ} (he : 0 < e) (a w : ℝ) : softMin e a w ≤ w := by
  rw [softMin_comm he.ne']
  exact softMin_le_left he w a

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of a smooth minimum is a convex combination of the two differentials. -/
theorem _root_.HasFDerivAt.softMin {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E} {e : ℝ} (he : e ≠ 0)
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => softMin e (f y) (g y))
      ((1 - softStep ((f x - g x) / e)) • f' + softStep ((f x - g x) / e) • g') x := by
  have h1 : HasFDerivAt (fun y => (f y - g y) / e) ((1 / e) • (f' - g')) x := by
    have e1 : (fun y => (f y - g y) / e) = fun y => 1 / e * (f y - g y) := by
      funext y
      ring
    rw [e1]
    exact (hf.sub hg).const_mul (1 / e)
  have h2 : HasFDerivAt (fun y => softRamp ((f y - g y) / e))
      (softStep ((f x - g x) / e) • ((1 / e) • (f' - g'))) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := softRamp) x (hasDerivAt_softRamp ((f x - g x) / e)) h1
  refine (hf.sub (h2.const_mul e)).congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  simp only [sub_apply, smul_apply, add_apply, smul_eq_mul]
  field_simp
  ring

/-- The smooth minimum of two smooth functions is smooth. -/
theorem _root_.ContDiff.softMin {f g : E → ℝ} (e : ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun y => softMin e (f y) (g y) :=
  hf.sub (contDiff_const.mul (contDiff_softRamp.comp ((hf.sub hg).div_const e)))

end Real
