/-
The quotient of a cosine by a quadratic that has the same two zeros.
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A positive smooth factor of the cosine

The function `cos (π u / 2)` is `1 - u ^ 2` times a smooth function that is positive on `[-1, 1]`.
-/

open Real Set
open scoped ContDiff Topology

namespace BorderedFloer.CosFactor

/-- There is a smooth `h`, positive on `[-1, 1]`, with `(1 - u ^ 2) h(u) = cos (π u / 2)`. -/
theorem exists_cos_factor :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ ∀ u ∈ Icc (-1 : ℝ) 1,
      0 < h u ∧ (1 - u ^ 2) * h u = cos (π / 2 * u) := by
  let c : ℝ → ℝ := fun u => cos (π / 2 * u)
  have hc : AnalyticOnNhd ℝ c univ := fun u _ =>
    analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)
  have hd : ∀ (a : ℝ) (f : ℝ → ℝ), AnalyticOnNhd ℝ f univ → AnalyticOnNhd ℝ (dslope f a) univ := by
    intro a f hf u _
    rcases eq_or_ne u a with rfl | hu
    · obtain ⟨p, hp⟩ := hf u trivial
      exact ⟨_, HasFPowerSeriesAt.has_fpower_series_dslope_fslope hp⟩
    · have h1 : AnalyticAt ℝ (fun x => (x - a)⁻¹ * (f x - f a)) u :=
        ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 hu)).mul
          ((hf u trivial).sub analyticAt_const)
      exact h1.congr ((eventually_ne_nhds hu).mono fun x hx => by
        rw [dslope_of_ne _ hx, slope_def_module, smul_eq_mul])
  let d := dslope (dslope c 1) (-1)
  have hd' : AnalyticOnNhd ℝ d univ := hd _ _ (hd _ _ hc)
  have c1 : c 1 = 0 := by simp [c, cos_pi_div_two]
  have cm1 : c (-1) = 0 := by simp [c, cos_pi_div_two]
  have e1 : ∀ u, (u - 1) * dslope c 1 u = c u := fun u => by
    have := sub_smul_dslope c 1 u
    simpa [c1] using this
  have d0 : dslope c 1 (-1) = 0 := by
    have := e1 (-1); rw [cm1] at this; linarith
  have e2 : ∀ u, (1 - u ^ 2) * -d u = c u := fun u => by
    have := sub_smul_dslope (dslope c 1) (-1) u
    rw [← e1 u]
    simp [d0] at this
    linear_combination (u - 1) * this
  have hcd : ∀ u, HasDerivAt c (-sin (π / 2 * u) * (π / 2)) u := fun u => by
    simpa using ((hasDerivAt_id u).const_mul (π / 2)).cos
  refine ⟨fun u => -d u, (hd'.neg).contDiff, fun u hu => ⟨?_, e2 u⟩⟩
  have hD : ∀ v, HasDerivAt c (-2 * v * -d v + (1 - v ^ 2) * -deriv d v) v := fun v => by
    have h1 : HasDerivAt (fun u => (1 - u ^ 2) * -d u)
        (-(2 * v) * -d v + (1 - v ^ 2) * -deriv d v) v := by
      simpa using ((hasDerivAt_pow 2 v).const_sub 1).fun_mul
        ((hd' v trivial).differentiableAt.hasDerivAt.fun_neg)
    rw [funext e2] at h1
    exact h1.congr_deriv (by ring)
  rcases eq_or_lt_of_le hu.1 with rfl | h1
  · have h' := (hcd (-1)).unique (hD (-1))
    simp [sin_pi_div_two] at h'
    nlinarith [pi_pos]
  rcases eq_or_lt_of_le hu.2 with rfl | h2
  · have h' := (hcd 1).unique (hD 1)
    simp [sin_pi_div_two] at h'
    nlinarith [pi_pos]
  have hpos : 0 < cos (π / 2 * u) :=
    cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have e := e2 u
  change (1 - u ^ 2) * -d u = cos (π / 2 * u) at e
  by_contra hn
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 1 - u ^ 2 by nlinarith) (not_lt.1 hn)]

end BorderedFloer.CosFactor
