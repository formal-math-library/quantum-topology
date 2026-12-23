/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A bound on the slope of the smooth transition

The smooth transition has slope at most `22`, so small multiples of cutoffs built from it are
Lipschitz with small constants.

## Main results

* `Real.smoothTransition.deriv_le`: the slope is at most `22`.
* `Real.smoothTransition.lipschitzWith`: the transition is `22`-Lipschitz.
-/

open Set

noncomputable section

namespace Real.smoothTransition

/-- The derivative of the transition. -/
theorem hasDerivAt (x : ℝ) :
    HasDerivAt smoothTransition
      (smoothTransition x * smoothTransition (1 - x) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2)) x := by
  have hg : ∀ y : ℝ, HasDerivAt expNegInvGlue (y⁻¹ ^ 2 * expNegInvGlue y) y := fun y ↦ by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have h2 : HasDerivAt (fun y : ℝ ↦ expNegInvGlue (1 - y))
      ((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * (-1)) x :=
    (hg (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
  refine ((hg x).div ((hg x).add h2) (pos_denom x).ne').congr_deriv ?_
  simp only [smoothTransition, sub_sub_cancel, Pi.add_apply]
  have := pos_denom x
  rw [add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x)]
  field_simp
  ring

/-- Below one half the transition vanishes at `0` to the second order, with a small constant. -/
theorem mul_inv_sq_le {x : ℝ} (h : x ≤ 1 / 2) : smoothTransition x * x⁻¹ ^ 2 ≤ 18 := by
  rcases le_or_gt x 0 with h0 | h0
  · simp [zero_of_nonpos h0]
  have hb : exp (-(2 : ℝ)) ≤ expNegInvGlue (1 - x) := by
    rw [expNegInvGlue, if_neg (by linarith)]
    refine exp_le_exp.2 ?_
    rw [neg_le_neg_iff]
    exact (inv_le_comm₀ (by linarith) two_pos).2 (by linarith)
  have he2 : exp (2 : ℝ) ≤ 9 := by
    have := exp_one_lt_three
    have hp : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos (1 : ℝ)]
  have hb9 : (1 : ℝ) / 9 ≤ expNegInvGlue (1 - x) := by
    refine le_trans ?_ hb
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) he2
  have ha : x⁻¹ ^ 2 * expNegInvGlue x ≤ 2 := by
    rw [expNegInvGlue, if_neg (not_le.2 h0), exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have := quadratic_le_exp_of_nonneg (x := x⁻¹) (by positivity)
    nlinarith [inv_pos.2 h0]
  rw [smoothTransition, div_mul_eq_mul_div, div_le_iff₀ (pos_denom x)]
  nlinarith [expNegInvGlue.nonneg x]

/-- **The slope of the transition is at most `22`.** -/
theorem deriv_le (x : ℝ) : deriv smoothTransition x ≤ 22 := by
  rw [(hasDerivAt x).deriv]
  have key : ∀ y : ℝ, y ≤ 1 / 2 →
      smoothTransition y * smoothTransition (1 - y) * (y⁻¹ ^ 2 + (1 - y)⁻¹ ^ 2) ≤ 22 := by
    intro y hy
    have h1 : (1 - y)⁻¹ ^ 2 ≤ 4 := by
      have : (1 - y)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) two_pos).2 (by linarith)
      have h0 : 0 ≤ (1 - y)⁻¹ := inv_nonneg.2 (by linarith)
      nlinarith
    have := mul_inv_sq_le hy
    have := mul_le_mul_of_nonneg_left h1 (nonneg y)
    have := le_one y
    have := le_one (1 - y)
    have := nonneg (1 - y)
    have h2 : 0 ≤ smoothTransition y * (y⁻¹ ^ 2 + (1 - y)⁻¹ ^ 2) :=
      mul_nonneg (nonneg y) (by positivity)
    nlinarith
  rcases le_total x (1 / 2) with h | h
  · exact key x h
  · have := key (1 - x) (by linarith)
    rw [sub_sub_cancel] at this
    linarith

/-- The transition is `22`-Lipschitz. -/
theorem lipschitzWith : LipschitzWith 22 smoothTransition :=
  lipschitzWith_of_nnnorm_deriv_le (smoothTransition.contDiff (n := 1) |>.differentiable (by simp))
    fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnnorm, norm_of_nonneg smoothTransition.monotone.deriv_nonneg]
      simpa using deriv_le x

end Real.smoothTransition

end
