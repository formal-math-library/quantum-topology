import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The first two derivatives of the flat function

## Main results

* `CobordismLow.hasDerivAt_expNegInvGlue`: the derivative is `expNegInvGlue x / x ^ 2` everywhere.
* `CobordismLow.hasDerivAt_expNegInvGlue_div_sq`: the derivative of that.
-/

noncomputable section

namespace CobordismLow

/-- Derivative of the flat function. -/
theorem hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue (expNegInvGlue x / x ^ 2) x := by
  simpa [div_eq_mul_inv, mul_comm] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

/-- Second derivative of the flat function. -/
theorem hasDerivAt_expNegInvGlue_div_sq (x : ℝ) :
    HasDerivAt (fun x => expNegInvGlue x / x ^ 2)
      (expNegInvGlue x * (1 - 2 * x) / x ^ 4) x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X ^ 2) x
  simp only [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
  convert h using 1
  · funext y; ring
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · field_simp
      simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
      field_simp

end CobordismLow
