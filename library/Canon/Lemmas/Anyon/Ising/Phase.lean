/-
The number `√2` and the phases `e^{iαπ/4}`, `e^{iπ/8}`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# The number `√2` and eighth roots of unity

Auxiliary lemmas for computations with the Ising data: the complex number `√2` squares to `2`,
`e^{iαπ/4} = (1 + iα)/√2` for a sign `α`, and `e^{iπ/8}` squares to `(1 + i)/√2`.
-/

namespace Anyon.Ising

open Complex Real

/-- The complex number `√2` squares to `2`. -/
theorem sqrt_two_mul_self : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The complex number `√2` is not zero. -/
theorem sqrt_two_ne_zero : ((√2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have := sqrt_two_mul_self
  rw [h] at this
  norm_num at this

/-- `e^{iαπ/4} = (1 + iα)/√2` for a sign `α`. -/
theorem cexp_quarter {α : ℂ} (hα : α = 1 ∨ α = -1) :
    cexp (I * α * π / 4) = (1 + I * α) / ((√2 : ℝ) : ℂ) := by
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  have hc : Complex.cos ((π / 4 : ℝ) : ℂ) = ((√2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsn : Complex.sin ((π / 4 : ℝ) : ℂ) = ((√2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
  rcases hα with rfl | rfl
  · rw [show I * 1 * (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      hc, hsn]
    push_cast
    grind
  · rw [show I * (-1) * (π : ℂ) / 4 = (-((π / 4 : ℝ) : ℂ)) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, hc, hsn]
    push_cast
    grind

/-- `e^{iπ/8}` squares to `(1 + i)/√2`. -/
theorem cexp_eighth_sq : cexp (I * π / 8) ^ 2 = (1 + I) / ((√2 : ℝ) : ℂ) := by
  have h := cexp_quarter (α := 1) (Or.inl rfl)
  rw [mul_one] at h
  rw [← h, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end Anyon.Ising
