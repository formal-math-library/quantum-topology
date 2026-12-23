/-
The golden ratio and tenth roots of unity.
-/
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The golden ratio and tenth roots of unity

Auxiliary lemmas for computations with the Fibonacci anyons: the complex golden ratio `φ` and
its inverse, the number `φ^{-1/2}`, and the phase `ω = e^{iπ/5}`, which satisfies
`ω² = φ ω - 1`.
-/

namespace Anyon

open Complex Real goldenRatio

/-- The complex golden ratio satisfies `φ² = φ + 1`. -/
theorem fib_goldenRatio_sq : ((φ : ℝ) : ℂ) ^ 2 = φ + 1 := by
  exact_mod_cast Real.goldenRatio_sq

/-- The complex golden ratio is not zero. -/
theorem fib_goldenRatio_ne_zero : ((φ : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast Real.goldenRatio_ne_zero

/-- The inverse `φ⁻¹` of the golden ratio satisfies `φ⁻² + φ⁻¹ = 1`. -/
theorem fib_inv_goldenRatio_sq : ((φ : ℝ) : ℂ)⁻¹ ^ 2 + ((φ : ℝ) : ℂ)⁻¹ = 1 := by
  have h := fib_goldenRatio_sq
  have h0 := fib_goldenRatio_ne_zero
  field_simp
  linear_combination -h

/-- The golden ratio is `φ⁻¹ + 1`. -/
theorem fib_goldenRatio_eq : ((φ : ℝ) : ℂ) = ((φ : ℝ) : ℂ)⁻¹ + 1 := by
  have h := fib_goldenRatio_sq
  have h0 := fib_goldenRatio_ne_zero
  field_simp
  linear_combination h

/-- The number `φ^{-1/2}` squares to `φ⁻¹`. -/
theorem fib_inv_sqrt_sq : ((√φ : ℝ) : ℂ)⁻¹ ^ 2 = ((φ : ℝ) : ℂ)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt Real.goldenRatio_pos.le]

/-- The phase `ω = e^{iπ/5}` satisfies `ω² = φ ω - 1`. -/
theorem fib_cexp_sq : cexp (π * I / 5) ^ 2 = φ * cexp (π * I / 5) - 1 := by
  have h1 : cexp (π * I / 5) =
      Complex.cos ((π / 5 : ℝ) : ℂ) + Complex.sin ((π / 5 : ℝ) : ℂ) * I := by
    rw [← Complex.exp_mul_I]
    congr 1
    push_cast
    ring
  have hc : Complex.cos ((π / 5 : ℝ) : ℂ) = (φ : ℂ) / 2 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_five, Real.goldenRatio]
    push_cast
    ring
  have hs := Complex.sin_sq_add_cos_sq ((π / 5 : ℝ) : ℂ)
  rw [h1]
  rw [hc] at hs ⊢
  linear_combination Complex.sin ((π / 5 : ℝ) : ℂ) ^ 2 * Complex.I_sq - hs

/-- `e^{-4πi/5} = -e^{iπ/5}`. -/
theorem fib_cexp_neg_four : cexp (-(4 * π * I / 5)) = -cexp (π * I / 5) := by
  rw [show -(4 * π * I / 5) = π * I / 5 - π * I by ring, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

/-- `e^{3πi/5} = (e^{iπ/5})³`. -/
theorem fib_cexp_three : cexp (3 * π * I / 5) = cexp (π * I / 5) ^ 3 := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `e^{4πi/5} = (e^{iπ/5})⁴`. -/
theorem fib_cexp_four : cexp (4 * π * I / 5) = cexp (π * I / 5) ^ 4 := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end Anyon
