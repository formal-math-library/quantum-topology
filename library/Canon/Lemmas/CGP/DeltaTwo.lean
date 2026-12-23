/-
The scalar `δ = λ Δ₊` at the level `2`.
-/
import Canon.Lemmas.CGP.EmptyValue

/-!
# The scalar `δ` at the level `2`

At `r = 2` the scalar `δ = λ Δ₊ = q^{-3/2} e^{-i(s+1)π/4}` of Blanchet, Costantino, Geer and
Patureau-Mirand is `e^{-3iπ/2} = i`.
-/

namespace CGP

/-- At the level `2`, `δ = λ Δ₊ = i`. -/
theorem lambda_mul_deltaPlus_two_eq_I : lambda 2 * deltaPlus 2 = Complex.I := by
  rw [lambda_mul_deltaPlus (by decide), qPow, ← Complex.exp_add]
  have h : (Real.pi : ℂ) * Complex.I * (-3 / 2) / ((2 : ℕ) : ℂ) +
      -(Complex.I * (((2 % 4 : ℕ) : ℂ) + 1) * Real.pi / 4) =
      (Real.pi : ℂ) / 2 * Complex.I - 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, Complex.exp_pi_div_two_mul_I]

end CGP
