import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The primitive cube root of unity `exp (2 π i / 3)`

Rectangular form and the algebraic relations of `j = exp (2 π i / 3)`, used by the tests of the
special points of the Tutte plane.
-/

namespace Complex

/-- The number `exp (2 π i / 3)` in rectangular form: `-1/2 + (√3/2) i`. -/
theorem exp_two_pi_I_div_three :
    exp (2 * Real.pi * I / 3) = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  have h : (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hc, hs]
  apply Complex.ext <;> simp

/-- The square of `exp (2 π i / 3)` in rectangular form: `-1/2 - (√3/2) i`. -/
theorem exp_two_pi_I_div_three_sq :
    exp (2 * Real.pi * I / 3) ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  rw [exp_two_pi_I_div_three]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [pow_two] <;> nlinarith

/-- The number `exp (2 π i / 3)` is a cube root of unity. -/
theorem exp_two_pi_I_div_three_pow_three : exp (2 * Real.pi * I / 3) ^ 3 = 1 := by
  rw [← exp_nat_mul]
  have : ((3 : ℕ) : ℂ) * (2 * Real.pi * I / 3) = 2 * Real.pi * I := by
    push_cast; ring
  rw [this, exp_two_pi_mul_I]

/-- The number `exp (2 π i / 3)` is not `1`, so it is a primitive cube root of unity. -/
theorem exp_two_pi_I_div_three_ne_one : exp (2 * Real.pi * I / 3) ≠ 1 := by
  rw [exp_two_pi_I_div_three]
  intro h
  have := congrArg Complex.re h
  norm_num at this

/-- The number `j = exp (2 π i / 3)` satisfies `j² + j + 1 = 0`. -/
theorem exp_two_pi_I_div_three_sq_add :
    exp (2 * Real.pi * I / 3) ^ 2 + exp (2 * Real.pi * I / 3) + 1 = 0 := by
  have h3 := exp_two_pi_I_div_three_pow_three
  have h1 := exp_two_pi_I_div_three_ne_one
  generalize exp (2 * Real.pi * I / 3) = w at h3 h1 ⊢
  have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) h1
  · exact h

end Complex
