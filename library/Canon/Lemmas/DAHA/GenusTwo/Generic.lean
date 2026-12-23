/-
The formal parameters are generic.
-/
import Canon.DAHA.GenusTwo.Parameters
import Canon.Lemmas.GenusTwoDAHA.Coefficient
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith

/-!
# Genericity of the formal parameters and of two numbers

A monomial in the two indeterminates with natural exponents, not both zero, is not one: its
value at `(2, 2)` exceeds one. Hence the formal parameters are generic; so are the numbers
`2` and `3` in place of the fourth roots.
-/

noncomputable section

namespace GenusTwoDAHA

/-- The squares of the formal fourth roots are generic parameters. -/
theorem isGeneric_parameters :
    IsGeneric ((qFourth ℚ : ParameterField ℚ) ^ 2) ((tFourth ℚ : ParameterField ℚ) ^ 2) := by
  refine ⟨pow_ne_zero _ (qFourth ℚ).ne_zero, pow_ne_zero _ (tFourth ℚ).ne_zero,
    fun n m hn hm hnm h => ?_⟩
  lift n to ℕ using hn
  lift m to ℕ using hm
  set p : ParameterField ℚ :=
    ((qFourth ℚ : ParameterField ℚ) ^ 2) ^ n * ((tFourth ℚ : ParameterField ℚ) ^ 2) ^ m
  have hp : p ≠ 0 := mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (qFourth ℚ).ne_zero))
    (pow_ne_zero _ (pow_ne_zero _ (tFourth ℚ).ne_zero))
  simp only [qtBracket, zpow_natCast, sub_eq_zero] at h
  have h2 : p * p = 1 := by
    conv_lhs => arg 1; rw [show p = p⁻¹ from h]
    exact inv_mul_cancel₀ hp
  simp only [p, qFourth, tFourth, parameter, Units.val_mk0, ← map_pow, ← map_mul] at h2
  rw [← (algebraMap (MvPolynomial (Fin 2) ℚ) (ParameterField ℚ)).map_one] at h2
  have := congrArg (MvPolynomial.eval fun _ : Fin 2 => (2 : ℚ))
    (IsFractionRing.injective _ (ParameterField ℚ) h2)
  simp only [map_mul, map_pow, MvPolynomial.eval_X, map_one, ← pow_mul, ← pow_add] at this
  have hlt : (1 : ℚ) < 2 ^ (2 * n + 2 * m + (2 * n + 2 * m)) :=
    one_lt_pow₀ (by norm_num) (by omega)
  exact hlt.ne' this

/-- The squares of `2` and `3` are generic parameters. -/
theorem isGeneric_two_three :
    IsGeneric (((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) ^ 2)
      (((Units.mk0 (3 : ℚ) three_ne_zero : ℚˣ) : ℚ) ^ 2) := by
  refine ⟨by norm_num, by norm_num, fun n m hn hm hnm h => ?_⟩
  lift n to ℕ using hn
  lift m to ℕ using hm
  simp only [qtBracket, Units.val_mk0, zpow_natCast, sub_eq_zero] at h
  have h2 : 1 < ((2 : ℚ) ^ 2) ^ n * ((3 : ℚ) ^ 2) ^ m := by
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa using one_lt_pow₀ (show (1 : ℚ) < 3 ^ 2 by norm_num) (by omega)
    · exact one_lt_mul_of_lt_of_le (one_lt_pow₀ (by norm_num) (by omega))
        (one_le_pow₀ (by norm_num))
  have h3 := inv_lt_one_of_one_lt₀ h2
  rw [← h] at h3
  linarith

end GenusTwoDAHA
