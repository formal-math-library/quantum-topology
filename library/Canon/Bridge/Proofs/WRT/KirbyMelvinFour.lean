/-
The normalisation of Kirby and Melvin at level four.
-/
import Canon.Bridge.Proofs.WRT.KirbyMelvinValue
import Canon.Lemmas.WRT.WittenValue

/-!
# The normalisation of Kirby and Melvin at level four

At the level `r = 4` the sums of the unknots with framings `±1` are `1 / (b c ^ (±1))`, so the
values of `WRT.IsKirbyMelvinValue` are those of the other part of the library.

## Main results

* `WRT.stabilizers_wittenRoot_four`.
-/

noncomputable section

open Complex

namespace WRT

/-- At a primitive sixteenth root of unity `A` the Kirby colour on the unknot with an odd framing
`n` has the value `2 (-A³)ⁿ`. -/
theorem colouredStabilizer_four_of_odd {K : Type*} [Field K] (A : Kˣ)
    (hA : IsPrimitiveRoot (A : K) 16) {n : ℤ} (hn : Odd n) :
    colouredStabilizer A (Finset.range (4 - 1)) n = 2 * (-(A : K) ^ 3) ^ n := by
  have h8 : (A : K) ^ 8 = -1 := pow_two_mul_eq_neg_one (r := 4) hA (by norm_num)
  have hAB : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := Units.mul_inv A
  have hd : (-((A ^ 2 : Kˣ) : K) - (((A ^ 2)⁻¹ : Kˣ) : K)) ^ 2 = 2 := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← inv_pow, ← Units.val_inv_eq_inv_val]
    linear_combination ((A⁻¹ : Kˣ) : K) ^ 4 * h8 + (-(A : K) ^ 4 *
      ((A : K) ^ 2 * ((A⁻¹ : Kˣ) : K) ^ 2 + 1) + 2) *
        ((A : K) * ((A⁻¹ : Kˣ) : K) + 1) * hAB
  rw [colouredStabilizer_eq_sum, show (4 - 1 : ℕ) = 3 from rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : ((twistFactor A 1 ^ n : Kˣ) : K) = (-(A : K) ^ 3) ^ n := by
    rw [Units.val_zpow_eq_zpow_val]
    simp [twistFactor]
  have h2 : ((twistFactor A 2 ^ n : Kˣ) : K) = -1 := by
    rw [Units.val_zpow_eq_zpow_val]
    simp [twistFactor, h8, hn.neg_one_zpow]
  rw [h1, h2, show twistFactor A 0 = 1 by simp [twistFactor]]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Polynomial.Chebyshev.S_zero,
    Polynomial.Chebyshev.S_one, Polynomial.Chebyshev.S_two, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow, one_zpow, Units.val_one,
    one_pow, mul_one]
  rw [hd]
  ring

/-- At level four the sums of the unknots with framings `±1` are `1 / (b c ^ (±1))`. -/
theorem stabilizers_wittenRoot_four :
    ((Real.sqrt (2 / (4 : ℕ)) * Real.sin (Real.pi / (4 : ℕ)) : ℝ) : ℂ) *
        cexp (-(3 * Real.pi * I * (((4 : ℕ) : ℂ) - 2) / (4 * (4 : ℕ)))) *
          colouredStabilizer (wittenRoot 4) (Finset.range (4 - 1)) 1 = 1 ∧
      ((Real.sqrt (2 / (4 : ℕ)) * Real.sin (Real.pi / (4 : ℕ)) : ℝ) : ℂ) *
        (cexp (-(3 * Real.pi * I * (((4 : ℕ) : ℂ) - 2) / (4 * (4 : ℕ)))))⁻¹ *
          colouredStabilizer (wittenRoot 4) (Finset.range (4 - 1)) (-1) = 1 := by
  have hA : IsPrimitiveRoot ((wittenRoot 4 : ℂˣ) : ℂ) 16 :=
    isPrimitiveRoot_neg_exp (r := 4) (by norm_num)
  have h3 : -((wittenRoot 4 : ℂˣ) : ℂ) ^ 3 = cexp (3 * Real.pi * I / 8) := by
    rw [wittenRoot, Units.val_mk0, Odd.neg_pow (by decide), neg_neg, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hb : Real.sqrt (2 / (4 : ℕ)) * Real.sin (Real.pi / (4 : ℕ)) = 1 / 2 := by
    rw [Nat.cast_ofNat, Real.sin_pi_div_four, show (2 : ℝ) / 4 = (Real.sqrt 2)⁻¹ ^ 2 by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num,
      Real.sqrt_sq (by positivity)]
    field_simp
  rw [hb, colouredStabilizer_four_of_odd _ hA odd_one,
    colouredStabilizer_four_of_odd _ hA (by norm_num : Odd (-1 : ℤ)), h3,
    show -(3 * (Real.pi : ℂ) * I * (((4 : ℕ) : ℂ) - 2) / (4 * (4 : ℕ))) =
      -(3 * Real.pi * I / 8) by push_cast; ring,
    Complex.exp_neg, zpow_one, zpow_neg_one, inv_inv]
  have hE : cexp (3 * Real.pi * I / 8) ≠ 0 := Complex.exp_ne_zero _
  constructor <;> · push_cast; field_simp

end WRT

end
