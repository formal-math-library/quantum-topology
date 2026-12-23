/-
The values at equal parameters of the genus two knot operators that determine them.
-/
import Canon.Lemmas.DAHA.GenusTwo.QSerre

/-!
# The operators of the `A` curves at `t = q` on the four first monomials

At `q^{1/4} = t^{1/4} = A` the operator of `A_k` sends `1` to `A² + A⁻²`, each of the two `y`'s
whose pairs contain `k` to `A⁴ + A⁻⁴` times itself, and their product `y y'` to
`(A⁶ + A⁻⁶) y y' - (A² - A⁻²)² y_k`: the values of minus a meridian on the empty skein, on a
core and on two cores of the handlebody of genus two.

* `GenusTwoDAHA.knotOperator_A_one`, `GenusTwoDAHA.knotOperator_A_y`,
  `GenusTwoDAHA.knotOperator_A_y_y`.
-/

noncomputable section

namespace GenusTwoDAHA

variable {K : Type*} [Field K]

/-- The squares of the variables are not `1`. -/
theorem X_sq_sub_one_ne_zero (k : Fin 3) : (X k : RatFun K) ^ 2 - 1 ≠ 0 := by
  rw [X, ← map_pow, ← map_one (algebraMap (MvPolynomial (Fin 3) K) (RatFun K)), ← map_sub,
    map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFun K))]
  intro h
  simpa using congrArg (MvPolynomial.eval (0 : Fin 3 → K)) h

/-- At equal parameters the operator of `A_k` sends `1` to `A² + A⁻²`. -/
theorem knotOperator_A_one (A : Kˣ) (k : Fin 3) :
    knotOperator A A (.A k) (1 : RatFun K) =
      algebraMap K _ ((A : K) ^ 2 + ((A : K) ^ 2)⁻¹) := by
  have h₀ := X_ne_zero (K := K) k
  have h₁ := X_ne_zero (K := K) (k + 1)
  have h₂ := X_ne_zero (K := K) (k + 2)
  have g₁ := X_sq_sub_one_ne_zero (K := K) (k + 1)
  have g₂ := X_sq_sub_one_ne_zero (K := K) (k + 2)
  have hA : algebraMap K (RatFun K) (A : K) ≠ 0 :=
    (map_ne_zero (algebraMap K (RatFun K))).2 A.ne_zero
  rw [knotOperator_A_apply]
  simp only [Finset.sum_pair (show (1 : ℤ) ≠ -1 by decide), map_one, mul_one, shiftCoefficient,
    zpow_one, zpow_neg, map_add, map_inv₀, map_pow]
  push_cast
  field_simp
  ring

/-- At equal parameters the operator of `A_k` sends each `y` whose pair contains `k` to
`A⁴ + A⁻⁴` times itself. -/
theorem knotOperator_A_y (A : Kˣ) (k i : Fin 3) (hi : i ≠ k) :
    knotOperator A A (.A k) (X i + (X i)⁻¹ : RatFun K) =
      algebraMap K _ ((A : K) ^ 4 + ((A : K) ^ 4)⁻¹) * (X i + (X i)⁻¹) := by
  have h₀ := X_ne_zero (K := K) k
  have h₁ := X_ne_zero (K := K) (k + 1)
  have h₂ := X_ne_zero (K := K) (k + 2)
  have g₁ := X_sq_sub_one_ne_zero (K := K) (k + 1)
  have g₂ := X_sq_sub_one_ne_zero (K := K) (k + 2)
  have hA : algebraMap K (RatFun K) (A : K) ≠ 0 :=
    (map_ne_zero (algebraMap K (RatFun K))).2 A.ne_zero
  obtain rfl | rfl : i = k + 1 ∨ i = k + 2 := by revert hi; fin_cases k <;> fin_cases i <;> simp
  all_goals
    rw [knotOperator_A_apply]
    simp only [Finset.sum_pair (show (1 : ℤ) ≠ -1 by decide), shiftCoefficient, map_add, map_inv₀,
      qShift_X, (shiftExponent_other k _ _).1, (shiftExponent_other k _ _).2, zpow_one, zpow_neg,
      map_pow, Units.val_pow_eq_pow_val]
    push_cast
    field_simp
    ring

/-- At equal parameters the operator of `A_k` sends the product of the two `y`'s whose pairs
contain `k` to the value of a meridian round two cores. -/
theorem knotOperator_A_y_y (A : Kˣ) (k : Fin 3) :
    knotOperator A A (.A k)
        ((X (k + 1) + (X (k + 1))⁻¹) * (X (k + 2) + (X (k + 2))⁻¹) : RatFun K) =
      algebraMap K _ ((A : K) ^ 6 + ((A : K) ^ 6)⁻¹) *
          ((X (k + 1) + (X (k + 1))⁻¹) * (X (k + 2) + (X (k + 2))⁻¹))
        - algebraMap K _ (((A : K) ^ 2 - ((A : K) ^ 2)⁻¹) ^ 2) * (X k + (X k)⁻¹) := by
  have h₀ := X_ne_zero (K := K) k
  have h₁ := X_ne_zero (K := K) (k + 1)
  have h₂ := X_ne_zero (K := K) (k + 2)
  have g₁ := X_sq_sub_one_ne_zero (K := K) (k + 1)
  have g₂ := X_sq_sub_one_ne_zero (K := K) (k + 2)
  have hA : algebraMap K (RatFun K) (A : K) ≠ 0 :=
    (map_ne_zero (algebraMap K (RatFun K))).2 A.ne_zero
  rw [knotOperator_A_apply]
  simp only [Finset.sum_pair (show (1 : ℤ) ≠ -1 by decide), shiftCoefficient, map_mul, map_add,
    map_sub, map_inv₀, qShift_X, (shiftExponent_other k _ _).1, (shiftExponent_other k _ _).2,
    zpow_one, zpow_neg, map_pow, Units.val_pow_eq_pow_val]
  push_cast
  field_simp
  ring

end GenusTwoDAHA
