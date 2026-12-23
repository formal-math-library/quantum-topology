/-
The Hodge classes of a vertex of torus localisation in genus zero and one.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.LowGenus
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Vanishing

/-!
# Vertices of genus zero and one

In genus zero the Hodge bundle vanishes, and in genus one the square of `λ_1` does.  So the
integrals over these vertices are numbers of Witten and Kontsevich, and in genus one numbers for a
single `λ_1`.

## Main results

* `GromovWitten.hodgeIntegral_zero_prod_dual`: genus zero.
* `GromovWitten.hodgeIntegral_one_prod_dual`: genus one.
-/

open Finset MvPolynomial

noncomputable section

namespace GromovWitten

variable {R : Type*} [CommRing R] [Algebra ℚ R] (d : Multiset ℕ)

/-- In genus zero a product of classes `Λ^∨` integrates as `1`. -/
theorem hodgeIntegral_zero_prod_dual {ι : Type*} (s : Finset ι) (w : ι → R) :
    hodgeIntegral 0 d (∏ i ∈ s, dualHodgePolynomial 0 (w i)) = algebraMap ℚ R (psiNumber 0 d) := by
  have h : ∏ i ∈ s, dualHodgePolynomial 0 (w i) = X 0 ^ s.card := by simp [dualHodgePolynomial]
  rw [h, ← psiIntegral_eq_psiNumber, ← hodgeIntegral_one]
  generalize s.card = n
  induction n with
  | zero => rw [pow_zero]
  | succ n ih => rw [pow_succ', hodgeIntegral_X_zero_mul, ih]

/-- The class `λ_1` is the first Chern character. -/
theorem hodgeIntegral_X_one (g : ℕ) :
    hodgeIntegral g d (X 1 : MvPolynomial ℕ R) = algebraMap ℚ R (hodgeCharNumber g {0} d) := by
  have h : MvPolynomial.map (algebraMap ℚ R) (chernClassPolynomial 1) = X 0 * 1 := by
    simp [chernClassPolynomial]
  rw [hodgeIntegral_X_eq_hodgeNumber, hodgeNumber_eq_evalMonomials, eval₂_X, h,
    evalMonomials_X_mul, evalMonomials_one]
  rfl

/-- In genus one the square of `λ_1` integrates to zero. -/
theorem hodgeIntegral_one_X_one_mul_X_one_mul (P : MvPolynomial ℕ R) :
    hodgeIntegral 1 d (X 1 * (X 1 * P)) = 0 := by
  have h := hodgeNumber_sum_neg_one_pow_mul 1 d two_ne_zero P
  have e : (∑ a ∈ range (2 + 1), (-1) ^ a * (X a * X (2 - a))) * P =
      X 2 * (X 0 * P + X 0 * P) + C (-1) * (X 1 * (X 1 * P)) := by
    simp [sum_range_succ]
    ring
  rw [← hasHodgeNumbers_one.hodgeIntegral_eq le_rfl, e, hodgeIntegral_add,
    hodgeIntegral_X_mul_eq_zero one_lt_two, hodgeIntegral_C_mul, zero_add, neg_one_mul,
    neg_eq_zero] at h
  exact h

/-- In genus one a product of three classes `Λ^∨` is linear in `λ_1`. -/
theorem hodgeIntegral_one_prod_dual (w : Fin 3 → R) :
    hodgeIntegral 1 d (∏ i, dualHodgePolynomial 1 (w i)) =
      w 0 * w 1 * w 2 * algebraMap ℚ R (psiNumber 1 d) -
        (w 0 * w 1 + w 1 * w 2 + w 2 * w 0) * algebraMap ℚ R (hodgeCharNumber 1 {0} d) := by
  have h : ∏ i, dualHodgePolynomial 1 (w i) = C (w 0 * w 1 * w 2) * (X 0 * (X 0 * (X 0 * 1))) +
      C (-(w 0 * w 1 + w 1 * w 2 + w 2 * w 0)) * (X 0 * (X 0 * X 1)) +
      C (w 0 + w 1 + w 2) * (X 1 * (X 1 * X 0)) + C (-1) * (X 1 * (X 1 * X 1)) := by
    simp [Fin.prod_univ_three, dualHodgePolynomial, sum_range_succ]
    ring
  rw [h]
  simp only [hodgeIntegral_add, hodgeIntegral_C_mul, hodgeIntegral_one_X_one_mul_X_one_mul,
    hodgeIntegral_X_zero_mul, hodgeIntegral_X_one, hodgeIntegral_one, psiIntegral_eq_psiNumber]
  ring

end GromovWitten
