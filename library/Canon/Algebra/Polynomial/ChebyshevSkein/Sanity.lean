import Canon.Algebra.Polynomial.ChebyshevSkein
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace ChebyshevSkeinSanity

open Polynomial Polynomial.Chebyshev

/-- First initial value: `T₀ = 2`. -/
theorem skeinT_zero : skeinT 0 = 2 :=
  C_zero ℤ

/-- Second initial value: `T₁ = z`. -/
theorem skeinT_one : skeinT 1 = X :=
  C_one ℤ

/-- The three-term recursion `Tₙ = z Tₙ₋₁ − Tₙ₋₂` holds at every integer index. -/
theorem skeinT_recursion (n : ℤ) : skeinT n = X * skeinT (n - 1) - skeinT (n - 2) :=
  C_eq ℤ n

/-- The initial values and the recursion determine the family: any family of integer polynomials
indexed by `ℤ` with the same two initial values and the same recursion is `skeinT`. -/
theorem eq_skeinT_of_recursion (f : ℤ → ℤ[X]) (h0 : f 0 = 2) (h1 : f 1 = X)
    (hrec : ∀ n : ℤ, f n = X * f (n - 1) - f (n - 2)) (k : ℤ) : f k = skeinT k := by
  induction k using Polynomial.Chebyshev.induct with
  | zero => rw [h0, skeinT_zero]
  | one => rw [h1, skeinT_one]
  | add_two n ih1 ih2 =>
    have h := hrec ((n : ℤ) + 2)
    have h' := skeinT_recursion ((n : ℤ) + 2)
    rw [show (n : ℤ) + 2 - 1 = n + 1 by ring, show (n : ℤ) + 2 - 2 = n by ring] at h h'
    rw [h, h', ih1, ih2]
  | neg_add_one n ih1 ih2 =>
    have h := hrec (-(n : ℤ) + 1)
    have h' := skeinT_recursion (-(n : ℤ) + 1)
    rw [show -(n : ℤ) + 1 - 1 = -n by ring, show -(n : ℤ) + 1 - 2 = -n - 1 by ring] at h h'
    have e : f (-(n : ℤ) - 1) = X * f (-(n : ℤ)) - f (-(n : ℤ) + 1) := by rw [h]; ring
    have e' : skeinT (-(n : ℤ) - 1) = X * skeinT (-(n : ℤ)) - skeinT (-(n : ℤ) + 1) := by
      rw [h']; ring
    rw [e, e', ih1, ih2]

/-- Value: `T₂ = z² − 2`. -/
theorem skeinT_two : skeinT 2 = X ^ 2 - 2 :=
  C_two ℤ

/-- Value: `T₃ = z³ − 3z`. -/
theorem skeinT_three : skeinT 3 = X ^ 3 - 3 * X := by
  have h := skeinT_recursion 3
  rw [show (3 : ℤ) - 1 = 2 by norm_num, show (3 : ℤ) - 2 = 1 by norm_num, skeinT_two,
    skeinT_one] at h
  rw [h]
  ring

/-- Value at a negative index: `T₋₁ = z`. -/
theorem skeinT_neg_one : skeinT (-1) = X :=
  C_neg_one ℤ

/-- The family is even in its index: `T₋ₖ = Tₖ`. -/
theorem skeinT_neg (k : ℤ) : skeinT (-k) = skeinT k :=
  C_neg ℤ k

/-- Numerical value: `T₂(3) = 7`. -/
theorem skeinT_two_eval_three : (skeinT 2).eval 3 = 7 := by
  rw [skeinT_two]
  norm_num

/-- The leading value `T₀ = 2` separates this normalisation from the one with `T₀ = 1`:
`skeinT 0` is not Mathlib's `Polynomial.Chebyshev.T ℤ 0`. -/
theorem skeinT_zero_ne_T_zero : skeinT 0 ≠ Polynomial.Chebyshev.T ℤ 0 := by
  rw [skeinT_zero, Polynomial.Chebyshev.T_zero]
  intro h
  have := congrArg (Polynomial.eval 0) h
  norm_num at this

/-- Comparison with the normalisation `T₀ = 1`, `T₁ = z` of Mathlib's `Polynomial.Chebyshev.T`:
`skeinT n (2z) = 2 Tₙ(z)`. -/
theorem skeinT_comp_two_mul_X (n : ℤ) :
    (skeinT n).comp (2 * X) = 2 * Polynomial.Chebyshev.T ℤ n :=
  C_comp_two_mul_X ℤ n

/-- Evaluation of `skeinT n` at `x + x⁻¹` for a unit `x`, natural index. -/
theorem skeinT_eval_add_inv_nat {R : Type*} [CommRing R] (x : Rˣ) (n : ℕ) :
    (skeinT n).eval₂ (Int.castRingHom R) ((x : R) + ↑x⁻¹) = (x : R) ^ n + (↑x⁻¹ : R) ^ n := by
  have h := dickson_one_one_eval_add_inv (x : R) (↑x⁻¹ : R) x.mul_inv n
  rw [dickson_one_one_eq_chebyshev_C] at h
  rw [← h, eval₂_eq_eval_map]
  congr 1
  rw [Polynomial.Chebyshev.map_C]

/-- The defining property of the normalisation: substituting `z = X + X⁻¹` in the Laurent
polynomial ring `ℤ[X, X⁻¹]` gives `Tₖ(X + X⁻¹) = Xᵏ + X⁻ᵏ` for every integer `k`. -/
theorem skeinT_eval_laurent (k : ℤ) :
    (skeinT k).eval₂ (Int.castRingHom (LaurentPolynomial ℤ))
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) =
      LaurentPolynomial.T k + LaurentPolynomial.T (-k) := by
  have hu : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  have hu' : (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  let u : (LaurentPolynomial ℤ)ˣ := ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), hu, hu'⟩
  have key : ∀ n : ℕ, (skeinT n).eval₂ (Int.castRingHom (LaurentPolynomial ℤ))
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) =
      LaurentPolynomial.T (n : ℤ) + LaurentPolynomial.T (-(n : ℤ)) := by
    intro n
    have h := skeinT_eval_add_inv_nat u n
    have e1 : ((u : LaurentPolynomial ℤ)) = LaurentPolynomial.T 1 := rfl
    have e2 : ((u⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T (-1) :=
      rfl
    rw [e1, e2, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow] at h
    simpa using h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact key n
  · rw [skeinT_neg, neg_neg, add_comm (LaurentPolynomial.T (-(n : ℤ)))]
    exact key n

end ChebyshevSkeinSanity
