import Canon.Algebra.Polynomial.Ring
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace PolynomialRingSanity

open Polynomial

section General

variable (R : Type*) [CommRing R]

/-! ### The elements: finite sums `a₀ + a₁ X + ⋯ + a_k X^k` -/

/-- Every element of `R[X]` is `a₀ + a₁ X + ⋯ + a_k X^k`, where `a_i` is its coefficient of `X^i`
and `k` its degree. -/
theorem eq_sum_range_C_mul_X_pow (g : PolynomialRing R) :
    g = ∑ i ∈ Finset.range (g.natDegree + 1), C (g.coeff i) * X ^ i :=
  g.as_sum_range_C_mul_X_pow

/-- The polynomial `a₀ + a₁ X + ⋯ + a_k X^k` has coefficient `a_n` at `X^n` for `n ≤ k`, and `0`
beyond: the coefficients may be prescribed at will. -/
theorem coeff_sum_range_C_mul_X_pow (a : ℕ → R) (k n : ℕ) :
    (∑ i ∈ Finset.range (k + 1), C (a i) * X ^ i : PolynomialRing R).coeff n =
      if n ≤ k then a n else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (k + 1)) n fun i => a i]
  simp

/-- Two polynomials with the same coefficients are equal. -/
theorem eq_of_coeff_eq (g h : PolynomialRing R) (H : ∀ n, g.coeff n = h.coeff n) : g = h :=
  Polynomial.ext H

/-- Only finitely many coefficients of a polynomial are nonzero. -/
theorem finite_setOf_coeff_ne_zero (g : PolynomialRing R) : {n | g.coeff n ≠ 0}.Finite := by
  refine g.support.finite_toSet.subset fun n hn => ?_
  simpa using hn

/-! ### The operations -/

/-- Sums are taken coefficient by coefficient. -/
theorem coeff_add_eq (g h : PolynomialRing R) (n : ℕ) :
    (g + h).coeff n = g.coeff n + h.coeff n :=
  coeff_add g h n

/-- The coefficient of `X^n` in a product is the sum of `a_j b_l` over the pairs with
`j + l = n`. -/
theorem coeff_mul_eq (g h : PolynomialRing R) (n : ℕ) :
    (g * h).coeff n = ∑ p ∈ Finset.antidiagonal n, g.coeff p.1 * h.coeff p.2 :=
  coeff_mul g h n

/-- Multiplication by the indeterminate shifts the coefficients. -/
theorem coeff_mul_X_eq (g : PolynomialRing R) (n : ℕ) :
    (g * X).coeff (n + 1) = g.coeff n ∧ (g * X).coeff 0 = 0 :=
  ⟨coeff_mul_X g n, by simp⟩

/-! ### Constant polynomials -/

/-- The constant polynomial of `c` has coefficient `c` at `X^0` and `0` elsewhere. -/
theorem coeff_C_eq (c : R) (n : ℕ) :
    (C c : PolynomialRing R).coeff n = if n = 0 then c else 0 :=
  coeff_C

/-- The constant polynomials are the polynomials whose coefficients beyond `X^0` all vanish. -/
theorem mem_range_C_iff (g : PolynomialRing R) :
    g ∈ (C : R →+* PolynomialRing R).range ↔ ∀ n, n ≠ 0 → g.coeff n = 0 := by
  constructor
  · rintro ⟨c, rfl⟩ n hn
    exact coeff_C_of_ne_zero hn
  · intro H
    refine ⟨g.coeff 0, Polynomial.ext fun n => ?_⟩
    rcases n with _ | n
    · simp
    · rw [H _ n.succ_ne_zero]
      exact coeff_C_of_ne_zero n.succ_ne_zero

/-- `R` is a subring of `R[X]`: the constant polynomials form a subring, and `c ↦ C c` maps `R`
isomorphically onto it. -/
theorem C_injective_and_range :
    Function.Injective (C : R →+* PolynomialRing R) ∧
      ∀ c d : R, (C (c + d) : PolynomialRing R) = C c + C d ∧
        (C (c * d) : PolynomialRing R) = C c * C d ∧ (C 1 : PolynomialRing R) = 1 :=
  ⟨C_injective, fun _ _ => ⟨C_add, C_mul, C_1⟩⟩

/-- If `R` is the trivial ring, then so is `R[X]`. -/
theorem subsingleton_polynomialRing [Subsingleton R] : Subsingleton (PolynomialRing R) :=
  inferInstance

/-- If `R` is a subring of `E`, then `R[X]` is a subring of `E[X]`: an injective ring
homomorphism of coefficients induces an injective ring homomorphism of polynomial rings. -/
theorem map_injective_of_injective (E : Type*) [CommRing E] (f : R →+* E)
    (hf : Function.Injective f) :
    Function.Injective (Polynomial.mapRingHom f : PolynomialRing R →+* PolynomialRing E) :=
  Polynomial.map_injective f hf

/-! ### The indeterminate -/

/-- The indeterminate is not a constant polynomial. -/
theorem X_notMem_range_C [Nontrivial R] :
    (X : PolynomialRing R) ∉ (C : R →+* PolynomialRing R).range := by
  rw [mem_range_C_iff]
  intro H
  have := H 1 one_ne_zero
  simp at this

/-- The powers of the indeterminate are pairwise distinct. -/
theorem X_pow_injective [Nontrivial R] :
    Function.Injective fun n : ℕ => (X : PolynomialRing R) ^ n := by
  intro m n h
  have := congrArg (fun g : PolynomialRing R => g.coeff m) h
  simp only [coeff_X_pow, if_true] at this
  by_contra hmn
  rw [if_neg hmn] at this
  exact one_ne_zero this

/-- The indeterminate has no inverse: `R[X]` is not a field. -/
theorem not_isUnit_X [Nontrivial R] : ¬ IsUnit (X : PolynomialRing R) := by
  rintro ⟨u, hu⟩
  have h := congrArg (fun g : PolynomialRing R => g.coeff 0) (hu ▸ u.mul_inv)
  simp only [coeff_X_mul_zero, coeff_one_zero] at h
  exact zero_ne_one h

/-- The universal property: for a commutative `R`-algebra `S` and `s ∈ S` there is exactly one
homomorphism of `R`-algebras `R[X] → S` sending the indeterminate to `s`. -/
theorem existsUnique_algHom (S : Type*) [CommRing S] [Algebra R S] (s : S) :
    ∃! φ : PolynomialRing R →ₐ[R] S, φ X = s :=
  ⟨aeval s, aeval_X s, fun _ hφ => Polynomial.algHom_ext (hφ.trans (aeval_X s).symm)⟩

end General

/-! ### Computed examples -/

/-- Shoup, Example 7.28, over `ℤ`: with `a = 3 + X²`, `b = 1 + 2X − X³`, `c = 5`, `d = 1 + X`,
`e = X` and `f = 4X³` one has `a + b = 4 + 2X + X² − X³`, `a b = 3 + 6X + X² − X³ − X⁵` and
`c d + e f = 5 + 5X + 4X⁴`. -/
theorem example_7_28 :
    ((3 + X ^ 2) + (1 + 2 * X - X ^ 3) : PolynomialRing ℤ) = 4 + 2 * X + X ^ 2 - X ^ 3 ∧
      ((3 + X ^ 2) * (1 + 2 * X - X ^ 3) : PolynomialRing ℤ) =
        3 + 6 * X + X ^ 2 - X ^ 3 - X ^ 5 ∧
      (5 * (1 + X) + X * (4 * X ^ 3) : PolynomialRing ℤ) = 5 + 5 * X + 4 * X ^ 4 :=
  ⟨by ring, by ring, by ring⟩

/-- The coefficient of `X³` in `(3 + X²)(1 + 2X − X³)` is `-3 + 2 = -1`, by the product rule. -/
theorem coeff_three_example_7_28 :
    ((3 + X ^ 2) * (1 + 2 * X - X ^ 3) : PolynomialRing ℤ).coeff 3 = -1 := by
  have h : ((3 + X ^ 2) * (1 + 2 * X - X ^ 3) : PolynomialRing ℤ) =
      C 3 + C 6 * X + X ^ 2 - X ^ 3 - X ^ 5 := by
    simp only [map_ofNat]
    ring
  rw [h]
  simp [coeff_X, coeff_X_pow]

/-- Over `ℤ/2` the coefficients are reduced mod `2`: `(1 + X)² = 1 + X²`, while over `ℤ` the
middle coefficient `2` survives. -/
theorem one_add_X_sq :
    ((1 + X) ^ 2 : PolynomialRing (ZMod 2)) = 1 + X ^ 2 ∧
      ((1 + X) ^ 2 : PolynomialRing ℤ) ≠ 1 + X ^ 2 := by
  constructor
  · have h2 : (2 : PolynomialRing (ZMod 2)) = 0 := by
      rw [← C_ofNat, show (2 : ZMod 2) = 0 from rfl, C_0]
    linear_combination X * h2
  · intro h
    have := congrArg (fun g : PolynomialRing ℤ => g.coeff 1) h
    have e : ((1 + X) ^ 2 : PolynomialRing ℤ) = C 1 + C 2 * X + X ^ 2 := by
      simp only [map_ofNat, map_one]
      ring
    rw [e] at this
    simp [coeff_X, coeff_X_pow, coeff_one] at this

end PolynomialRingSanity
