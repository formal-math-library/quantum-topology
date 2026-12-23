/-
The family `1, C_1, C_2, …` of Chebyshev polynomials: a basis of the polynomial ring whose
products expand with natural-number coefficients.
-/
import Canon.Lemmas.Skein.ThreadedBasis
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Order.Ring.Defs

/-!
# The Chebyshev family `1, C_1, C_2, …` and its products

Let `C_n` be the Chebyshev polynomials with `C_0 = 2`, `C_1 = X`, `C_(n+1) = X * C_n - C_(n-1)`.
The family `x 0 = 1`, `x n = C_n` for `n ≥ 1` is a basis of `R[X]`, and the product-to-sum
formula `C_m * C_k = C_(m+k) + C_(m-k)` expands every product `x i * x j` in this family with
coefficients `0`, `1` or `2`.

## Main results

* `Polynomial.Chebyshev.linearIndependent_one_C`, `Polynomial.Chebyshev.span_one_C`: the family
  is linearly independent and spans `R[X]`.
* `Polynomial.Chebyshev.one_C_mul_one_C`: `C_i * C_j = x (i + j) + c • x (max i j - min i j)`
  for `j ≥ 1`, with `c = 2` when `i = j` and `c = 1` otherwise.
* `Polynomial.Chebyshev.exists_nonneg_one_C_mul_one_C`: over an ordered ring the products have
  nonnegative coefficients.
* `LaurentPolynomial.val_unit_T_zpow`: the `n`-th power of the unit `T 1` of the Laurent
  polynomial ring is `T n`.
-/

namespace Polynomial.Chebyshev

open Polynomial

variable (R : Type*) [CommRing R]

/-- The family `1, C_1, C_2, …` of Chebyshev polynomials is linearly independent. -/
theorem linearIndependent_one_C :
    LinearIndependent R (fun n : ℕ => if n = 0 then (1 : R[X]) else C R n) := by
  obtain ⟨b, hb0, hb⟩ := exists_basis_one_C R
  have h : (fun n : ℕ => if n = 0 then (1 : R[X]) else C R n) = b := by
    funext n
    by_cases hn : n = 0
    · simp [hn, hb0]
    · simp [hn, hb n (Nat.one_le_iff_ne_zero.mpr hn)]
  rw [h]
  exact b.linearIndependent

/-- The family `1, C_1, C_2, …` of Chebyshev polynomials spans the polynomial ring. -/
theorem span_one_C :
    Submodule.span R (Set.range fun n : ℕ => if n = 0 then (1 : R[X]) else C R n) = ⊤ := by
  obtain ⟨b, hb0, hb⟩ := exists_basis_one_C R
  have h : (fun n : ℕ => if n = 0 then (1 : R[X]) else C R n) = b := by
    funext n
    by_cases hn : n = 0
    · simp [hn, hb0]
    · simp [hn, hb n (Nat.one_le_iff_ne_zero.mpr hn)]
  rw [h]
  exact b.span_eq

/-- Product-to-sum in the family `x 0 = 1`, `x n = C_n`: for `j ≥ 1`,
`C_i * C_j = x (i + j) + c • x (max i j - min i j)` with `c = 2` if `i = j` and `c = 1`
otherwise. -/
theorem one_C_mul_one_C (i j : ℕ) (hj : j ≠ 0) :
    (C R i * C R j : R[X]) = (if i + j = 0 then (1 : R[X]) else C R (i + j : ℕ)) +
      (if i = j then (2 : R) else 1) •
        (if max i j - min i j = 0 then (1 : R[X]) else C R (max i j - min i j : ℕ)) := by
  have hij : i + j ≠ 0 := by omega
  rw [if_neg hij, C_mul_C]
  by_cases h : i = j
  · subst h
    simp only [if_true, max_self, min_self, Nat.sub_self, sub_self, C_zero, Nat.cast_add]
    rw [Algebra.smul_def, mul_one]
    exact congrArg _ (map_ofNat (algebraMap R R[X]) 2).symm
  · have hne : max i j - min i j ≠ 0 := by omega
    rw [if_neg h, if_neg hne, one_smul, Nat.cast_add]
    congr 1
    rcases le_total i j with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, Nat.cast_sub hle, ← C_neg]
      congr 1
      ring
    · rw [max_eq_left hle, min_eq_right hle, Nat.cast_sub hle]

/-- Over an ordered commutative ring, every product of two members of the family `1, C_1, C_2, …`
is a combination of members of the family with nonnegative coefficients. -/
theorem exists_nonneg_one_C_mul_one_C [PartialOrder R] [IsOrderedRing R] (i j : ℕ) :
    ∃ m : ℕ →₀ R, (∀ k, 0 ≤ m k) ∧
      (if i = 0 then (1 : R[X]) else C R i) * (if j = 0 then (1 : R[X]) else C R j) =
        m.sum fun k c => c • (if k = 0 then (1 : R[X]) else C R k) := by
  classical
  by_cases hi : i = 0
  · refine ⟨Finsupp.single j 1, fun k => ?_, ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    · rw [if_pos hi, one_mul, Finsupp.sum_single_index (by simp), one_smul]
  by_cases hj : j = 0
  · refine ⟨Finsupp.single i 1, fun k => ?_, ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    · rw [if_pos hj, mul_one, Finsupp.sum_single_index (by simp), one_smul]
  refine ⟨Finsupp.single (i + j) 1 +
    Finsupp.single (max i j - min i j) (if i = j then (2 : R) else 1), fun k => ?_, ?_⟩
  · rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    refine add_nonneg ?_ ?_ <;> split_ifs <;>
      first | exact zero_le_two | exact zero_le_one | exact le_rfl
  · rw [if_neg hi, if_neg hj, one_C_mul_one_C R i j hj,
      Finsupp.sum_add_index' (by simp) (fun a b c => add_smul b c _),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_smul]

end Polynomial.Chebyshev

namespace LaurentPolynomial

open scoped LaurentPolynomial

variable {R : Type*} [Semiring R]

/-- The `n`-th power of the unit `T 1` of the Laurent polynomial ring is the monomial `T n`. -/
theorem val_unit_T_zpow (n : ℤ) :
    (((isUnit_T (R := R) 1).unit ^ n : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) = T n := by
  have key : ∀ k : ℕ, (((isUnit_T (R := R) 1).unit ^ k : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) = T k := by
    intro k
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, mul_one]
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, key]
  · rw [zpow_neg, zpow_natCast]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [key, ← T_add, add_neg_cancel, T_zero]

end LaurentPolynomial
