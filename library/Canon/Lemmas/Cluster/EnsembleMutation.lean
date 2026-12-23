import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# The monomial map of an exchange matrix and mutations

Let `N` be a matrix of integers indexed by a finite set `I`, with `N k k = 0` for an index `k`,
and let `a` be a family of non-zero elements of a field. The monomials `x_i = ∏_j a_j ^ N i j`
change in a simple way when `a_k` is replaced by
`(∏_{N k j > 0} a_j ^ N k j + ∏_{N k j < 0} a_j ^ (-N k j)) / a_k` and `N` by its mutation in the
direction `k`: this is the computation behind the compatibility of the cluster ensemble map with
mutations (Fock and Goncharov, Cluster ensembles, quantization and the dilogarithm,
Proposition 2.2).
-/

namespace Cluster

/-- A monomial with integer exponents in non-zero elements of a field is the quotient of the
monomial of the positive exponents by the monomial of the negative ones. -/
theorem prod_zpow_eq_div {F : Type*} [Field F] {I : Type*} [Fintype I] (a : I → F)
    (ha : ∀ j, a j ≠ 0) (v : I → ℤ) :
    ∏ j, a j ^ v j = (∏ j, a j ^ (v j).toNat) / ∏ j, a j ^ (-v j).toNat := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (ha j), Int.toNat_sub_toNat_neg]

/-- The term `|x| * y` that a mutation adds to an exchange matrix when `x * y > 0` is `x` times
the positive part of `y` when `x > 0`, and `x` times the negative part of `y` otherwise. -/
theorem ite_abs_mul_eq_mul_toNat (x y : ℤ) :
    (if 0 < x * y then |x| * y else 0) =
      x * ((if 0 < x then y.toNat else (-y).toNat : ℕ) : ℤ) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [if_neg (not_lt.2 hx.le), abs_of_neg hx]
    by_cases hy : y < 0
    · rw [if_pos (mul_pos_of_neg_of_neg hx hy), Int.toNat_of_nonneg (by omega)]
      ring
    · rw [if_neg (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hx.le (not_lt.1 hy))),
        Int.toNat_of_nonpos (by omega)]
      simp
  · subst hx
    simp
  · rw [if_pos hx, abs_of_pos hx]
    by_cases hy : 0 < y
    · rw [if_pos (mul_pos hx hy), Int.toNat_of_nonneg hy.le]
    · rw [if_neg (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hx.le (not_lt.1 hy))),
        Int.toNat_of_nonpos (not_lt.1 hy)]
      simp

/-- Let `N` be a matrix of integers with `N k k = 0` and `a` a family of non-zero elements of a
field, with monomials `x_i = ∏_j a_j ^ N i j`. Replace `a_k` by `(A⁺ + A⁻) / a_k`, where
`A⁺ = ∏_{N k j > 0} a_j ^ N k j` and `A⁻ = ∏_{N k j < 0} a_j ^ (-N k j)` and `A⁺ + A⁻ ≠ 0`, and
replace `N` by the matrix `N'` with `N' i j = -N i j` when `k` is `i` or `j`, and otherwise
`N' i j = N i j + |N i k| * N k j` when `N i k * N k j > 0` and `N' i j = N i j` when not. Then
the new monomials are `x_k⁻¹` for the index `k` and `x_i (1 + x_k ^ (-sgn N i k)) ^ (-N i k)`
for `i ≠ k`. -/
theorem prod_update_zpow_mutation {F : Type*} [Field F] {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → I → ℤ) (k : I) (hkk : N k k = 0) (a : I → F) (ha : ∀ j, a j ≠ 0)
    (hPM : ∏ j, a j ^ (N k j).toNat + ∏ j, a j ^ (-N k j).toNat ≠ 0) (i : I) :
    ∏ j, Function.update a k
        ((∏ j, a j ^ (N k j).toNat + ∏ j, a j ^ (-N k j).toNat) / a k) j ^
          (if i = k ∨ j = k then -N i j
            else if 0 < N i k * N k j then N i j + |N i k| * N k j else N i j) =
      if i = k then (∏ j, a j ^ N k j)⁻¹
      else (∏ j, a j ^ N i j) * (1 + (∏ j, a j ^ N k j) ^ (-Int.sign (N i k))) ^ (-N i k) := by
  set P := ∏ j, a j ^ (N k j).toNat with hP
  set M := ∏ j, a j ^ (-N k j).toNat with hM
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (ha j)
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (ha j)
  have hxk : ∏ j, a j ^ N k j = P / M := prod_zpow_eq_div a ha (N k)
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp [hkk]
    · rw [Function.update_of_ne hj, if_pos (Or.inl rfl), zpow_neg]
  · rw [if_neg hik]
    have hfac : ∀ j, Function.update a k ((P + M) / a k) j ^
          (if i = k ∨ j = k then -N i j
            else if 0 < N i k * N k j then N i j + |N i k| * N k j else N i j) =
        a j ^ N i j *
            a j ^ (N i k * ((if 0 < N i k then (N k j).toNat else (-N k j).toNat : ℕ) : ℤ)) *
          (if j = k then (P + M) ^ (-N i k) else 1) := by
      intro j
      by_cases hj : j = k
      · subst hj
        rw [Function.update_self, if_pos rfl, if_pos (Or.inr rfl), hkk]
        have h0 : ((if 0 < N i j then (0 : ℤ).toNat else (-(0 : ℤ)).toNat : ℕ) : ℤ) = 0 := by
          simp
        rw [h0, mul_zero, zpow_zero, mul_one, div_zpow, zpow_neg, zpow_neg, div_eq_mul_inv,
          inv_inv, mul_comm]
      · rw [Function.update_of_ne hj, if_neg hj, mul_one, if_neg (by tauto),
          ← ite_abs_mul_eq_mul_toNat, ← zpow_add₀ (ha j)]
        split_ifs <;> simp
    simp only [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k,
      if_pos (Finset.mem_univ k), mul_assoc]
    congr 1
    have hQ : ∏ j, a j ^
          (N i k * ((if 0 < N i k then (N k j).toNat else (-N k j).toNat : ℕ) : ℤ)) =
        (if 0 < N i k then P else M) ^ N i k := by
      have h1 : (if 0 < N i k then P else M) =
          ∏ j, a j ^ (if 0 < N i k then (N k j).toNat else (-N k j).toNat) := by
        split_ifs <;> rfl
      rw [h1, ← Finset.prod_zpow]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_comm, zpow_mul, zpow_natCast]
    rw [hQ, hxk]
    rcases lt_trichotomy (N i k) 0 with h | h | h
    · rw [if_neg (not_lt.2 h.le), Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one,
        show 1 + P / M = (P + M) / M by rw [add_div, div_self hM0, add_comm], div_zpow, zpow_neg,
        zpow_neg, div_eq_mul_inv, inv_inv, mul_comm]
    · rw [h]
      simp
    · rw [if_pos h, Int.sign_eq_one_of_pos h, zpow_neg_one, inv_div,
        show 1 + M / P = (P + M) / P by rw [add_div, div_self hP0], div_zpow, zpow_neg,
        zpow_neg, div_eq_mul_inv, inv_inv, mul_comm]

end Cluster
