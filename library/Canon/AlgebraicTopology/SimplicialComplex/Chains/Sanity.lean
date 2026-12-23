import Canon.AlgebraicTopology.SimplicialComplex.Chains
import Mathlib.Algebra.BigOperators.Fin

open Finset AbstractSimplicialComplex

namespace SimplicialComplexChainsSanity

/-- A basis vector lies in the chains supported on `S` exactly when its index lies in `S`. -/
theorem single_one_mem_supported_iff {α : Type*} (S : Set α) (a : α) :
    Finsupp.single a (1 : ℤ) ∈ Finsupp.supported ℤ ℤ S ↔ a ∈ S := by
  rw [Finsupp.mem_supported, Finsupp.support_single _ one_ne_zero]
  simp only [coe_singleton, Set.singleton_subset_iff]

/-- The boundary of a simplex with `k ≥ 2` vertices omits the `j`-th vertex in ASCENDING order
with sign `(-1)^j`. Catches a sign flip, a dropped sign, or vertices read in descending order.
Catalogue: qt-con-ordered-simplicial-chains-of-a-simplicial-complex. -/
theorem faceBoundary_eq_sum_sort {ι : Type*} [LinearOrder ι] (s : Finset ι) {k : ℕ}
    (h : s.card = k) (hk : 2 ≤ k) :
    faceBoundary s = ∑ j : Fin k, (-1 : ℤ) ^ (j : ℕ) •
      Finsupp.single (s.erase (s.sort[(j : ℕ)]'(by simp only [length_sort, h, Fin.is_lt]))) 1 := by
  subst h
  rw [faceBoundary, if_pos hk]
  simp only [Int.reduceNeg, orderEmbOfFin_apply, Fin.getElem_fin, Finsupp.smul_single,
    Int.zsmul_eq_mul, mul_one]

/-- The ordered boundary of an edge: `∂[a, b] = [b] - [a]` for `a < b`. Catches a sign flip and
the descending vertex order (which gives `[a] - [b]`).
Catalogue: qt-con-ordered-simplicial-chains-of-a-simplicial-complex. -/
theorem faceBoundary_pair {ι : Type*} [LinearOrder ι] {a b : ι} (hab : a < b) :
    faceBoundary ({a, b} : Finset ι) = Finsupp.single {b} 1 - Finsupp.single {a} 1 := by
  have hs : ({a, b} : Finset ι).sort = [a, b] := by
    rw [sort_insert _ (by simpa only [mem_singleton, forall_eq] using hab.le)
      (by simpa only [mem_singleton, ne_eq] using hab.ne), sort_singleton]
  have ha : ({a, b} : Finset ι).erase a = {b} :=
    erase_insert (by simpa only [mem_singleton, ne_eq] using hab.ne)
  have hb : ({a, b} : Finset ι).erase b = {a} := by
    rw [erase_insert_of_ne hab.ne, erase_singleton, insert_empty]
  rw [faceBoundary_eq_sum_sort _ (card_pair hab.ne) le_rfl]
  simp only [Int.reduceNeg, hs, Finsupp.smul_single, Int.zsmul_eq_mul, mul_one,
    Fin.sum_univ_two, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero, ha,
    pow_zero, Nat.mod_succ, List.getElem_cons_succ, hb, pow_one, Finsupp.single_neg,
    sub_eq_add_neg]

/-- `∂[0,1] = [1] - [0]` (Hatcher's sign convention).
Catalogue: qt-con-ordered-simplicial-chains-of-a-simplicial-complex. -/
theorem faceBoundary_edge :
    faceBoundary ({0, 1} : Finset ℕ) = Finsupp.single {1} 1 - Finsupp.single {0} 1 :=
  faceBoundary_pair zero_lt_one

/-- `∂[0,1,2] = [1,2] - [0,2] + [0,1]`. Catches a sign flip and a dropped sign.
Catalogue: qt-con-ordered-simplicial-chains-of-a-simplicial-complex. -/
theorem faceBoundary_triangle :
    faceBoundary ({0, 1, 2} : Finset ℕ) =
      Finsupp.single {1, 2} 1 - Finsupp.single {0, 2} 1 + Finsupp.single {0, 1} 1 := by
  rw [show ({0, 1, 2} : Finset ℕ) = range 3 by decide,
    faceBoundary_eq_sum_sort _ (card_range 3) (by norm_num)]
  have e0 : (range 3).erase 0 = {1, 2} := by decide
  have e1 : (range 3).erase 1 = {0, 2} := by decide
  have e2 : (range 3).erase 2 = {0, 1} := by decide
  simp only [Int.reduceNeg, sort_range, List.getElem_range, Finsupp.smul_single,
    Int.zsmul_eq_mul, mul_one, Fin.sum_univ_three, Fin.isValue, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, e0, pow_zero, Nat.one_mod, e1, pow_one, Finsupp.single_neg, Nat.mod_succ, e2,
    even_two, Even.neg_pow, one_pow, sub_eq_add_neg]

/-- Degenerate case: a vertex has boundary `0`; the complex is not augmented. Catches an augmented
boundary `∂[v] = [∅]`.
Catalogue: qt-con-ordered-simplicial-chains-of-a-simplicial-complex. -/
theorem faceBoundary_vertex : faceBoundary ({0} : Finset ℕ) = 0 := by
  rw [faceBoundary, if_neg (by simp only [card_singleton, Nat.not_ofNat_le_one,
    not_false_eq_true])]

end SimplicialComplexChainsSanity

