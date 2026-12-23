import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Cauchy matrices

The rank of a sum of matrices and of a product of a column and a row, and the invertibility of the
matrix with entries `y_j / (x_i - y_j)`. For `y_j = t x_j` this is the Lax matrix of the
trigonometric Ruijsenaars–Schneider system.

## Main results

* `ComplementaryLemmas.rank_add_le`: the rank of a sum is at most the sum of the ranks.
* `ComplementaryLemmas.rank_vecMulVec`: a column times a row has rank one.
* `ComplementaryLemmas.isUnit_cauchy`: the matrix with entries `y_j / (x_i - y_j)` is invertible.
-/

open Polynomial Matrix

namespace ComplementaryLemmas

variable {n k : Type*} [Fintype n] [Field k]

/-- The rank of a sum of matrices is at most the sum of their ranks. -/
theorem rank_add_le {m : Type*} [Fintype m] (A B : Matrix m n k) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The product of a column and a row, neither of them zero, has rank one. -/
theorem rank_vecMulVec {m : Type*} [Fintype m] {w : m → k} {v : n → k} (hw : w ≠ 0) (hv : v ≠ 0) :
    (vecMulVec w v).rank = 1 := by
  refine le_antisymm (rank_vecMulVec_le _ _) (Nat.one_le_iff_ne_zero.2 fun h => ?_)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  classical
  have h0 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h)
  have h1 := congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) i
  rw [mulVecLin_apply, mulVec_single_one, col_apply, vecMulVec_apply] at h1
  exact mul_ne_zero hi hj h1

variable [DecidableEq n]

/-- The matrix with entries `y_j / (x_i - y_j)` is invertible when the `x_i` are distinct, the `y_j`
are distinct and not zero, and no `x_i` is a `y_j`. -/
theorem isUnit_cauchy {x y : n → k} (hx : Function.Injective x) (hy : Function.Injective y)
    (hy0 : ∀ j, y j ≠ 0) (hxy : ∀ i j, x i ≠ y j) :
    IsUnit (Matrix.of fun i j => y j / (x i - y j)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun c hc => ?_
  let P : k[X] := ∑ j, C (y j * c j) * ∏ l ∈ Finset.univ.erase j, (X - C (y l))
  have hdeg : P.degree < (Finset.univ : Finset n).card := by
    refine mem_degreeLT.1 (Submodule.sum_mem _ fun j _ => mem_degreeLT.2 ?_)
    refine ((degree_mul_le _ _).trans (add_le_add_left degree_C_le _)).trans_lt ?_
    rw [zero_add, degree_prod_of_monic _ _ fun l _ => monic_X_sub_C _]
    simp only [degree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_erase_lt_of_mem (Finset.mem_univ j)
  have hP : P = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ (v := x) hx.injOn hdeg
      fun i _ => ?_
    have h := congrFun hc i
    simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, Pi.zero_apply] at h
    have h' : P.eval (x i) = (∏ l, (x i - y l)) * ∑ j, y j / (x i - y j) * c j := by
      simp only [P, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := sub_ne_zero.2 (hxy i j)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      field_simp
    rw [h', h, mul_zero]
  funext j
  have h := congrArg (eval (y j)) hP
  simp only [P, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_zero] at h
  rw [Finset.sum_eq_single j, mul_eq_zero, mul_eq_zero, Finset.prod_eq_zero_iff] at h
  · obtain (h | h) | ⟨l, hl, h⟩ := h
    · exact absurd h (hy0 j)
    · exact h
    · exact absurd (hy (sub_eq_zero.1 h)).symm (Finset.ne_of_mem_erase hl)
  · intro l _ hl
    rw [Finset.prod_eq_zero (i := j) (Finset.mem_erase.2 ⟨hl.symm, Finset.mem_univ _⟩)
      (sub_self _), mul_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

end ComplementaryLemmas
