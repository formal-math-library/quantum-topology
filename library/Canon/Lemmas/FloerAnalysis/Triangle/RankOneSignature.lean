/-
The signature of a negative semidefinite matrix of rank one.
-/
import Canon.LinearAlgebra.Matrix.Inertia
import Mathlib.Tactic

/-!
# The signature of `-v vᵀ`

## Main results

* `FloerAnalysis.RankOneSignature.signature_neg_vecMulVec`: for `v ≠ 0` the signature of `-v vᵀ`
  is `-1`.
-/

namespace FloerAnalysis.RankOneSignature

open Polynomial

/-- The signature of `-v vᵀ` for a non-zero `v` is `-1`. -/
theorem signature_neg_vecMulVec {N : ℕ} {v : Fin N → ℝ} (hv : v ≠ 0) :
    (Matrix.vecMulVec (-v) v).signature = -1 := by
  classical
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => hv (funext fun i => absurd i.2 (by omega))
  set c : ℝ := -v ⬝ᵥ v with hc
  have hc0 : c < 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    rw [hc, neg_dotProduct, neg_lt_zero]
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
  have hp : (Matrix.vecMulVec (-v) v).charpoly = X ^ (N - 1) * (X - C c) := by
    rw [Matrix.charpoly_vecMulVec, Fintype.card_fin, ← hc, smul_eq_C_mul, mul_sub, ← pow_succ,
      Nat.sub_add_cancel hN, mul_comm (C c)]
  unfold Matrix.signature Matrix.posInertia Matrix.negInertia
  rw [hp, roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero c)), roots_pow,
    roots_X, roots_X_sub_C, Multiset.nsmul_singleton, Multiset.filter_add, Multiset.filter_add]
  simp [Multiset.filter_eq_nil.2 fun a ha => (Multiset.eq_of_mem_replicate ha).le.not_gt,
    Multiset.filter_eq_nil.2 fun a ha => (Multiset.eq_of_mem_replicate ha).ge.not_gt, hc0,
    Multiset.filter_singleton, hc0.not_gt]

end FloerAnalysis.RankOneSignature
