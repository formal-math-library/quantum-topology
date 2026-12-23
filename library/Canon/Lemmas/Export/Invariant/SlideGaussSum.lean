/-
Gauss sums with weights and the congruence of a handle slide.
-/
import Canon.Lemmas.FurtherTheory.Sl2LevelThree.GaussSum
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Gauss sums with weights and handle slides

Let `J ^ 4 = 1` and let `A` be a symmetric integer matrix.  A handle slide of the index `i` over the
index `j` adds a multiple by a sign of the row and the column `j` of `A` to those of `i`.  In the
function `x ↦ J ^ (x A x)` of the vectors `x` modulo `2` this replaces `x` by `x + x i • e j`.  So
the sum of `J ^ (x A x) ∏ k, S k (x k)` does not change as long as the weight `S j` is constant.

## Main statements

* `Export.zpow_quadForm_slide`
* `Export.sum_zpow_mul_prod_slide`
* `Export.sum_mul_prod_eq_of_forall_ne`
-/

open Matrix FurtherTheory.Sl2LevelThree

namespace Export

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {J : K}

/-- **The function `J ^ (x A x)` after a handle slide** of the index `i` over the index `j`. -/
theorem zpow_quadForm_slide (hJ : J ^ 4 = 1) {A : Matrix ι ι ℤ} (hA : A.IsSymm) (i j : ι)
    {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (x : ι → ZMod 2) :
    J ^ ((fun c => ((x c).val : ℤ)) ⬝ᵥ
        (transvection i j t * diagonal (Function.update 1 i s) * A *
          (transvection i j t * diagonal (Function.update 1 i s))ᵀ).mulVec
            fun c => ((x c).val : ℤ)) =
      J ^ ((fun c => (((x + Pi.single j (x i) : ι → ZMod 2) c).val : ℤ)) ⬝ᵥ
        A.mulVec fun c => (((x + Pi.single j (x i) : ι → ZMod 2) c).val : ℤ)) := by
  refine zpow_eq_zpow_of_four_dvd hJ ?_
  set M := transvection i j t * diagonal (Function.update 1 i s) with hM
  set u : ι → ℤ := fun c => ((x c).val : ℤ) with hu
  have hq : u ⬝ᵥ (M * A * Mᵀ).mulVec u = Mᵀ.mulVec u ⬝ᵥ A.mulVec (Mᵀ.mulVec u) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [hq]
  refine four_dvd_quadForm_sub hA fun c => ?_
  have hT : Mᵀ.mulVec u = fun c => Function.update (1 : ι → ℤ) i s c *
      (u c + if c = j then t * u i else 0) := by
    rw [hM, transpose_mul, diagonal_transpose, ← mulVec_mulVec]
    funext c
    rw [mulVec_diagonal]
    congr 1
    rw [transvection, transpose_add, transpose_one, transpose_single, add_mulVec, one_mulVec,
      Pi.add_apply, single_mulVec]
    congr 1
    exact Function.update_apply _ _ _ _
  have hs2 : ((s : ℤ) : ZMod 2) = 1 := by rcases hs with rfl | rfl <;> decide
  have ht2 : ((t : ℤ) : ZMod 2) = 1 := by rcases ht with rfl | rfl <;> decide
  have hd : ((Function.update (1 : ι → ℤ) i s c : ℤ) : ZMod 2) = 1 := by
    rw [Function.update_apply]
    split_ifs
    · exact hs2
    · simp
  rw [hT, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff_dvd_sub,
    Int.cast_mul, hd, one_mul, Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp [hu, ht2]

/-- **The Gauss sum with weights is unchanged by the congruence of a handle slide** of the index `i`
over the index `j`, when the weight of `j` is the same at both residues modulo `2`. -/
theorem sum_zpow_mul_prod_slide (hJ : J ^ 4 = 1) {A : Matrix ι ι ℤ} (hA : A.IsSymm) {i j : ι}
    (hij : i ≠ j) {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (S : ι → ZMod 2 → K)
    (hS : S j 0 = S j 1) :
    ∑ x : ι → ZMod 2, J ^ ((fun c => ((x c).val : ℤ)) ⬝ᵥ
        (transvection i j t * diagonal (Function.update 1 i s) * A *
          (transvection i j t * diagonal (Function.update 1 i s))ᵀ).mulVec
            fun c => ((x c).val : ℤ)) * ∏ k, S k (x k) =
      ∑ x : ι → ZMod 2, J ^ ((fun c => ((x c).val : ℤ)) ⬝ᵥ A.mulVec fun c => ((x c).val : ℤ)) *
        ∏ k, S k (x k) := by
  have hinv : Function.Involutive fun x : ι → ZMod 2 => x + Pi.single j (x i) := fun x => by
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero, add_assoc, ← Pi.single_add, h2,
      Pi.single_zero]
  refine Fintype.sum_bijective _ hinv.bijective _ _ fun x => ?_
  rw [zpow_quadForm_slide hJ hA i j hs ht]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k = j
  · subst hk
    have hc : ∀ a : ZMod 2, S k a = S k 0 := fun a => by
      fin_cases a
      · rfl
      · exact hS.symm
    exact (hc _).trans (hc _).symm
  · rw [Pi.add_apply, Pi.single_eq_of_ne hk, add_zero]

/-- A sum over the vectors modulo `2` with weights that vanish, outside the index `j`, except at the
entries of a vector `y`: the two vectors that agree with `y` outside `j` remain. -/
theorem sum_mul_prod_eq_of_forall_ne (Q : (ι → ZMod 2) → K) {S : ι → ZMod 2 → K} (j : ι)
    (y : ι → ZMod 2) (hS : ∀ k, k ≠ j → ∀ p, p ≠ y k → S k p = 0) :
    ∑ x, Q x * ∏ k, S k (x k) = (∏ k ∈ Finset.univ.erase j, S k (y k)) *
      (Q (Function.update y j 0) * S j 0 + Q (Function.update y j 1) * S j 1) := by
  have hprod : ∀ p, ∏ k, S k (Function.update y j p k) =
      S j p * ∏ k ∈ Finset.univ.erase j, S k (y k) := fun p => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [← Fintype.sum_of_injective (Function.update y j) (Function.update_injective y j)
    (fun p => Q (Function.update y j p) * (S j p * ∏ k ∈ Finset.univ.erase j, S k (y k))) _
    (fun x hx => ?_) fun p => by rw [hprod],
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl,
    Finset.sum_pair (show (0 : ZMod 2) ≠ 1 by decide)]
  · ring
  · obtain ⟨k, hk, hxk⟩ : ∃ k, k ≠ j ∧ x k ≠ y k := by
      by_contra hne
      push Not at hne
      refine hx ⟨x j, funext fun k => ?_⟩
      by_cases hk : k = j
      · rw [hk, Function.update_self]
      · rw [Function.update_of_ne hk, hne k hk]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (hS k hk _ hxk), mul_zero]

end Export
