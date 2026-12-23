/-
Boxes at three positions in another order.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.BoxMoves

/-!
# Boxes at permuted positions

Modulo weight two the box at three distinct positions taken in another order is the box or its
inverse.

## Main results

* `Canon.BraidGroup.exists_sign_tripleBox_perm_mem`
-/

noncomputable section

namespace Canon.BraidGroup

/-- The box at three distinct positions in the order of a permutation is the box or its inverse
modulo weight two. -/
theorem exists_sign_tripleBox_perm_mem {N : ℕ} {t : Fin 3 → Fin N} (ht : Function.Injective t)
    (π : Equiv.Perm (Fin 3)) :
    ∃ b : Bool, tripleBox (t (π 0)) (t (π 1)) (t (π 2)) *
      (cond b (tripleBox (t 0) (t 1) (t 2)) (tripleBox (t 0) (t 1) (t 2))⁻¹)⁻¹ ∈
        pureSeries N 2 := by
  have key : ∀ π : Equiv.Perm (Fin 3),
      (π 1 = 1 + π 0 ∧ π 2 = 2 + π 0) ∨ (π 1 = 2 + π 0 ∧ π 2 = 1 + π 0) := by decide
  have h₁ := tripleBox_mul_inv_add_mem ht (π 0)
  rcases key π with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
  · exact ⟨true, h₁⟩
  · have hd : ∀ r : Fin 3, r ≠ 1 + r ∧ r ≠ 2 + r ∧ 1 + r ≠ 2 + r := by decide
    have h₂ := tripleBox_mul_tripleBox_swap_mem (ht.ne (hd (π 0)).1) (ht.ne (hd (π 0)).2.1)
      (ht.ne (hd (π 0)).2.2)
    refine ⟨false, ?_⟩
    have h₃ : tripleBox (t 0) (t 1) (t 2) * (tripleBox (t (π 0)) (t (1 + π 0)) (t (2 + π 0)))⁻¹ ∈
        pureSeries N 2 := by simpa [mul_inv_rev] using inv_mem h₁
    have h₄ : tripleBox (t 0) (t 1) (t 2) * tripleBox (t (π 0)) (t (2 + π 0)) (t (1 + π 0)) ∈
        pureSeries N 2 := by simpa [mul_assoc] using mul_mem h₃ h₂
    simpa using (normal_pureSeries N 2).mem_comm h₄

end Canon.BraidGroup

end
