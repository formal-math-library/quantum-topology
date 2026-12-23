/-
Bands between two edges of one face, by iterates of the turn.
-/
import Canon.Bridge.Proofs.BarNatan.SaddleBandCircles

/-!
# Bands inside a face

Two edges of a link diagram lie in one face if iterates of the turn carry one to the other.  Then
a band can join them.

## Main results

* `FarFloer.HaydenSundberg.canBand_of_iterate_right`
-/

open Canon (LinkDiagram)

namespace FarFloer.HaydenSundberg

/-- The image of a point under the iterates of a map lies in its closure under the map. -/
theorem mem_closureUnder_of_iterate {α : Type*} [Fintype α] [DecidableEq α] {f : α → α} {x y : α}
    (j : ℕ) (hj : j ≤ Fintype.card α) (h : f^[j] x = y) : y ∈ Canon.closureUnder f id x := by
  subst h
  have key : ∀ k, j ≤ k →
      f^[j] x ∈ (fun S : Finset α => S ∪ S.image f ∪ S.image id)^[k] {x} := by
    induction j with
    | zero =>
      intro k _
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (ih (Nat.zero_le k)))
    | succ j ih =>
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem f (ih (by omega) k (by omega))))
  exact key _ hj

/-- Iterates of the turn carry the other end of one edge to that of the other. -/
theorem canBand_of_iterate_right {D : LinkDiagram} {x u : Fin D.numCrossings × Fin 4} (j : ℕ)
    (hj : j ≤ D.numCrossings * 4)
    (h : decide ((fun y => D.turn (D.edge y))^[j] (D.edge x) = D.edge u) = true) : D.CanBand x u :=
  fun _ => Or.inr (mem_closureUnder_of_iterate j (by simpa using hj) (of_decide_eq_true h))

end FarFloer.HaydenSundberg
