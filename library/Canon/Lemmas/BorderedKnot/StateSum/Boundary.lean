/-
The weights of the states that occupy an outer interval.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Climb

/-!
# The outer intervals

A state of a line that occupies the interval left of all strands or the one right of them has
weight zero, as the line above all pieces has only the interval that is outer on both sides.

## Main results

* `BorderedKnot.StateSum.weights_eq_zero_of_outer`: the vanishing.
-/

namespace BorderedKnot.StateSum

open Finset Diagram Diagram.Sliced

variable {R : Type*} [CommRing R] {w : List (List Elementary)} {o : List (List Bool)}

/-- **States with an outer interval have weight zero.** -/
theorem weights_eq_zero_of_outer (hw : IsSliced w 0 0)
    (hrow : ∀ s ∈ w, s.countP (fun e => e ≠ Elementary.id) = 1) (ho : IsOrientation w o)
    (u : Rˣ) (c : ℕ → Bool) (j : ℕ) (hj : j ≤ w.length) {x : Finset ℕ}
    (hx : 0 ∈ x ∨ simpleEnds (layer w j) true ∈ x) : weights u w o ∅ c j x = 0 := by
  induction j generalizing x with
  | zero =>
    rw [weights]
    simp only [ite_eq_right_iff]
    rintro rfl
    simp at hx
  | succ j ih =>
    obtain ⟨q, h⟩ := RowShape.exists hw hrow ho (show j < w.length by omega)
    have hG : ∀ y, (0 ∈ y ∨ simpleEnds (layer w j) true ∈ y) → weights u w o ∅ c j y = 0 :=
      fun y hy => ih (by omega) hy
    rw [h.bottom] at hx
    rw [h.top] at hG
    have hne := h.ne_id
    rw [weights]
    set p := turnAt (layer w j) with hp
    set G := weights u w o ∅ c j
    cases he : turnPiece (layer w j) <;>
      simp [he, pieceOp, Elementary.ends] at hne hx hG ⊢
    case crossPos | crossNeg =>
      have hmove : ∀ a, G (insert a (x.erase (p + 1))) = 0 := fun a => hG _ <| by
        rcases hx with hx | hx
        · exact Or.inl (mem_insert_of_mem (mem_erase.2 ⟨by omega, hx⟩))
        · exact Or.inr (mem_insert_of_mem (mem_erase.2 ⟨by omega, hx⟩))
      have hsame : G x = 0 := hG _ hx
      simp [crossingOp, hsame, hmove]
    case max =>
      rw [maxOp]
      split_ifs with hc
      · refine hG _ ?_
        rcases hx with hx | hx
        · exact Or.inl (mem_image.2 ⟨0, mem_erase.2 ⟨by omega, hx⟩, by simp [drop]⟩)
        · refine Or.inr (mem_image.2 ⟨_, mem_erase.2 ⟨by omega, hx⟩, ?_⟩)
          rw [drop, if_neg (by omega)]
          omega
      · rfl
    case min =>
      rw [minOp]
      split_ifs with hc
      · refine hG _ ?_
        rcases hx with hx | hx
        · rcases Nat.eq_zero_or_pos p with hp0 | hp0
          · exact Or.inl (by rw [hp0]; exact mem_insert_self _ _)
          · refine Or.inl (mem_insert_of_mem (mem_insert_of_mem
              (mem_image.2 ⟨0, mem_erase.2 ⟨by omega, hx⟩, ?_⟩)))
            rw [skip, if_pos hp0]
        · by_cases hq : q = 0
          · exact Or.inr (mem_insert_of_mem (by rw [hq]; exact mem_insert_self _ _))
          · refine Or.inr (mem_insert_of_mem (mem_insert_of_mem
              (mem_image.2 ⟨_, mem_erase.2 ⟨by omega, hx⟩, ?_⟩)))
            rw [skip, if_neg (by omega)]
            omega
      · have key : ∀ a, G (insert a (x.image (skip p))) = 0 := fun a => hG _ <| by
          rcases hx with hx | hx
          · refine Or.inl (mem_insert_of_mem (mem_image.2 ⟨0, hx, ?_⟩))
            rw [skip, if_pos (Nat.pos_of_ne_zero fun h0 => hc (by rwa [h0]))]
          · refine Or.inr (mem_insert_of_mem (mem_image.2 ⟨_, hx, ?_⟩))
            rw [skip, if_neg (by omega)]
            omega
        simp [key]

end BorderedKnot.StateSum
