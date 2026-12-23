/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.PageCrossing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.RowWindow

/-!
# The loops of a crossing in the row of the degrees

In the row of the degrees of the sides the loops of the crossing of two neighbouring slots are
those of the tetrahedra of that crossing, and so for the crossing run backwards.

## Main results

* `DefectTQFT.BookPage.IsEdgeDegree.rowDims_rowOf`.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

open SurgeryHQFT.OpenBook.Stages (Index)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {n : ℕ} {d : ι → G}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C} {c : ∀ g, (S.grading.component g).FullSubcategory}
  {lab : Fin n → ι} {D : Index n → Fin 3 → Fin 3 → G}
  (h : IsEdgeDegree d lab D)

include h

/-- The sides behind the first gap of the remaining slots. -/
theorem IsEdgeDegree.next_eq (g : Fin (n + 1)) :
    nextGap (rowOf lab D).last ((List.ofFn (blockOf lab D)).drop g) =
        D (.inr (.inl (g, false))) 1 2 ∧
      nextLeg (rimOf D) ((List.ofFn (blockOf lab D)).drop g) =
        D (.inr (.inl (g, false))) 0 1 ∧
      nextTop (rimOf D) ((List.ofFn (blockOf lab D)).drop g) =
        D (.inr (.inl (g, true))) 0 2 := by
  induction g using Fin.lastCases with
  | last =>
    rw [List.drop_eq_nil_of_le (by simp)]
    exact ⟨rfl, rfl, h.gap_last.symm⟩
  | cast m =>
    rw [List.drop_eq_getElem_cons (by simp), List.getElem_ofFn]
    exact ⟨rfl, (h.gap_leg m).symm, (h.gap_top m).symm⟩

/-- **The loops of a crossing in the row.** -/
theorem IsEdgeDegree.rowDims_rowOf (i : Fin (n - 1)) :
    rowDims S c d (rimOf D) i.val (rimOf D).bw (rimOf D).wt (rowOf lab D).last
        (rowOf lab D).blocks = crossDims S c (crossingTetra d lab D i) ∧
      rowDimsBack S c d (rimOf D) i.val (rimOf D).bw (rimOf D).wt (rowOf lab D).last
        (rowOf lab D).blocks = crossDimsBack S c (crossingTetra d lab D i) := by
  have hi := i.isLt
  suffices key : ∀ j (hj : j ≤ i.val),
      rowDims S c d (rimOf D) (i.val - j) (D (.inr (.inl (⟨j, by omega⟩, false))) 0 2)
          (D (.inr (.inl (⟨j, by omega⟩, true))) 1 2) (rowOf lab D).last
          ((List.ofFn (blockOf lab D)).drop j) = crossDims S c (crossingTetra d lab D i) ∧
        rowDimsBack S c d (rimOf D) (i.val - j) (D (.inr (.inl (⟨j, by omega⟩, false))) 0 2)
          (D (.inr (.inl (⟨j, by omega⟩, true))) 1 2) (rowOf lab D).last
          ((List.ofFn (blockOf lab D)).drop j) = crossDimsBack S c (crossingTetra d lab D i) by
    have := key 0 (Nat.zero_le _)
    rwa [Nat.sub_zero, List.drop_zero, show (⟨0, _⟩ : Fin (n + 1)) = 0 from rfl, h.gap_zero]
      at this
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [Nat.sub_self, List.drop_eq_getElem_cons (by simp; omega), List.getElem_ofFn,
      List.drop_eq_getElem_cons (by simp; omega), List.getElem_ofFn]
    obtain ⟨h₁, h₂, h₃⟩ := h.next_eq (slotAfter i).succ
    simp only [rowDims, rowDimsBack, crossingTetra, ← h₁, ← h₂, ← h₃]
    exact ⟨rfl, rfl⟩
  | of_succ j hj ih =>
    rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_ofFn,
      show i.val - j = i.val - (j + 1) + 1 by omega]
    simp only [rowDims, rowDimsBack]
    have hk : (⟨j + 1, by omega⟩ : Fin (n + 1)) = (⟨j, by omega⟩ : Fin n).succ := rfl
    simp only [hk, h.gap_succ, h.gap_behind] at ih
    exact ih

end DefectTQFT.BookPage

end
