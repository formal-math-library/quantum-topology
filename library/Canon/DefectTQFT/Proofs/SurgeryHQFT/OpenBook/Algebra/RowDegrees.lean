/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.Row
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Turning

/-!
# The row of the degrees of the sides of the row of triangles

Degrees of the sides of the triangles of the row that multiply round every triangle, agree at
common sides and are one and the labels on the two sides of each slit are the degrees of a row
of a page.

## Main definitions

* `DefectTQFT.BookPage.IsEdgeDegree`: the hypotheses on the degrees.
* `DefectTQFT.BookPage.rimOf`, `DefectTQFT.BookPage.rowOf`: the row.

## Main results

* `DefectTQFT.BookPage.IsEdgeDegree.gap_succ` and the like: the degrees at the sides of a gap.
* `DefectTQFT.BookPage.isRow_rowOf`: it is a row.
-/

noncomputable section

universe w'

namespace DefectTQFT.BookPage

open SurgeryHQFT.OpenBook.Stages
  (Index rowTable rowStage number gapLeft gapRight row rowClockwise turnover)
open SurgeryHQFT.OpenBook.Model (Vertex)

variable {G : Type w'} [Group G] {ι : Type} {n : ℕ} (d : ι → G) (lab : Fin n → ι)
  (D : Index n → Fin 3 → Fin 3 → G)

/-- The corners of a triangle of the row, increasing. -/
def corner (x : Index n) : Fin 3 → Vertex n :=
  (rowTable n (number n x)).1

/-- Degrees of the sides of the row: they multiply round every triangle, agree at common sides
and are one and the labels on the slits. -/
structure IsEdgeDegree : Prop where
  /-- They multiply. -/
  trans : ∀ x, D x 0 2 = D x 0 1 * D x 1 2
  /-- A common side has one degree. -/
  congr : ∀ x x' a b a' b', corner x a = corner x' a' → corner x b = corner x' b' →
    (∀ j, s(corner x a, corner x b) ≠ s(Vertex.leftEnd j, Vertex.rightEnd j)) →
    D x a b = D x' a' b'
  /-- The lower side of a slit has the degree one. -/
  lower : ∀ k, D (.inl (k, false)) 1 2 = 1
  /-- The upper side has the label. -/
  upper : ∀ k, D (.inl (k, true)) 0 1 = d (lab k)

/-- The degrees of the corners of the row. -/
def rimOf : Rim G where
  bv := D (.inr (.inr false)) 0 1
  vw := D (.inr (.inr false)) 1 2
  bw := D (.inr (.inr false)) 0 2
  wt := D (.inr (.inl (0, true))) 1 2
  bg := D (.inr (.inl (Fin.last n, false))) 0 1
  gf := D (.inr (.inr true)) 0 1
  ft := D (.inr (.inr true)) 1 2
  gt := D (.inr (.inr true)) 0 2

/-- A slot of the row with the gap before it. -/
def blockOf (k : Fin n) : Block G ι where
  gap := D (.inr (.inl (k.castSucc, false))) 1 2
  leg := D (.inl (k, false)) 0 1
  top := D (.inl (k, true)) 0 2
  behindTop := D (.inl (k, true)) 1 2
  lab := lab k

/-- The row of the degrees. -/
def rowOf : Row G ι where
  blocks := List.ofFn (blockOf lab D)
  last := D (.inr (.inl (Fin.last n, false))) 1 2

variable {d lab D}

/-- The corners of the two triangles of a slot. -/
theorem corner_slot (k : Fin n) :
    corner (.inl (k, false)) = ![.bottom, .leftEnd k, .rightEnd k] ∧
      corner (.inl (k, true)) = ![.leftEnd k, .rightEnd k, .top] := by
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [corner, rowTable, rowStage, row, rowClockwise, turnover, Equiv.swap_apply_def]

/-- The corners of the two triangles of a gap. -/
theorem corner_gap (g : Fin (n + 1)) :
    corner (.inr (.inl (g, false))) = ![.bottom, gapRight g, gapLeft g] ∧
      corner (.inr (.inl (g, true))) = ![gapRight g, gapLeft g, .top] := by
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [corner, rowTable, rowStage, row, rowClockwise, turnover, Equiv.swap_apply_def]

/-- The corners of the triangles of the two ends of the row. -/
theorem corner_end :
    corner (n := n) (.inr (.inr false)) = ![.bottom, .leftDown, .leftUp] ∧
      corner (n := n) (.inr (.inr true)) = ![.rightDown, .rightUp, .top] := by
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [corner, rowTable, rowStage, row, rowClockwise, turnover, Equiv.swap_apply_def]

/-- The two sides across a gap are no slit. -/
theorem gap_ne_slit (g : Fin (n + 1)) (j : Fin n) :
    s(gapRight g, gapLeft g) ≠ s(Vertex.leftEnd j, Vertex.rightEnd j) := by
  intro e
  rcases Sym2.eq_iff.1 e with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
  · simp only [gapRight] at h₁
    simp only [gapLeft] at h₂
    split_ifs at h₁ h₂
    have h₅ : g.val = j.val := congrArg Fin.val (Vertex.leftEnd.inj h₁)
    have h₆ := congrArg Fin.val (Vertex.rightEnd.inj h₂)
    have h₇ : g.val ≠ 0 := fun e₀ => ‹¬g = 0› (Fin.ext e₀)
    rw [Fin.val_pred] at h₆
    omega
  · simp only [gapRight] at h₁
    split_ifs at h₁

namespace IsEdgeDegree

variable (h : IsEdgeDegree d lab D)

include h

/-- The lower triangle of a slot has the degree of the leg on both sides from the bottom. -/
theorem slot_leg (k : Fin n) : D (.inl (k, false)) 0 2 = (blockOf lab D k).leg := by
  rw [h.trans, h.lower, mul_one]
  rfl

/-- The side from the bottom to the back of the first gap is the diagonal of the corner. -/
theorem gap_zero : D (.inr (.inl (0, false))) 0 2 = (rimOf D).bw :=
  h.congr _ _ _ _ _ _ (by simp [corner_gap, corner_end])
    (by simp [corner_gap, corner_end, gapLeft]) (fun j => by simp [corner_gap, gapLeft])

/-- The side from the bottom to the back of a further gap is the leg of the slot before it. -/
theorem gap_succ (k : Fin n) : D (.inr (.inl (k.succ, false))) 0 2 = (blockOf lab D k).leg :=
  (h.congr _ _ _ _ _ _ (by simp [corner_gap, corner_slot])
    (by simp [corner_gap, corner_slot, gapLeft, Fin.succ_ne_zero])
    (fun j => by simp [corner_gap, gapLeft, Fin.succ_ne_zero])).trans (h.slot_leg k)

/-- The side from the bottom to the front of a gap is the leg of the slot after it. -/
theorem gap_leg (k : Fin n) :
    D (.inr (.inl (k.castSucc, false))) 0 1 = (blockOf lab D k).leg :=
  h.congr _ _ _ _ _ _ (by simp [corner_gap, corner_slot])
    (by simp [corner_gap, corner_slot, gapRight]) (fun j => by simp [corner_gap, gapRight])

/-- The two triangles of a gap agree across it. -/
theorem gap_mid (g : Fin (n + 1)) :
    D (.inr (.inl (g, true))) 0 1 = D (.inr (.inl (g, false))) 1 2 :=
  h.congr _ _ _ _ _ _ (by simp [corner_gap]) (by simp [corner_gap])
    (fun j => by simpa [corner_gap] using gap_ne_slit g j)

/-- The side to the top at the back of a further gap is that behind the slot before it. -/
theorem gap_behind (k : Fin n) :
    D (.inr (.inl (k.succ, true))) 1 2 = (blockOf lab D k).behindTop :=
  h.congr _ _ _ _ _ _ (by simp [corner_gap, corner_slot, gapLeft, Fin.succ_ne_zero])
    (by simp [corner_gap, corner_slot])
    (fun j => by simp [corner_gap, gapLeft, Fin.succ_ne_zero])

/-- The side to the top at the front of a gap is that of the slot after it. -/
theorem gap_top (k : Fin n) : D (.inr (.inl (k.castSucc, true))) 0 2 = (blockOf lab D k).top :=
  h.congr _ _ _ _ _ _ (by simp [corner_gap, corner_slot, gapRight])
    (by simp [corner_gap, corner_slot]) (fun j => by simp [corner_gap, gapRight])

/-- The side to the top at the front of the last gap is the diagonal of the corner. -/
theorem gap_last : D (.inr (.inl (Fin.last n, true))) 0 2 = (rimOf D).gt :=
  h.congr _ _ _ _ _ _ (by simp [corner_gap, corner_end, gapRight])
    (by simp [corner_gap, corner_end]) (fun j => by simp [corner_gap, gapRight])

end IsEdgeDegree

/-- **The degrees of the sides of the row are a row.** -/
theorem isRow_rowOf (h : IsEdgeDegree d lab D) : IsRow d (rimOf D) (rowOf lab D) := by
  refine ⟨h.trans _, ?_⟩
  suffices key : ∀ j (hj : j ≤ n), IsRowFrom d (rimOf D) (rowOf lab D).last
      (D (.inr (.inl (⟨j, Nat.lt_succ_of_le hj⟩, false))) 0 2)
      (D (.inr (.inl (⟨j, Nat.lt_succ_of_le hj⟩, true))) 1 2)
      ((List.ofFn (blockOf lab D)).drop j) by
    have := key 0 (Nat.zero_le _)
    rwa [List.drop_zero, show (⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩ : Fin (n + 1)) = 0 from rfl,
      h.gap_zero] at this
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [List.drop_eq_nil_of_le (by simp)]
    refine ⟨h.trans _, ?_, h.trans _⟩
    rw [← h.gap_last, h.trans, h.gap_mid]
    rfl
  | of_succ j hj ih =>
    set k : Fin n := ⟨j, hj⟩
    rw [List.drop_eq_getElem_cons (by simpa using hj), List.getElem_ofFn]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show D (.inr (.inl (k.castSucc, false))) 0 2 = _
      rw [h.trans, h.gap_leg]
      rfl
    · show _ = _ * D (.inr (.inl (k.castSucc, true))) 1 2
      rw [← h.gap_top, h.trans, h.gap_mid]
      rfl
    · show D _ 0 2 = _
      rw [h.trans, h.upper]
      rfl
    · rw [show (⟨j + 1, Nat.succ_lt_succ hj⟩ : Fin (n + 1)) = k.succ from rfl, h.gap_succ,
        h.gap_behind] at ih
      exact ih

end DefectTQFT.BookPage

end
