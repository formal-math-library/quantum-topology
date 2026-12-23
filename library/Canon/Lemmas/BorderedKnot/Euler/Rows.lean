/-
The rows of a marked sliced diagram and the rows of the transfer.
-/
import Canon.BorderedKnot.KauffmanState
import Canon.BorderedKnot.Minimum
import Canon.Lemmas.BorderedKnot.StateSum.Follow

/-!
# The rows of a marked sliced diagram

The piece of a row, its position and the upward points of the lines around it, in the terms of
the transfer of Kauffman's state weights.

## Main results

* `BorderedKnot.pieceKind_eq_turnPiece`, `BorderedKnot.mem_upwardPoints`.
* `BorderedKnot.image_swap_upwardPoints`, `BorderedKnot.maximumPoints_upwardPoints`,
  `BorderedKnot.minimumPoints_upwardPoints`: the upward points below a piece.
* `BorderedKnot.MarkedSlicedDiagram.isRowDiagram`: the diagram is a row diagram.

This file contains auxiliary lemmas only.
-/

namespace BorderedKnot

open Finset Diagram StateSum

/-- The piece of a row and the piece at its turn. -/
theorem pieceKind_eq_turnPiece (s : List Elementary) : pieceKind s = turnPiece s := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    by_cases he : e = Elementary.id
    · subst he
      simpa [pieceKind, turnPiece, turnAt, List.findIdx_cons] using ih
    · simp [pieceKind, turnPiece, turnAt, List.findIdx_cons, he]

/-- The position of a piece is one more than the number of strands on its left. -/
theorem pieceIndex_eq_turnAt (s : List Elementary) : pieceIndex s = turnAt s + 1 := rfl

/-- The upward points of a line with given directions. -/
theorem mem_upwardPoints {l : List Bool} {t : ℕ} :
    t ∈ upwardPoints l ↔ 1 ≤ t ∧ l.getD (t - 1) false = true := by
  simp only [upwardPoints, mem_filter, mem_Icc]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨h₁, h₂⟩ => ⟨⟨h₁, ?_⟩, h₂⟩⟩
  by_contra hne
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h₂
  exact absurd h₂ (by simp)

variable {o : List (List Bool)} {j p : ℕ}

/-- The upward points of a line in terms of the directions of the transfer. -/
theorem mem_upwardPoints_getD {t : ℕ} :
    t ∈ upwardPoints (o.getD j []) ↔ 1 ≤ t ∧ StateSum.dir o j (t - 1) = true :=
  mem_upwardPoints

variable {w : List (List Elementary)} {q : ℕ} {e : Elementary}

/-- The upward points below a crossing. -/
theorem image_swap_upwardPoints (h : RowShape w o j p e q) (hc : e.isCross = true) :
    (upwardPoints (o.getD j [])).image (Equiv.swap (p + 1) (p + 1 + 1)) =
      upwardPoints (o.getD (j + 1) []) := by
  obtain ⟨hl, hr⟩ := h.cross hc
  have het : e.ends true = 2 ∧ e.ends false = 2 := by
    cases e <;> simp_all [Elementary.isCross, Elementary.ends]
  ext t
  rw [mem_upwardPoints_getD, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ha₁, ha₂⟩ := mem_upwardPoints_getD.1 ha
    rcases eq_or_ne a (p + 1) with rfl | h₁
    · rw [Equiv.swap_apply_left]
      exact ⟨by omega, by simpa [hr] using ha₂⟩
    rcases eq_or_ne a (p + 1 + 1) with rfl | h₂
    · rw [Equiv.swap_apply_right]
      exact ⟨by omega, by simpa [hl] using ha₂⟩
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    refine ⟨ha₁, ?_⟩
    rcases Nat.lt_or_ge (a - 1) p with hlt | hge
    · rwa [h.left _ hlt]
    · obtain ⟨i, hi⟩ : ∃ i, a - 1 = p + 2 + i := ⟨a - 1 - (p + 2), by omega⟩
      have := h.right i
      rw [het.1, het.2] at this
      rwa [hi, this, ← hi]
  · rintro ⟨ht₁, ht₂⟩
    refine ⟨Equiv.swap (p + 1) (p + 1 + 1) t, mem_upwardPoints_getD.2 ?_,
      Equiv.swap_apply_self ..⟩
    rcases eq_or_ne t (p + 1) with rfl | h₁
    · rw [Equiv.swap_apply_left]
      exact ⟨by omega, by simpa [hl] using ht₂⟩
    rcases eq_or_ne t (p + 1 + 1) with rfl | h₂
    · rw [Equiv.swap_apply_right]
      exact ⟨by omega, by simpa [hr] using ht₂⟩
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    refine ⟨ht₁, ?_⟩
    rcases Nat.lt_or_ge (t - 1) p with hlt | hge
    · rwa [← h.left _ hlt]
    · obtain ⟨i, hi⟩ : ∃ i, t - 1 = p + 2 + i := ⟨t - 1 - (p + 2), by omega⟩
      have := h.right i
      rw [het.1, het.2] at this
      rw [hi, ← this, ← hi]
      exact ht₂

/-- The upward points below a maximum. -/
theorem maximumPoints_upwardPoints (h : RowShape w o j p e q) (he : e = Elementary.max) :
    maximumPoints (p + 1) ((o.getD (j + 1) []).getD p false) (upwardPoints (o.getD j [])) =
      upwardPoints (o.getD (j + 1) []) := by
  have hturn : StateSum.dir o (j + 1) (p + 1) = !StateSum.dir o (j + 1) p := h.max_turn he
  have hright : ∀ i, StateSum.dir o (j + 1) (p + 2 + i) = StateSum.dir o j (p + i) := fun i => by
    simpa [he, Elementary.ends] using h.right i
  change maximumPoints (p + 1) (StateSum.dir o (j + 1) p) _ = _
  ext t
  rw [mem_upwardPoints_getD, maximumPoints, mem_insert, mem_image]
  constructor
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · cases hd : StateSum.dir o (j + 1) p <;> simp [hd, hturn]
    · obtain ⟨ha₁, ha₂⟩ := mem_upwardPoints_getD.1 ha
      unfold shiftUp
      split_ifs with hlt
      · exact ⟨ha₁, by rwa [h.left _ (by omega)]⟩
      · obtain ⟨i, rfl⟩ : ∃ i, a = p + 1 + i := ⟨a - (p + 1), by omega⟩
        refine ⟨by omega, ?_⟩
        rw [show p + 1 + i + 2 - 1 = p + 2 + i by omega, hright]
        rwa [show p + 1 + i - 1 = p + i by omega] at ha₂
  · rintro ⟨ht₁, ht₂⟩
    rcases Nat.lt_or_ge t (p + 1) with hlt | hge
    · exact Or.inr ⟨t, mem_upwardPoints_getD.2 ⟨ht₁, by rwa [← h.left _ (by omega)]⟩,
        if_pos hlt⟩
    by_cases hend : t ≤ p + 2
    · refine Or.inl ?_
      rcases (show t = p + 1 ∨ t = p + 2 by omega) with rfl | rfl
      · rw [Nat.add_sub_cancel] at ht₂
        rw [ht₂]
        rfl
      · rw [show p + 2 - 1 = p + 1 by omega, hturn, Bool.not_eq_true'] at ht₂
        rw [ht₂]
        rfl
    · obtain ⟨i, rfl⟩ : ∃ i, t = p + 3 + i := ⟨t - (p + 3), by omega⟩
      refine Or.inr ⟨p + 1 + i, mem_upwardPoints_getD.2 ⟨by omega, ?_⟩, ?_⟩
      · rw [show p + 1 + i - 1 = p + i by omega, ← hright]
        rwa [show p + 3 + i - 1 = p + 2 + i by omega] at ht₂
      · rw [shiftUp, if_neg (by omega)]
        omega

/-- The upward points below a minimum. -/
theorem minimumPoints_upwardPoints (h : RowShape w o j p e q) (he : e = Elementary.min) :
    minimumPoints (p + 1) (upwardPoints (o.getD j [])) = upwardPoints (o.getD (j + 1) []) := by
  have hright : ∀ i, StateSum.dir o (j + 1) (p + i) = StateSum.dir o j (p + 2 + i) := fun i => by
    simpa [he, Elementary.ends] using h.right i
  ext t
  rw [mem_upwardPoints_getD, minimumPoints_eq_image, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simp only [mem_erase] at ha
    obtain ⟨ha₁, ha₂⟩ := mem_upwardPoints_getD.1 ha.2.2
    split_ifs with hlt
    · exact ⟨ha₁, by rwa [h.left _ (by omega)]⟩
    · obtain ⟨i, rfl⟩ : ∃ i, a = p + 3 + i := ⟨a - (p + 3), by omega⟩
      refine ⟨by omega, ?_⟩
      rw [show p + 3 + i - 2 - 1 = p + i by omega, hright]
      rwa [show p + 3 + i - 1 = p + 2 + i by omega] at ha₂
  · rintro ⟨ht₁, ht₂⟩
    rcases Nat.lt_or_ge t (p + 1) with hlt | hge
    · refine ⟨t, ?_, if_pos hlt⟩
      simp only [mem_erase]
      exact ⟨by omega, by omega, mem_upwardPoints_getD.2 ⟨ht₁, by rwa [← h.left _ (by omega)]⟩⟩
    · obtain ⟨i, rfl⟩ : ∃ i, t = p + 1 + i := ⟨t - (p + 1), by omega⟩
      refine ⟨p + 3 + i, ?_, ?_⟩
      · simp only [mem_erase]
        refine ⟨by omega, by omega, mem_upwardPoints_getD.2 ⟨by omega, ?_⟩⟩
        rw [show p + 3 + i - 1 = p + 2 + i by omega, ← hright]
        rwa [show p + 1 + i - 1 = p + i by omega] at ht₂
      · rw [if_neg (by omega)]
        omega

/-- An orientation has one more line than the word has rows. -/
theorem length_eq_of_isOrientation {w : List (List Elementary)} {o : List (List Bool)}
    (ho : Sliced.IsOrientation w o) : o.length = w.length + 1 := by
  induction w generalizing o with
  | nil =>
    match o, ho with
    | [_], _ => rfl
  | cons s w ih =>
    match o, ho with
    | t :: b :: o, h => simp [ih h.2]

/-- The line above all rows carries no directions. -/
theorem MarkedSlicedDiagram.dir_zero_eq_nil (D : MarkedSlicedDiagram) : D.dir.getD 0 [] = [] := by
  have hrows := D.closed.2
  have hw := D.closed.1
  have ho := D.oriented
  have hne : D.word ≠ [] := fun h => by
    have := D.oneComponent
    rw [h] at this
    simp [Sliced.leaders, Sliced.allEnds, Sliced.leadersAux] at this
  obtain ⟨q, h⟩ := RowShape.exists hw hrows ho (List.length_pos_iff.2 hne)
  have h0 := h.top.symm.trans (Sliced.simpleEnds_layer_zero hw)
  have h₁ := StateSum.IsOrientation.orientedRow_layer ho (List.length_pos_iff.2 hne)
  have hp : turnAt (Sliced.layer D.word 0) = 0 := by omega
  have hq : q = 0 := by omega
  rw [Sliced.layer_eq_of_getElem? h.row, hp, hq] at h₁
  have he := h.ne_id
  revert h₁
  generalize turnPiece (Sliced.layer D.word 0) = e at he h0
  generalize D.dir.getD 0 [] = t
  generalize D.dir.getD (0 + 1) [] = b
  intro h₁
  cases e <;> simp [Elementary.ends] at he h0
  rcases t with _ | ⟨x, t⟩
  · rfl
  · rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩ <;> simp [Sliced.orientedRow] at h₁

/-- A marked sliced diagram is a row diagram. -/
theorem MarkedSlicedDiagram.isRowDiagram (D : MarkedSlicedDiagram) :
    IsRowDiagram D.word D.dir :=
  ⟨D.closed.1, D.closed.2, D.oriented, fun h => by
    have := D.oneComponent
    rw [h] at this
    simp [Sliced.leaders, Sliced.allEnds, Sliced.leadersAux] at this⟩

end BorderedKnot
