/-
The code of the slices of a marked sliced diagram.
-/
import Canon.Bridge.Proofs.BorderedKnot.SlabWordSlices
import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Bridge.Proofs.Diagram.SlicedCodeJoins
import Canon.Lemmas.BorderedKnot.StateSum.Knot
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RoundClosureCode

/-!
# The code of the slices of a marked sliced diagram

The code of the slices of a marked sliced diagram is the code read off its rows, translated to
fixed slots.

This file contains auxiliary lemmas only.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.exists_crossingEquiv`: the crossings correspond.
-/

namespace BorderedKnot

open Diagram Diagram.Sliced Canon Canon.SlicedTangle Canon.SlicedTangle.PartialCode

/-- A crossing of an oriented code at a piece whose ends carry the directions `dir`: the slots of
the translation are those of the slice of the piece, and so is the sign. -/
theorem slotDart_piece {Q : PD} {O : Q.Orientation} {dir : ℕ × ℕ → TangleEnd Unit}
    (f : Q.Dart → ℕ × Bool × ℕ) (c : Q.Crossing) {P : Sliced.Piece}
    (h0 : f (c, 0) = P.endOf false 0)
    (h1 : f (c, 1) = P.endOf false 1) (h2 : f (c, 2) = P.endOf true 1)
    (h3 : f (c, 3) = P.endOf true 0) (o0 : O.out (c, 0) = !(dir (P.lowerPoint 0)).2)
    (o1 : O.out (c, 1) = !(dir (P.lowerPoint 1)).2)
    (hodd : Q.oddOver c = !(P.kind == Elementary.crossPos)) :
    Q.isPositiveAt O c = P.isPositive dir ∧ ∀ k, f (Q.slotDart O (c, k)) = P.slotEnd dir k := by
  refine ⟨?_, fun k => ?_⟩
  · rw [PD.isPositiveAt, o0, o1, hodd, Sliced.Piece.isPositive, crossingIsPositive]
    cases (P.kind == Elementary.crossPos) <;> cases (dir (P.lowerPoint 0)).2 <;>
      cases (dir (P.lowerPoint 1)).2 <;> rfl
  · show f (c, Q.underInPos O c + ZMod.finEquiv 4 k) = _
    rw [PD.underInPos, hodd, o0, o1, Sliced.Piece.slotEnd, Sliced.Piece.slotShift, firstSlot]
    cases (P.kind == Elementary.crossPos) <;> cases (dir (P.lowerPoint 0)).2 <;>
      cases (dir (P.lowerPoint 1)).2 <;> fin_cases k
    all_goals first
      | exact h0
      | exact h1
      | exact h2
      | exact h3

namespace MarkedSlicedDiagram

variable (D : MarkedSlicedDiagram)

/-- The crossing pieces are the rows of the crossings of a code read off the diagram. -/
theorem exists_pieceEquiv {Q : PD} {O : Q.Orientation}
    (C : StateSum.CodeOf D.word D.dir Q O) {cs : List Sliced.Piece}
    (hcs : ((wordPieces 0 D.word).filter fun P => P.kind.isCross) = cs) :
    ∃ e : Fin cs.length ≃ Q.Crossing, ∀ c : Fin cs.length,
      C.endOf (e c, 0) = cs[c.1].endOf false 0 ∧ C.endOf (e c, 1) = cs[c.1].endOf false 1 ∧
      C.endOf (e c, 2) = cs[c.1].endOf true 1 ∧ C.endOf (e c, 3) = cs[c.1].endOf true 0 ∧
      Q.oddOver (e c) = !(cs[c.1].kind == Elementary.crossPos) := by
  have hmem : ∀ P ∈ cs, P.Mem D.word ∧ P.kind.isCross = true ∧
      StateSum.turnAt (layer D.word P.row) = P.left.length ∧
      StateSum.turnPiece (layer D.word P.row) = P.kind ∧
      ∀ side, simpleEnds P.left side = P.left.length := by
    intro P hP
    rw [← hcs] at hP
    obtain ⟨h₁, h₂⟩ := List.mem_filter.1 hP
    have hM := mem_of_mem_wordPieces h₁
    have hne : P.kind ≠ Elementary.id := fun h => by simp [h, Elementary.isCross] at h₂
    obtain ⟨ha, hb, hc⟩ := StateSum.eq_turn_of_countP hne
      (D.closed.2 _ (List.mem_of_getElem? hM))
    rw [layer_eq_of_getElem? hM]
    exact ⟨hM, h₂, ha, hb, hc⟩
  have hφ : ∀ c : Fin cs.length, ∃ x, C.row x = cs[c.1].row := fun c => by
    obtain ⟨hM, hc, -, hb, -⟩ := hmem _ (List.getElem_mem c.2)
    exact C.exists_row _ hM.row_lt (hb.symm ▸ hc)
  choose φ hφ using hφ
  have hbij : Function.Bijective φ := by
    refine ⟨fun c c' h => ?_, fun x => ?_⟩
    · have hrow : cs[c.1].row = cs[c'.1].row := by rw [← hφ c, h, hφ c']
      have hkey : cs[c.1].key = cs[c'.1].key := by
        refine Prod.ext hrow ?_
        show cs[c.1].left.length = cs[c'.1].left.length
        rw [← (hmem _ (List.getElem_mem c.2)).2.2.1, ← (hmem _ (List.getElem_mem c'.2)).2.2.1,
          hrow]
      have hnd : (cs.map Sliced.Piece.key).Nodup :=
        hcs ▸ (nodup_key_wordPieces D.word 0).sublist (List.filter_sublist.map _)
      exact Fin.ext ((hnd.getElem_inj_iff (hi := by simp) (hj := by simp)).1 (by simpa using hkey))
    · obtain ⟨q, hs⟩ := D.isRowDiagram.shape (C.row_lt x)
      have hP := mem_wordPieces_of_getElem? (j := 0) hs.row
      have hP' := hcs ▸ List.mem_filter.2 ⟨hP, C.isCross_row x⟩
      obtain ⟨i, hi, hiP⟩ := List.mem_iff_getElem.1 hP'
      exact ⟨⟨i, hi⟩, C.row_injective (by rw [hφ ⟨i, hi⟩]; simp [hiP])⟩
  refine ⟨Equiv.ofBijective φ hbij, fun c => ?_⟩
  obtain ⟨-, hc, ha, hb, hends⟩ := hmem _ (List.getElem_mem c.2)
  simp only [Equiv.ofBijective_apply, Sliced.Piece.endOf, hends]
  rw [C.endOf_zero, C.endOf_one, C.endOf_two, C.endOf_three, hφ, ha]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have h := C.isOver_zero (φ c)
  rw [hφ, hb, Q.isOver_eq] at h
  revert h hc
  cases cs[c.1].kind <;> cases Q.oddOver (φ c) <;> simp [Elementary.isCross] <;> decide

/-- **The crossings of the slices of a diagram are those of its code**: they have the same signs
and the same arcs. -/
theorem exists_crossingEquiv {Q : PD} {O : Q.Orientation}
    (C : StateSum.CodeOf D.word D.dir Q O) :
    ∃ e : Fin D.toSlicedTangle.linkDiagram.numCrossings ≃ Fin Q.numCrossings,
      (∀ c, (Q.toLinkDiagram O).isPositive (e c) =
        D.toSlicedTangle.linkDiagram.isPositive c) ∧
      ∀ x, Prod.map e id (D.toSlicedTangle.linkDiagram.edge x) =
        (Q.toLinkDiagram O).edge (Prod.map e id x) := by
  have hW : IsSliced D.word 0 0 := D.closed.1
  obtain ⟨cs, hcs⟩ : ∃ cs, ((wordPieces 0 D.word).filter fun P => P.kind.isCross) = cs := ⟨_, rfl⟩
  obtain ⟨ec, hec⟩ := D.exists_pieceEquiv C hcs
  have hinit : Followed D.word D.pointDir
      (PartialCode.initial ([] : List (TangleEnd Unit))) [] [] := by
    refine ⟨rfl, rfl, rfl, fun x hx => ?_⟩
    rcases x with ⟨c, q⟩ | j
    · exact absurd (show c < 0 from hx) (Nat.not_lt_zero _)
    · exact absurd (show j < 0 from hx) (Nat.not_lt_zero _)
  have hfol := Followed.addWord (fun P hP => D.oriented_piece hP) (wordPieces 0 D.word)
    (isPieceChain_wordPieces D.word 0 0 0 hW) (fun P hP => mem_of_mem_wordPieces hP)
    (t := []) (by simp [linePoints]) (rfl : D.toSlicedTangle.slices = _) D.toSlicedTangle.isPath _
    (cs := []) (by simpa [linePoints] using hinit)
  simp only [linePoints, List.range_zero, List.map_nil, List.nil_append, hcs] at hfol
  have hmem : ∀ P ∈ cs, P.Mem D.word ∧ P.kind.isCross = true := fun P hP => by
    rw [← hcs] at hP
    exact ⟨mem_of_mem_wordPieces (List.mem_filter.1 hP).1, (List.mem_filter.1 hP).2⟩
  have hpiece : ∀ c : Fin cs.length, Q.isPositiveAt O (ec c) = cs[c.1].isPositive D.pointDir ∧
      ∀ k, C.endOf (Q.slotDart O (ec c, k)) = cs[c.1].slotEnd D.pointDir k := fun c => by
    obtain ⟨h0, h1, h2, h3, hodd⟩ := hec c
    refine slotDart_piece C.endOf (ec c) h0 h1 h2 h3 ?_ ?_ hodd
    · rw [C.out_eq, h0, along_endOf]; rfl
    · rw [C.out_eq, h1, along_endOf]; rfl
  have hedge : ∀ d, C.endOf (Q.edge d) =
      walk D.word (allEnds D.word) (Sliced.cross (C.endOf d)) := by
    intro d
    have hd : IsEnd D.word (C.endOf d) ∧ isCrossEnd D.word (C.endOf d) = true := by
      obtain ⟨x, i⟩ := d
      obtain ⟨c, rfl⟩ := ec.surjective x
      obtain ⟨h0, h1, h2, h3, -⟩ := hec c
      obtain ⟨hm, hc⟩ := hmem _ (List.getElem_mem c.2)
      have hl : ∀ side l, l < 2 → l < cs[c.1].kind.ends side := fun side l hl => by
        revert hc
        cases cs[c.1].kind <;> simp [Elementary.isCross, Elementary.ends]
        all_goals cases side <;> omega
      have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      rcases hi i with rfl | rfl | rfl | rfl <;> first
        | rw [h0] | rw [h1] | rw [h2] | rw [h3]
      all_goals
        exact ⟨hm.isEnd (hl _ _ (by omega)),
          (hm.isCrossEnd_endOf (hl _ _ (by omega))).trans hc⟩
    exact (C.firstCross_edge d).unique (firstCross_walk hW hd.1 hd.2)
  let E := Q.toLinkDiagram O
  let σ : Fin cs.length × Fin 4 ≃ Fin E.numCrossings × Fin 4 := ec.prodCongr (Equiv.refl _)
  let D₁ : LinkDiagram :=
    { numCrossings := cs.length
      numFreeCircles :=
        ((PartialCode.initial []).addWord D.toSlicedTangle.slices
          D.toSlicedTangle.isPath).numFree
      edge := σ.trans (E.edge.trans σ.symm)
      edge_edge := fun x => by simp [E.edge_edge]
      edge_ne := fun x hx => E.edge_ne (σ x) ((Equiv.symm_apply_eq σ).1 hx)
      isPositive := fun c => E.isPositive (ec c)
      edge_outgoing := fun x => by
        have h := E.edge_outgoing (σ x)
        have h' : σ (σ.symm (E.edge (σ x))) = E.edge (σ x) := σ.apply_symm_apply _
        rw [← h'] at h
        exact h }
  have hD₁ : D.toSlicedTangle.linkDiagram = D₁ := by
    refine linkDiagram_eq_of_joins _ D₁ ?_ rfl fun x => ?_
    · rw [hfol.signs]
      refine List.ext_getElem (by simp [D₁]) fun i h₁ h₂ => ?_
      simp only [List.getElem_map, List.getElem_ofFn]
      exact ((hpiece ⟨i, by simpa using h₁⟩).1).symm
    · obtain ⟨y, hy, hxy, hw⟩ := hfol.walk_eq hW hmem (x := (x.1.1, x.2)) x.1.2
      have hx₁ : x.1.1 < cs.length := x.1.2
      suffices h : D₁.edge x = (⟨y.1, hy⟩, y.2) by rw [h]; exact hxy
      refine σ.injective ?_
      show σ (σ.symm (E.edge (σ x))) = _
      rw [Equiv.apply_symm_apply]
      refine (Q.slotDart O).injective (C.endOf_injective ?_)
      refine (congrArg C.endOf (Q.slotDart_toLinkDiagram_edge O (σ x))).trans
        ((hedge _).trans ?_)
      refine ((congrArg (fun z => walk D.word (allEnds D.word) (Sliced.cross z)) ?_).trans
        hw).trans ?_
      · refine ((hpiece x.1).2 x.2).trans ?_
        simp [placeIn, List.getElem?_eq_getElem hx₁]
      · refine Eq.trans ?_ ((hpiece ⟨y.1, hy⟩).2 y.2).symm
        simp [placeIn, hy]
  rw [hD₁]
  exact ⟨ec, fun _ => rfl, fun x => σ.apply_symm_apply _⟩

end MarkedSlicedDiagram

end BorderedKnot
