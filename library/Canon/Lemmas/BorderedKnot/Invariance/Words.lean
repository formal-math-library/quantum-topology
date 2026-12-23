/-
Homology is invariant along chains of moves once it is invariant along each of them.
-/
import Canon.Lemmas.BorderedKnot.Assembly.Pairing
import Canon.Lemmas.BorderedKnot.Invariance.Closing
import Canon.Lemmas.BorderedKnot.Invariance.Topology.DerivedMoves
import Canon.Lemmas.BorderedKnot.Invariance.Topology.SlabWord
import Canon.Lemmas.BorderedKnot.Invariance.WordAssembly
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Glue

/-!
# Assembling invariance along words

The word of a marked sliced diagram is a marked word without closed circles, and chains of moves
of marked words stay among such words.  So if each local move gives equivalent products and the
crossing above the marked minimum does not change the homology of the closed up complex, two
diagrams with words joined by moves have complexes with isomorphic bigraded homology.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.isCircleFree_pieces`,
  `BorderedKnot.MarkedSlicedDiagram.isMarkedWord_pieces`: the word of a diagram.
* `BorderedKnot.MarkedSlicedDiagram.hasIsoHomology_complex_of_markedEquiv`: the assembly.
-/

namespace BorderedKnot

open Diagram BorderedKnot.StateSum

namespace MarkedSlicedDiagram

variable (D : MarkedSlicedDiagram)

/-- The word of a diagram is the word of a marked diagram. -/
theorem isMarkedWord_pieces : IsMarkedWord D.pieces := by
  obtain ⟨a, W, hW, hp⟩ := D.exists_slabWord_eq_cons
  have h := D.isPath_slabWord
  rw [hW] at h
  have hl := lineAfter_piecesOf h.2
  rw [piecesOf, hp, List.reverse_reverse] at hl
  refine ⟨!a, hl.trans ?_⟩
  simp [lineOf, Autonomous.WordCat.Slab.tgt, Autonomous.WordCat.Gen.cod]

/-- The pairings below the first pieces of a diagram are those by its strands, and they close no
circle. -/
theorem isCircleFree_take {j : ℕ} (hj : j < D.word.length) :
    IsCircleFree id (D.pieces.take j) ∧
      IsPairing D.word j (pairingBelow (D.pieces.take j) id) := by
  induction j with
  | zero => exact ⟨trivial, isPairing_zero D.isRowDiagram _⟩
  | succ j ih =>
    obtain ⟨hfree, hf⟩ := ih (by omega)
    obtain ⟨q, hr⟩ := RowShape.exists D.closed.1 D.closed.2 D.oriented
      (show j < D.word.length by omega)
    have hlen := length_eq_of_isOrientation D.oriented
    have hget : D.pieces[j]? =
        some (pieceOfRow (Sliced.layer D.word j) (D.dir.getD (j + 1) [])) := by
      rw [pieces, List.getElem?_map, (List.getElem?_zip_eq_some
        (z := (Sliced.layer D.word j, D.dir.getD (j + 1) []))).2 ⟨?_, ?_⟩]
      · rfl
      · rw [List.getElem?_dropLast, if_pos (by omega)]
        simp [Sliced.layer, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show j < D.word.length by omega)]
      · rw [List.getElem?_tail]
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show j + 1 < D.dir.length by omega)]
    rw [List.take_add_one, hget, Option.toList_some, isCircleFree_append, pairingBelow_append]
    set f := pairingBelow (D.pieces.take j) id
    set s := Sliced.layer D.word j with hs
    set p := turnAt s with hp
    set b := D.dir.getD (j + 1) []
    have hne := hr.ne_id
    simp only [IsCircleFree, and_true, pairingBelow_cons, pairingBelow_nil, pieceOfRow,
      pieceKind_eq_turnPiece, pieceIndex_eq_turnAt, ← hp]
    cases he : turnPiece s <;> rw [he] at hr hne <;>
      simp only [reduceCtorEq, if_false, if_true, false_implies, ne_eq, not_true] at hne ⊢
    case crossPos | crossNeg =>
      exact ⟨⟨hfree, trivial⟩, hf.crossing hr rfl fun t => rfl⟩
    case max =>
      refine ⟨⟨hfree, trivial⟩, hf.maximum hr rfl ?_ ?_ fun t ht₁ ht₂ => ?_⟩
      · simp [Piece.pairingBelow, maximumPairing]
      · simp [Piece.pairingBelow, maximumPairing]
      · simp only [Piece.pairingBelow]
        rw [maximumPairing, if_neg ht₁, if_neg (by omega)]
        rfl
    case min =>
      have hne' : f (p + 1) ≠ p + 1 + 1 :=
        hf.ne_minimum D.isRowDiagram D.sameCycle_stepPerm hr rfl hj
      exact ⟨⟨hfree, fun _ => hne'⟩, hf.minimum hr rfl hne' fun t => rfl⟩

/-- The word of a diagram has no closed circle. -/
theorem isCircleFree_pieces : IsCircleFree id D.pieces := by
  have hlen := length_eq_of_isOrientation D.oriented
  have hpos := D.isRowDiagram.two_le
  have h := (D.isCircleFree_take (j := D.word.length - 1) (by omega)).1
  rwa [List.take_of_length_le (by simp [pieces])] at h

end MarkedSlicedDiagram

/-- On the last line no state but the middle interval avoids both outer intervals. -/
theorem states_middle {A : PartialProduct} (h : AvoidsOuter A) (hm : A.points = 2)
    (hk : A.occupied = 1) (g : A.module.Gen) : (A.module.left g).1 = {1} := by
  obtain ⟨n, j, S, X, corners, dfd⟩ := A
  dsimp only at hm hk g ⊢
  subst hm hk
  exact congrArg Subtype.val (eq_middleState _ (h g))

/-- The closed up product of a word. -/
theorem hasIsoHomology_foldl_of_markedEquiv
    (hmove : ∀ x y, PieceMove x y → IsInvariantMove x y)
    (hclose : ∀ w p, IsMarkedWord w → IsCircleFree id w →
      HasIsoHomology
        (w.foldl PartialProduct.addPiece
          PartialProduct.start).close.1.restrictToSquare.extendScalars
        ((w ++ [Piece.crossing p 1]).foldl PartialProduct.addPiece
          PartialProduct.start).close.1.restrictToSquare.extendScalars)
    {v w : List Piece} (h : MarkedEquiv v w) (hv : IsMarkedWord v) (hfree : IsCircleFree id v) :
    HasIsoHomology
      (v.foldl PartialProduct.addPiece
        PartialProduct.start).close.1.restrictToSquare.extendScalars
      (w.foldl PartialProduct.addPiece
        PartialProduct.start).close.1.restrictToSquare.extendScalars := by
  suffices ((IsMarkedWord v ∧ IsCircleFree id v) ↔ IsMarkedWord w ∧ IsCircleFree id w) ∧
      (IsMarkedWord v ∧ IsCircleFree id v →
        HasIsoHomology
          (v.foldl PartialProduct.addPiece
            PartialProduct.start).close.1.restrictToSquare.extendScalars
          (w.foldl PartialProduct.addPiece
            PartialProduct.start).close.1.restrictToSquare.extendScalars) from
    this.2 ⟨hv, hfree⟩
  clear hv hfree
  induction h with
  | refl u => exact ⟨Iff.rfl, fun _ => HasIsoHomology.refl _⟩
  | symm u u' _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.2 h)).symm⟩
  | trans u u' u'' _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun h => (ih.2 h).trans (ih'.2 (ih.1.1 h))⟩
  | rel u u' h =>
    obtain ⟨hu, hu', hmw⟩ := h
    have hiff := hmw.isCircleFree_iff hu hu' id
    refine ⟨and_congr (iff_of_true hu hu') hiff, fun hgood => ?_⟩
    cases hmw with
    | closing p u => exact hclose u p hgood.1 hgood.2
    | @inside x y hxy before after =>
      obtain ⟨hc, hc'⟩ := (⟨hgood.2, hiff.1 hgood.2⟩ :
        IsCircleFree id (before ++ x ++ after) ∧ IsCircleFree id (before ++ y ++ after))
      simp only [isCircleFree_append, pairingBelow_append] at hc hc'
      obtain ⟨a, ha⟩ := hu
      obtain ⟨a', ha'⟩ := hu'
      simp only [lineAfter_append, Option.bind_assoc, Option.bind_eq_some_iff] at ha ha'
      obtain ⟨l, hl, n, hn, ha⟩ := ha
      obtain ⟨l', hl', n', hn', ha'⟩ := ha'
      obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
      obtain rfl : n = n' := hxy.line_eq hn hn'
      have hA := (wordAssembled_start id).foldl hl hc.1.1
      have hE := hmove x y hxy _ _ _ _ hA hn hn' hc.1.2 hc'.1.2
      have hE' := hE.foldl (hA.foldl hn hc.1.2) ha hc.2
      have hW := (hA.foldl hn hc.1.2).foldl ha hc.2
      have hW' := (hA.foldl hn' hc'.1.2).foldl ha' hc'.2
      have hu : ∀ z : List Piece, AvoidsOuter ((z.foldl PartialProduct.addPiece
          PartialProduct.start)) := avoidsOuter_foldl
      have hx := hu (before ++ x ++ after)
      have hy := hu (before ++ y ++ after)
      simp only [List.foldl_append] at hx hy ⊢
      refine hE'.exists_homologyIso hW.points ?_ ?_ (states_middle hx hW.points ?_)
        (states_middle hy hW'.points ?_)
      · have := hW.occupied
        simp only [List.length_cons, List.length_nil] at this
        omega
      · rw [hW.upward]
        cases a <;> decide
      · have := hW.occupied
        simp only [List.length_cons, List.length_nil] at this
        omega
      · have := hW'.occupied
        simp only [List.length_cons, List.length_nil] at this
        omega

/-- **Diagrams whose words are joined by moves have isomorphic homology**, once each local move
and the crossing above the marked minimum keep it. -/
theorem MarkedSlicedDiagram.hasIsoHomology_complex_of_markedEquiv
    (hmove : ∀ x y, PieceMove x y → IsInvariantMove x y)
    (hclose : ∀ w p, IsMarkedWord w → IsCircleFree id w →
      HasIsoHomology
        (w.foldl PartialProduct.addPiece
          PartialProduct.start).close.1.restrictToSquare.extendScalars
        ((w ++ [Piece.crossing p 1]).foldl PartialProduct.addPiece
          PartialProduct.start).close.1.restrictToSquare.extendScalars)
    {D D' : MarkedSlicedDiagram} (h : MarkedEquiv D.pieces D'.pieces) :
    HasIsoHomology D.complex.extendScalars D'.complex.extendScalars := by
  rw [complex, complex, vComplex, vComplex, partialProduct_eq_foldl_pieces,
    partialProduct_eq_foldl_pieces]
  exact hasIsoHomology_foldl_of_markedEquiv hmove hclose h D.isMarkedWord_pieces
    D.isCircleFree_pieces

end BorderedKnot
