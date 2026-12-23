/-
Associativity and commutation laws for products of rows of crossings.
-/
import Canon.Lemmas.BorderedKnot.Duality.Recursion
import Canon.Lemmas.BorderedKnot.Invariance.Associativity
import Canon.Lemmas.BorderedKnot.Invariance.FarCrossings.Move
import Canon.Lemmas.BorderedKnot.Invariance.Words

/-!
# Laws of products of rows

Two rows of crossings below a type D structure may be tensored with each other first, and two far
crossings in a diagram may change their heights up to equivalence.

## Main results

* `BorderedKnot.crossing_box_crossing_length`: a product of two crossings takes at most four
  inputs.
* `BorderedKnot.crossing_box_assoc`: the two bracketings of two rows below a type D structure.
* `BorderedKnot.MarkedSlicedDiagram.partialProduct_crossings_far`: the change of heights.
-/

namespace BorderedKnot

open DAOperations SliceAlgebra

/-- **A product of two crossings has no operation with more than four inputs.** -/
theorem crossing_box_crossing_length {m k i j : ℕ} {S : Finset ℕ} (p q : Bool)
    (g : ((crossingOf p m k (S.image (Equiv.swap j (j + 1))) i).box (crossingOf q m k S j)).Gen)
    (as : List (PureElement m k S))
    (g' : ((crossingOf p m k (S.image (Equiv.swap j (j + 1))) i).box (crossingOf q m k S j)).Gen)
    (h : 4 < as.length) :
    ((crossingOf p m k (S.image (Equiv.swap j (j + 1))) i).box (crossingOf q m k S j)).op g as g' =
      0 := by
  rw [box_op_of_length_two (crossingOf_length p) g g' as, if_neg (by
      rintro ⟨rfl, -⟩
      simp at h), crossingOf_length q g.1.2 as g'.1.2 (by omega), map_zero, zero_add, zero_add,
    Duality.splitSum_congr_of_append as (f' := fun _ _ => 0) fun u v huv => ?_, Coefficients.splitSum_zero]
  refine Finset.sum_eq_zero fun z _ => ?_
  have hl : u.length + v.length = as.length := by rw [← huv, List.length_append]
  by_cases hu : 2 < u.length
  · rw [crossingOf_length q _ u z hu, map_zero]
  · rw [crossingOf_length q z v _ (by omega)]
    refine LinearMap.congr_fun (g := 0) (ext_basisElem fun b => ?_) _
    simp

/-- **Two rows of crossings below a type D structure may be tensored with each other first.** -/
theorem crossing_box_assoc {m k i j : ℕ} {S : Finset ℕ} (p q : Bool)
    {A : DAOperations m k S 0 0 ∅} (hA : A.IsDABimodule) :
    (((crossingOf p m k (S.image (Equiv.swap j (j + 1))) i).box
        (crossingOf q m k S j)).box A).IsRelabelledTo
      ((crossingOf p m k (S.image (Equiv.swap j (j + 1))) i).box
        ((crossingOf q m k S j).box A)) :=
  box_assoc_of_length 2 (crossingOf_length p) (crossingOf_isDABimodule p)
    (crossingOf_isDABimodule q) hA (settled_of_length 2 (crossingOf_length q))
    (settled_of_length 4 (crossing_box_crossing_length p q))

namespace MarkedSlicedDiagram

/-- **Two far crossings next to each other in a diagram may change their heights**: the products
of the rows are equivalent type D structures on the last line. -/
theorem partialProduct_crossings_far (D : MarkedSlicedDiagram) {before after : List Piece}
    {p q : Bool} {c d : ℕ} (hd : c + 2 ≤ d)
    (hw : D.pieces = before ++ [Piece.crossing p c, Piece.crossing q d] ++ after)
    (hfit : ∀ l, lineAfter before [] = some l →
      lineAfter [Piece.crossing q d, Piece.crossing p c] l ≠ none) :
    PartialProduct.EquivalentAlong (pairingBelow D.pieces id) D.partialProduct
      ((before ++ [Piece.crossing q d, Piece.crossing p c] ++ after).foldl
        PartialProduct.addPiece PartialProduct.start) := by
  obtain ⟨a, hline⟩ := D.isMarkedWord_pieces
  have hfree := D.isCircleFree_pieces
  rw [hw, isCircleFree_append, isCircleFree_append] at hfree
  obtain ⟨⟨hb, hx⟩, ha⟩ := hfree
  rw [hw, lineAfter_append, lineAfter_append] at hline
  obtain ⟨l', hl', hafter⟩ := Option.bind_eq_some_iff.1 hline
  obtain ⟨l, hl, hwin⟩ := Option.bind_eq_some_iff.1 hl'
  obtain ⟨l'', hl''⟩ := Option.ne_none_iff_exists'.1 (hfit l hl)
  have hmove : PieceMove [Piece.crossing p c, Piece.crossing q d]
      [Piece.crossing q d, Piece.crossing p c] := by
    cases p <;> cases q
    · simpa [Piece.crossing, Diagram.Elementary.ends] using
        PieceMove.commute .crossNeg .crossNeg c d false false hd (by decide) (by decide)
    · simpa [Piece.crossing, Diagram.Elementary.ends] using
        PieceMove.commute .crossNeg .crossPos c d false false hd (by decide) (by decide)
    · simpa [Piece.crossing, Diagram.Elementary.ends] using
        PieceMove.commute .crossPos .crossNeg c d false false hd (by decide) (by decide)
    · simpa [Piece.crossing, Diagram.Elementary.ends] using
        PieceMove.commute .crossPos .crossPos c d false false hd (by decide) (by decide)
  obtain rfl := hmove.line_eq hwin hl''
  have hA := (wordAssembled_start id).foldl hl hb
  have hfree' : IsCircleFree (pairingBelow before id)
      [Piece.crossing q d, Piece.crossing p c] := by
    cases p <;> cases q <;> simp [IsCircleFree, Piece.crossing]
  have h := isInvariantMove_crossings_far p q c d hd l l' _ _ hA hwin hl'' hx hfree'
  rw [partialProduct_eq_foldl_pieces, hw, List.foldl_append, List.foldl_append,
    List.foldl_append, List.foldl_append, pairingBelow_append, pairingBelow_append]
  refine h.foldl (hA.foldl hwin hx) hafter ?_
  rwa [pairingBelow_append] at ha

end MarkedSlicedDiagram

end BorderedKnot
