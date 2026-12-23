/-
Tests for bottom tangles with a given number of components.
-/
import Canon.Diagram.BottomTangleWord
import Canon.Diagram.BottomTangle.Sanity
import Canon.Lemmas.Diagram.BottomWords

/-!
# Tests for bottom tangles with `n` components

* the words of `Diagram.Sliced.IsBottomTangleWord` are the sliced diagrams of bottom tangles of
  `Diagram.Sliced.IsBottomTangle`;
* examples: the bottom tangle without components, the trivial bottom tangles with one, two and
  three components, an arc with a curl, an arc with a zigzag, the clasp, the arc whose closure is
  a trefoil;
* words that fail one requirement each: a wrong number of components, end points at the top, an
  arc that joins two end points which are not neighbours (nested or crossed arcs), a closed
  component, rows that do not fit;
* a bottom tangle with `n` components has `2n` end points, all at the bottom, and its number of
  components is determined by the word; its `n` arcs run through all pieces of the word;
* the arcs in the numbering from `1`: followed from its end point `2i`, the arc `Tᵢ` comes back
  to the bottom line at the end point `2i - 1`;
* closing the `n` arcs by `n` minima gives a sliced diagram without end points.
-/

namespace Diagram.Sliced.BottomTangleWordSanity

open Elementary BottomWord

/-! ### The notion unfolded -/

/-- The words that draw `n`-component bottom tangles are the sliced diagrams of `n`-component
bottom tangles. -/
theorem isBottomTangleWord_iff (w : List (List Elementary)) (n : ℕ) :
    IsBottomTangleWord w n ↔ IsBottomTangle w n :=
  Iff.rfl

/-! ### Examples -/

/-- The empty word draws the bottom tangle without components. -/
theorem isBottomTangleWord_nil : IsBottomTangleWord [] 0 := by decide

/-- One maximum draws the trivial one-component bottom tangle. -/
theorem isBottomTangleWord_trivial_one : IsBottomTangleWord (trivial 1) 1 := by decide

/-- Two maxima side by side draw the trivial two-component bottom tangle. -/
theorem isBottomTangleWord_trivial_two : IsBottomTangleWord (trivial 2) 2 := by decide

/-- Three maxima side by side draw the trivial three-component bottom tangle. -/
theorem isBottomTangleWord_trivial_three : IsBottomTangleWord (trivial 3) 3 := by decide

/-- An arc with a curl, of either sign, is a one-component bottom tangle. -/
theorem isBottomTangleWord_kink : IsBottomTangleWord kink 1 ∧ IsBottomTangleWord kinkNeg 1 := by
  decide

/-- An arc with a zigzag, which runs through a minimum, is a one-component bottom tangle. -/
theorem isBottomTangleWord_zigzag : IsBottomTangleWord zigzag 1 := by decide

/-- The clasp is a two-component bottom tangle. -/
theorem isBottomTangleWord_clasp : IsBottomTangleWord clasp 2 := by decide

/-- The arc with three crossings whose closure is a trefoil is a one-component bottom tangle. -/
theorem isBottomTangleWord_trefoil : IsBottomTangleWord trefoil 1 := by decide

/-! ### Words that are not bottom tangles -/

/-- The clasp has two components, not one and not three. -/
theorem not_isBottomTangleWord_clasp :
    ¬ IsBottomTangleWord clasp 1 ∧ ¬ IsBottomTangleWord clasp 3 := by
  decide

/-- A minimum, an arc with both end points at the top, is not a bottom tangle. -/
theorem not_isBottomTangleWord_min : ¬ IsBottomTangleWord [[min]] 1 := by decide

/-- Two vertical strands, each with one end point at the top, are not a bottom tangle. -/
theorem not_isBottomTangleWord_strands : ¬ IsBottomTangleWord [[id, id]] 1 := by decide

/-- Two nested arcs, which join the first end point with the fourth and the second with the
third, are not a bottom tangle. -/
theorem not_isBottomTangleWord_nested : ¬ IsBottomTangleWord [[max], [id, max, id]] 2 := by decide

/-- Two arcs that cross once, which join the first end point with the third and the second with
the fourth, are not a bottom tangle. -/
theorem not_isBottomTangleWord_crossed :
    ¬ IsBottomTangleWord [[max, max], [id, crossPos, id]] 2 := by
  decide

/-- An arc together with a circle is not a bottom tangle: there is no closed component. -/
theorem not_isBottomTangleWord_circle : ¬ IsBottomTangleWord [[max], [min], [max]] 1 := by decide

/-- A word whose rows do not fit together is not a bottom tangle. -/
theorem not_isBottomTangleWord_misfit : ¬ IsBottomTangleWord [[max], [id, id, id]] 1 := by decide

/-! ### Properties -/

/-- An `n`-component bottom tangle has `2n` end points at the bottom and none at the top. -/
theorem isSliced_of_isBottomTangleWord {w : List (List Elementary)} {n : ℕ}
    (h : IsBottomTangleWord w n) : IsSliced w (2 * n) 0 :=
  h.1

/-- The number of components of a bottom tangle is determined by the word. -/
theorem isBottomTangleWord_components {w : List (List Elementary)} {n m : ℕ}
    (h : IsBottomTangleWord w n) (h' : IsBottomTangleWord w m) : n = m :=
  BottomTangleSanity.isBottomTangle_components h h'

/-- The `n` arcs of a bottom tangle run through all pieces of strands of the word: nothing is
left for a closed component. -/
theorem sum_length_bottomPath {w : List (List Elementary)} {n : ℕ} (h : IsBottomTangleWord w n) :
    ((List.range n).map fun i => (bottomPath w i).length).sum = numStrands w :=
  h.2.2

/-- The arcs in the numbering from `1`.  Followed from its end point `2`, the arc `T₁` of the
clasp comes back to the bottom line at the end point `1`; followed from its end point `4`, the arc
`T₂` comes back at the end point `3`.  In the count from `0` of the code these are the ends `1`,
`0`, `3`, `2` of the last row. -/
theorem arcs_clasp :
    (orbit clasp (2, false, 1)).getLast?.map (exit clasp) = some (2, false, 0) ∧
      (orbit clasp (2, false, 3)).getLast?.map (exit clasp) = some (2, false, 2) := by
  decide

/-- Followed from its end point `2`, the arc of the diagram whose closure is a trefoil comes back
to the bottom line at the end point `1`. -/
theorem arc_trefoil :
    (orbit trefoil (trefoil.length - 1, false, 1)).getLast?.map (exit trefoil) =
      some (trefoil.length - 1, false, 0) := by
  decide

/-- In the two nested arcs the strand followed from the end point `2` comes back at the end point
`3`, and in the two crossed arcs at the end point `4`: in neither word does it reach the end point
`1`. -/
theorem arcs_nested_crossed :
    (orbit [[max], [id, max, id]] (1, false, 1)).getLast?.map (exit [[max], [id, max, id]]) =
        some (1, false, 2) ∧
      (orbit [[max, max], [id, crossPos, id]] (1, false, 1)).getLast?.map
        (exit [[max, max], [id, crossPos, id]]) = some (1, false, 3) := by
  decide

/-- Closing the `n` arcs of a bottom tangle by `n` minima gives a sliced diagram without end
points, a diagram of a link. -/
theorem isSliced_closure {w : List (List Elementary)} {n : ℕ} (h : IsBottomTangleWord w n) :
    IsSliced (closure w n) 0 0 :=
  BottomTangleSanity.isSliced_closure h

end Diagram.Sliced.BottomTangleWordSanity
