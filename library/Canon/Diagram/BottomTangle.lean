/-
Sliced diagrams of bottom tangles: beads along the components, linking matrix, closure.
-/
import Canon.Diagram.Sliced
import Mathlib.Data.Matrix.Basic

/-!
# Sliced diagrams of bottom tangles

An `n`-component bottom tangle is a tangle of `n` arcs all of whose `2n` end points lie on the
bottom line, the `i`-th arc joining the end points `2i - 1` and `2i` (counted from the left and
from `1`) and running from the right one to the left one.  This file singles out the sliced words
of `Canon.Diagram.Sliced` that draw such tangles and reads off them the combinatorial data used by
the universal invariant.

## Main definitions

* `Diagram.Sliced.IsBottomTangle w n`: the word `w` is a sliced diagram of an `n`-component
  bottom tangle.
* `Diagram.Sliced.bottomBeads w n`: for each component, the crossings, maxima and minima met when
  the component is followed against its direction, recorded as beads.
* `Diagram.Sliced.bottomLinkingMatrix w n`: the linking matrix of the bottom tangle drawn by `w`.
* `Diagram.Sliced.closure w n`: the word of the closure, a sliced link diagram.

Positions are counted from `0` here: the `i`-th component, for `i < n`, joins the bottom ends
`2 * i` and `2 * i + 1` and is directed from the end `2 * i + 1` to the end `2 * i`.
-/

namespace Diagram

namespace Sliced

/-- A bead on a strand of a sliced diagram.  The bead `Sum.inl (c, second, inv, anti)` is a leg
of a crossing: it sits where the strand runs through the crossing `c`, given by its row and its
place in the row; `second` tells whether the strand is the overcrossing one, `inv` whether the
crossing is a `crossNeg`, and `anti` whether the strand is directed upwards there.  The bead
`Sum.inr inv` sits at a maximum (`inv = true`) or at a minimum (`inv = false`) through which the
strand is directed from left to right. -/
abbrev Bead : Type := ((ℕ × ℕ) × Bool × Bool × Bool) ⊕ Bool

/-- The ends at which the strand that starts upwards from the bottom end `2 * i` of the word enters
the pieces it meets, until it comes back to the bottom line.  In a diagram of a bottom tangle this
follows the `i`-th component against its direction. -/
def bottomPath (w : List (List Elementary)) (i : ℕ) : List (ℕ × Bool × ℕ) :=
  orbit w (w.length - 1, false, 2 * i)

/-- The bead met by a strand that is followed against its direction and enters a piece at the end
`g`: at a crossing the leg of that crossing (the strand enters from the top exactly when it is
directed upwards); at a maximum or a minimum entered at its right end, so that the strand is
directed from left to right, the corresponding bead; nothing otherwise. -/
def beadAt (w : List (List Elementary)) (g : ℕ × Bool × ℕ) : List Bead :=
  match pieceAt w g with
  | some (p, Elementary.crossPos, l) => [Sum.inl ((g.1, p), g.2.1 == decide (l = 1), false, g.2.1)]
  | some (p, Elementary.crossNeg, l) => [Sum.inl ((g.1, p), g.2.1 != decide (l = 1), true, g.2.1)]
  | some (_, Elementary.max, 1) => [Sum.inr true]
  | some (_, Elementary.min, 1) => [Sum.inr false]
  | _ => []

/-- The beads of the components of a diagram of an `n`-component bottom tangle: the `i`-th list
contains the beads met on the `i`-th component when it is followed against its direction, from its
left end point to its right end point. -/
def bottomBeads (w : List (List Elementary)) (n : ℕ) : List (List Bead) :=
  (List.range n).map fun i => (bottomPath w i).flatMap (beadAt w)

/-- The number of pieces of strands in a word: two for each crossing and one for each other
piece. -/
def numStrands (w : List (List Elementary)) : ℕ :=
  (w.map fun s => (s.map fun e => if e.isCross then 2 else 1).sum).sum

/-- The word `w` is a sliced diagram of an `n`-component bottom tangle: it has `2 * n` ends at
the bottom and none at the top; for every `i < n` the strand that starts at the bottom end `2 * i`
comes back to the bottom line at the end `2 * i + 1`; and these `n` arcs run through all pieces of
the word, so that there is no closed component.  The notions built on this one read the `i`-th
component as directed from the end `2 * i + 1` to the end `2 * i`, and the tangle as framed by the
blackboard framing of the diagram.

See more: habiro-le-unified-simple-lie p.18
Convention: end points and components are counted from `0`: the sources' component `i`, which runs from the end point `2i` to the end point `2i - 1`, is the component `i - 1` here, directed from its right end to its left end; the word is an undirected diagram with its blackboard framing. -/
def IsBottomTangle (w : List (List Elementary)) (n : ℕ) : Prop :=
  IsSliced w (2 * n) 0 ∧
    (∀ i, i < n →
      (bottomPath w i).getLast?.map (exit w) = some (w.length - 1, false, 2 * i + 1)) ∧
    ((List.range n).map fun i => (bottomPath w i).length).sum = numStrands w

instance IsBottomTangle.instDecidable (w : List (List Elementary)) (n : ℕ) :
    Decidable (IsBottomTangle w n) := by
  unfold IsBottomTangle
  infer_instance

/-- The contribution of two beads to the count of signed crossings: the sign of the crossing if
they are the two legs of one crossing, and `0` otherwise.  A `crossPos` is positive when its two
strands are both directed upwards or both downwards, and negative otherwise; for a `crossNeg` it
is the other way round. -/
def beadPairSign : Bead → Bead → ℤ
  | Sum.inl (c, s, inv, a), Sum.inl (c', s', _, a') =>
    if c = c' ∧ s ≠ s' then (if inv then -1 else 1) * (if a = a' then 1 else -1) else 0
  | _, _ => 0

/-- The linking matrix of the bottom tangle drawn by the word `w`, which by definition is that of
its closure.  The entry `(i, j)` is half the sum of the signs of the crossings, each counted once
for every way of seeing it as a crossing of a strand of the `i`-th component with a strand of the
`j`-th one.  For `i ≠ j` this is the linking number of the two components, and for `i = j` it is
the sum of the signs of the crossings of the `i`-th component with itself, the framing of that
component.  The tangle is algebraically split when the entries off the diagonal vanish, and
`0`-framed when the diagonal entries vanish.

See more: habiro-le-unified-simple-lie p.19
Convention: a `crossPos` with both strands directed upwards is a positive crossing; the word carries its blackboard framing, so the framing of a component is the sum of the signs of its self-crossings; the division by two is exact for diagrams of bottom tangles, and on other words the same formula is kept. -/
def bottomLinkingMatrix (w : List (List Elementary)) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    ((((bottomBeads w n).getD i []).map fun b =>
      (((bottomBeads w n).getD j []).map fun b' => beadPairSign b b').sum).sum) / 2

/-- The closure of a diagram of an `n`-component bottom tangle: the word with a row of `n` minima
pasted below it, the `i`-th of which joins the two end points of the `i`-th component.  It is a
sliced link diagram. -/
def closure (w : List (List Elementary)) (n : ℕ) : List (List Elementary) :=
  w ++ [List.replicate n Elementary.min]

end Sliced

end Diagram
