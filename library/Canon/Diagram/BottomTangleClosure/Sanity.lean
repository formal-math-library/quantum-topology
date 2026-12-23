/-
Tests for the closure of a bottom tangle.
-/
import Canon.Diagram.BottomTangleClosure
import Canon.Diagram.BottomTangle.Sanity
import Canon.Lemmas.Diagram.BottomWords
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the closure of a bottom tangle

* the closed word of `Diagram.Sliced.bottomClosure` is the word `Diagram.Sliced.closure` of the
  library, and it has one piece of strand more for each component;
* examples: the closure of the empty tangle, of the trivial tangles with one and two components
  (circles run through counterclockwise), of the clasp (a diagram of the Hopf link), of the arcs
  with a curl, of the arc with a zigzag and of the arc with three crossings (a trefoil);
* the `i`-th component is the `i`-th arc closed up and directed as the arc: it is the cup
  followed by the path `Diagram.Sliced.bottomPath` of the arc, which follows the arc against its
  direction, read backwards;
* the components are closed, they do not meet, and every piece of the closed word lies on one of
  them; for a knot the one component runs through all pieces;
* the directions of the components form an orientation `Diagram.Sliced.IsOrientation` of the
  closed word, and with it the writhe of the closure is the sum of the entries of the linking
  matrix of the tangle: the framing of an arc with a curl, twice the linking number of the arcs of
  a clasp;
* what the closure is not: the components are not numbered from the right, a component is not
  run through backwards, and the closed word is not the word of the tangle.
-/

namespace Diagram.Sliced.BottomTangleClosureSanity

open Elementary BottomWord

/-- The directions, along the horizontal lines of the word `v`, of strands that are followed
through the ends listed in `cs`, at which they enter pieces: at the place `a` of the line above the
row `j` a strand points upwards exactly when one of the lists contains the bottom end `a` of the
row `j - 1`.  For lists that follow all strands of a sliced link diagram these directions are
those of the strands, in the form used by `Diagram.Sliced.IsOrientation`. -/
def directions (v : List (List Elementary)) (cs : List (List (ℕ × Bool × ℕ))) :
    List (List Bool) :=
  (List.range (v.length + 1)).map fun j =>
    (List.range (if j < v.length then simpleEnds (layer v j) true
      else simpleEnds (layer v (j - 1)) false)).map fun a =>
      j != 0 && cs.any fun c => c.contains (j - 1, false, a)

/-! ### The closed word -/

/-- The closed word is the closure of the library: the word with a row of `n` minima below. -/
theorem bottomClosure_fst (w : List (List Elementary)) (n : ℕ) (h : IsBottomTangle w n) :
    (bottomClosure w n h).1.1 = closure w n :=
  rfl

/-- The closed word has one row more than the word of the tangle. -/
theorem length_bottomClosure (w : List (List Elementary)) (n : ℕ) (h : IsBottomTangle w n) :
    (bottomClosure w n h).1.1.length = w.length + 1 := by
  simp [bottomClosure]

/-- The closure has one piece of strand more for each component: the `n` cups. -/
theorem numStrands_bottomClosure (w : List (List Elementary)) (n : ℕ) (h : IsBottomTangle w n) :
    numStrands (bottomClosure w n h).1.1 = numStrands w + n :=
  BottomTangleSanity.numStrands_closure w n

/-- The closure of the bottom tangle without components is the empty link, drawn by one empty
row. -/
theorem bottomClosure_nil (h : IsBottomTangle [] 0) : (bottomClosure [] 0 h).1.1 = [[]] :=
  rfl

/-- The closure of one maximum is the circle drawn as a maximum above a minimum. -/
theorem bottomClosure_trivial_one (h : IsBottomTangle (trivial 1) 1) :
    (bottomClosure (trivial 1) 1 h).1.1 = [[max], [min]] :=
  rfl

/-- The closure of the clasp is the diagram of the Hopf link with two maxima, two crossings of
the inner strands and two minima. -/
theorem bottomClosure_clasp (h : IsBottomTangle clasp 2) :
    (bottomClosure clasp 2 h).1.1 =
      [[max, max], [id, crossPos, id], [id, crossPos, id], [min, min]] :=
  rfl

/-- The closure of the arc with three crossings is a diagram of a trefoil with two maxima and
two minima. -/
theorem bottomClosure_trefoil (h : IsBottomTangle trefoil 1) :
    (bottomClosure trefoil 1 h).1.1 =
      [[max, max], [id, crossNeg, id], [id, crossNeg, id], [id, crossNeg, id], [id, id, min],
        [min]] :=
  rfl

/-! ### The components of the trivial tangles -/

/-- The one component of the closed maximum: from the left end of the cup it runs through the
cup and then through the maximum from right to left. -/
theorem bottomClosure_trivial_one_component (h : IsBottomTangle (trivial 1) 1) :
    (bottomClosure (trivial 1) 1 h).2 0 = [(1, true, 0), (0, false, 1)] := by
  decide +revert

/-- The closed maximum is a circle run through counterclockwise: the tangent of its component
turns once through the direction pointing to the right, counterclockwise, at the cup. -/
theorem turn_bottomClosure_trivial_one (h : IsBottomTangle (trivial 1) 1) :
    (((bottomClosure (trivial 1) 1 h).2 0).map
      (turn (bottomClosure (trivial 1) 1 h).1.1)).sum = 1 := by
  decide +revert

/-- The circle run through the other way, from the right end of the cup, turns clockwise. -/
theorem turn_reversed_circle :
    ((orbit [[max], [min]] (1, true, 1)).map (turn [[max], [min]])).sum = -1 := by
  decide

/-- The components of the closure of two maxima: the left circle is the component `0` and the
right circle the component `1`, each run through counterclockwise from its cup. -/
theorem bottomClosure_trivial_two_components (h : IsBottomTangle (trivial 2) 2) :
    (bottomClosure (trivial 2) 2 h).2 0 = [(1, true, 0), (0, false, 1)] ∧
      (bottomClosure (trivial 2) 2 h).2 1 = [(1, true, 2), (0, false, 3)] := by
  decide +revert

/-! ### The `i`-th component is the `i`-th arc closed up, with its direction

The path `Diagram.Sliced.bottomPath w i` follows the `i`-th arc against its direction and lists
the ends at which it enters pieces; along the direction of the arc the strand enters the pieces
at the other ends `Diagram.Sliced.exit`, in the opposite order. -/

/-- Each component of the closed clasp is a cup followed by the arc that the cup closes, run
through in the direction of the arc. -/
theorem bottomClosure_clasp_components (h : IsBottomTangle clasp 2) :
    (bottomClosure clasp 2 h).2 0 =
        (3, true, 0) :: ((bottomPath clasp 0).map (exit clasp)).reverse ∧
      (bottomClosure clasp 2 h).2 1 =
        (3, true, 2) :: ((bottomPath clasp 1).map (exit clasp)).reverse := by
  decide +revert

/-- The component of the closure of the arc with a positive curl is the cup followed by the
arc, run through in its direction. -/
theorem bottomClosure_kink_component (h : IsBottomTangle kink 1) :
    (bottomClosure kink 1 h).2 0 =
      (3, true, 0) :: ((bottomPath kink 0).map (exit kink)).reverse := by
  decide +revert

/-- The component of the closure of the arc with a zigzag, which runs through a minimum of the
tangle, is the cup followed by the arc, run through in its direction. -/
theorem bottomClosure_zigzag_component (h : IsBottomTangle zigzag 1) :
    (bottomClosure zigzag 1 h).2 0 =
      (3, true, 0) :: ((bottomPath zigzag 0).map (exit zigzag)).reverse := by
  decide +revert

/-- The component of the closure of the arc with three crossings is the cup followed by the
arc, run through in its direction. -/
theorem bottomClosure_trefoil_component (h : IsBottomTangle trefoil 1) :
    (bottomClosure trefoil 1 h).2 0 =
      (5, true, 0) :: ((bottomPath trefoil 0).map (exit trefoil)).reverse := by
  decide +revert

/-- A component leaves its cup at the right end point of its arc, where the arc starts: the
second end of the `i`-th component of the closed clasp is the bottom end `2 * i + 1` of the
clasp. -/
theorem bottomClosure_clasp_second (h : IsBottomTangle clasp 2) :
    ((bottomClosure clasp 2 h).2 0)[1]? = some (2, false, 1) ∧
      ((bottomClosure clasp 2 h).2 1)[1]? = some (2, false, 3) := by
  decide +revert

/-! ### The components are closed and make up the closed word -/

/-- The components of the closed clasp are closed: after its last piece each of them enters its
cup again. -/
theorem next_getLast_bottomClosure_clasp (h : IsBottomTangle clasp 2) :
    next (bottomClosure clasp 2 h).1.1 (((bottomClosure clasp 2 h).2 0).getLastD (0, false, 0)) =
        (3, true, 0) ∧
      next (bottomClosure clasp 2 h).1.1
        (((bottomClosure clasp 2 h).2 1).getLastD (0, false, 0)) = (3, true, 2) := by
  decide +revert

/-- The two components of the closed clasp do not meet, and every end of a piece of the closed
word is an end at which exactly one of them enters or leaves a piece: the closure has two
components and no other. -/
theorem bottomClosure_clasp_partition (h : IsBottomTangle clasp 2) :
    ∀ g ∈ allEnds (bottomClosure clasp 2 h).1.1,
      (g ∈ (bottomClosure clasp 2 h).2 0 ∨
          g ∈ ((bottomClosure clasp 2 h).2 0).map (exit (bottomClosure clasp 2 h).1.1)) ≠
        (g ∈ (bottomClosure clasp 2 h).2 1 ∨
          g ∈ ((bottomClosure clasp 2 h).2 1).map (exit (bottomClosure clasp 2 h).1.1)) := by
  decide +revert

/-- The closure of the arc with three crossings is a knot: its one component runs through all
pieces of strands of the closed word. -/
theorem length_bottomClosure_trefoil (h : IsBottomTangle trefoil 1) :
    ((bottomClosure trefoil 1 h).2 0).length = numStrands (bottomClosure trefoil 1 h).1.1 := by
  decide +revert

/-- Each component of the closed clasp runs through six of the twelve pieces of strands. -/
theorem length_bottomClosure_clasp (h : IsBottomTangle clasp 2) :
    ((bottomClosure clasp 2 h).2 0).length = 6 ∧ ((bottomClosure clasp 2 h).2 1).length = 6 ∧
      numStrands (bottomClosure clasp 2 h).1.1 = 12 := by
  decide +revert

/-! ### Orientation, framing and linking numbers -/

/-- The directions of the components of the closed clasp form an orientation of the closed
word, and both components run along it. -/
theorem isOrientation_bottomClosure_clasp (h : IsBottomTangle clasp 2) :
    IsOrientation (bottomClosure clasp 2 h).1.1
        (directions (bottomClosure clasp 2 h).1.1 (List.ofFn (bottomClosure clasp 2 h).2)) ∧
      ∀ i, ∀ g ∈ (bottomClosure clasp 2 h).2 i, along
        (directions (bottomClosure clasp 2 h).1.1 (List.ofFn (bottomClosure clasp 2 h).2)) g =
          true := by
  decide +revert

/-- With the directions of its components, the closed clasp has writhe `-2`, twice the linking
number of the two arcs of the clasp: the closure is directed and framed as the tangle. -/
theorem writhe_bottomClosure_clasp (h : IsBottomTangle clasp 2) :
    writhe (bottomClosure clasp 2 h).1.1
        (directions (bottomClosure clasp 2 h).1.1 (List.ofFn (bottomClosure clasp 2 h).2)) =
      bottomLinkingMatrix clasp 2 0 1 + bottomLinkingMatrix clasp 2 1 0 ∧
      bottomLinkingMatrix clasp 2 0 1 = -1 := by
  decide +revert

/-- With the other clasp the writhe of the closure is `2`. -/
theorem writhe_bottomClosure_claspNeg (h : IsBottomTangle claspNeg 2) :
    writhe (bottomClosure claspNeg 2 h).1.1
        (directions (bottomClosure claspNeg 2 h).1.1
          (List.ofFn (bottomClosure claspNeg 2 h).2)) = 2 := by
  decide +revert

/-- The closure of an arc with a curl is directed by its component, and its writhe is the
framing of the arc: `1` for the positive curl, `-1` for the negative curl and for the curl that
runs through a minimum, whose crossing is a `crossPos`. -/
theorem writhe_bottomClosure_curls (hk : IsBottomTangle kink 1) (hn : IsBottomTangle kinkNeg 1)
    (hc : IsBottomTangle curl 1) :
    writhe (bottomClosure kink 1 hk).1.1
        (directions (bottomClosure kink 1 hk).1.1 (List.ofFn (bottomClosure kink 1 hk).2)) =
      bottomLinkingMatrix kink 1 0 0 ∧
    writhe (bottomClosure kinkNeg 1 hn).1.1
        (directions (bottomClosure kinkNeg 1 hn).1.1 (List.ofFn (bottomClosure kinkNeg 1 hn).2)) =
      bottomLinkingMatrix kinkNeg 1 0 0 ∧
    writhe (bottomClosure curl 1 hc).1.1
        (directions (bottomClosure curl 1 hc).1.1 (List.ofFn (bottomClosure curl 1 hc).2)) =
      bottomLinkingMatrix curl 1 0 0 ∧
    IsOrientation (bottomClosure curl 1 hc).1.1
      (directions (bottomClosure curl 1 hc).1.1 (List.ofFn (bottomClosure curl 1 hc).2)) ∧
    bottomLinkingMatrix kink 1 0 0 = 1 ∧ bottomLinkingMatrix curl 1 0 0 = -1 := by
  decide +revert

/-- The closed trefoil arc, directed by its component, has writhe `-3`, the framing of the
arc. -/
theorem writhe_bottomClosure_trefoil (h : IsBottomTangle trefoil 1) :
    writhe (bottomClosure trefoil 1 h).1.1
        (directions (bottomClosure trefoil 1 h).1.1 (List.ofFn (bottomClosure trefoil 1 h).2)) =
      -3 ∧
    IsOrientation (bottomClosure trefoil 1 h).1.1
      (directions (bottomClosure trefoil 1 h).1.1 (List.ofFn (bottomClosure trefoil 1 h).2)) := by
  decide +revert

/-! ### What the closure is not -/

/-- The components are numbered from the left: the component `0` of the closed clasp is not the
circle through the right cup, and it does not meet the component `1`. -/
theorem bottomClosure_clasp_numbering (h : IsBottomTangle clasp 2) :
    (3, true, 2) ∉ (bottomClosure clasp 2 h).2 0 ∧ (3, true, 0) ∉ (bottomClosure clasp 2 h).2 1 ∧
      ∀ g ∈ (bottomClosure clasp 2 h).2 0, g ∉ (bottomClosure clasp 2 h).2 1 := by
  decide +revert

/-- A component is not run through backwards: the component `1` of the closed clasp does not
enter its cup at the right end, and if it were followed from there the directions of the two
components would give the closure the writhe `2` and not `-2`. -/
theorem bottomClosure_clasp_direction (h : IsBottomTangle clasp 2) :
    (3, true, 3) ∉ (bottomClosure clasp 2 h).2 1 ∧
      writhe (bottomClosure clasp 2 h).1.1
        (directions (bottomClosure clasp 2 h).1.1
          [(bottomClosure clasp 2 h).2 0, orbit (bottomClosure clasp 2 h).1.1 (3, true, 3)]) =
        2 := by
  decide +revert

/-- The closed word is not the word of the tangle: the clasp has four end points at the bottom,
its closure has none. -/
theorem bottomClosure_clasp_ne (h : IsBottomTangle clasp 2) :
    (bottomClosure clasp 2 h).1.1 ≠ clasp ∧ ¬ IsSliced clasp 0 0 ∧
      IsSliced (bottomClosure clasp 2 h).1.1 0 0 := by
  decide +revert

/-- Closing a word that is not a bottom tangle in the same way does not close its arcs one by
one: for two nested arcs, the strand through the left cup also runs through the right cup, so
that the two cups lie on one circle. -/
theorem orbit_closure_nested :
    ¬ IsBottomTangle [[max], [id, max, id]] 2 ∧
      (2, true, 2) ∈ orbit (closure [[max], [id, max, id]] 2) (2, true, 0) := by
  decide

end Diagram.Sliced.BottomTangleClosureSanity
