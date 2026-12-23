import Canon.Tangle.PlanarDiagram
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange

/-!
# Marked tangle diagrams

Khovanov and Rozansky place marks on a tangle diagram, at least one on every segment between two
crossings; the end points of the diagram count as marks too.  The marks cut the diagram, away from
its crossings, into oriented arcs from one mark to the next.  A circle without crossings is not
required to carry a mark: in the complex of factorizations of a marked diagram each markless
circle contributes the factor `A⟨1⟩` of a circle in place of factors of arcs.

## Main definitions

* `KhovanovRozansky.Marking`: a placement of marks on a tangle diagram.
* `KhovanovRozansky.Marking.Mark`: the set `m(D)` of marks of a marked oriented diagram, the end
  points of the diagram included.
* `KhovanovRozansky.Marking.nearMark`: the mark next to a crossing, or to an end point, along a
  strand.
* `KhovanovRozansky.Marking.arcs`: the arcs between consecutive marks.
* `KhovanovRozansky.Marking.minimal`: the marking with one mark on every segment between two
  crossings and no other mark.
-/

namespace KhovanovRozansky

variable {a b : ℕ}

/-- A marking of a tangle diagram: some marks are placed on the diagram, away from its crossings,
so that every segment of the diagram between two crossings carries at least one mark.  The end
points of the diagram are marks as well; they are not counted here.

The number `marks d` counts the marks in the interior of the segment of the diagram at the dart
`d`, the same number from both ends of the segment, and `loopMarks l` counts the marks on the
`l`-th closed component without crossings.  The rule of page 81 speaks of segments bounded by
crossings only.  A segment that ends at an end point of the diagram has that end point as a mark,
and a closed component without crossings may carry no mark: page 82 allows such circles and gives
each of them the factor `A⟨1⟩` in the complex of the diagram.

See more: khovanov-rozansky-matrix-factorizations-i p.81
See more: khovanov-rozansky-matrix-factorizations-i p.82
Convention: only the number of marks on each segment is recorded, as positions along a segment do not matter; the end points of the diagram, which the source counts as marks, are added in `KhovanovRozansky.Marking.Mark`; a crossingless circle may carry no mark, as p.82's crossingless markless circles do.
-/
structure Marking (D : TangleB.PD a b) where
  /-- The number of marks in the interior of the segment of the diagram at a dart. -/
  marks : D.Dart → ℕ
  /-- Both ends of a segment see the same marks. -/
  marks_edge : ∀ d, marks (D.edge d) = marks d
  /-- A segment between two crossings carries a mark. -/
  marks_pos : ∀ x y, D.edge (Sum.inl x) = Sum.inl y → 0 < marks (Sum.inl x)
  /-- The number of marks on each closed component without crossings; it may be zero. -/
  loopMarks : Fin D.loops → ℕ

/-- All darts of a diagram, in a fixed order: the four ends at each crossing, then the end points
on the bottom line, then those on the top line. -/
def allDarts (D : TangleB.PD a b) : List D.Dart :=
  (List.ofFn fun c : Fin D.numCrossings =>
    [(Sum.inl (c, 0) : D.Dart), Sum.inl (c, 1), Sum.inl (c, 2), Sum.inl (c, 3)]).flatten ++
  List.ofFn (fun i : Fin a => (Sum.inr (Sum.inl i) : D.Dart)) ++
  List.ofFn (fun j : Fin b => (Sum.inr (Sum.inr j) : D.Dart))

/-- The position `j` at the crossing `c` of an oriented diagram for which the strands are directed
away from `c` at the darts `(c, j)` and `(c, j + 1)`, and so towards `c` at `(c, j + 2)` and
`(c, j + 3)`.  Seen with both strands pointing upwards, `(c, j)` is the upper right end,
`(c, j + 1)` the upper left, `(c, j + 2)` the lower left and `(c, j + 3)` the lower right end. -/
def outIndex {D : TangleB.PD a b} (o : D.Orientation) (c : D.Crossing) : ZMod 4 :=
  if o.out (Sum.inl (c, 0)) = true then (if o.out (Sum.inl (c, 1)) = true then 0 else 3)
  else (if o.out (Sum.inl (c, 1)) = true then 1 else 2)

namespace Marking

variable {D : TangleB.PD a b} (m : Marking D) (o : D.Orientation)

/-- The marking with the fewest marks: one mark on every segment between two crossings, and no
mark elsewhere. -/
def minimal (D : TangleB.PD a b) : Marking D where
  marks d := if d.isLeft = true ∧ (D.edge d).isLeft = true then 1 else 0
  marks_edge d := by
    rw [D.edge_edge]
    simp only [and_comm]
  marks_pos x y h := by simp [h]
  loopMarks _ := 0

/-- The set `m(D)` of marks of a marked oriented diagram: the end points of the diagram, the marks
in the interior of each oriented segment, numbered along the segment from the dart `e` at which
it starts, and the marks on each closed component without crossings, numbered along the
component. -/
abbrev Mark : Type :=
  (Fin a ⊕ Fin b) ⊕ ((Σ e : {d : D.Dart // o.out d = true}, Fin (m.marks e.1))
    ⊕ (Σ l : Fin D.loops, Fin (m.loopMarks l)))

/-- The mark at an end point of the diagram. -/
def boundaryMark (p : Fin a ⊕ Fin b) : m.Mark o :=
  Sum.inl p

/-- The `r`-th mark in the interior of the oriented segment of the diagram that starts at the
dart `e`. -/
def arcMark (e : {d : D.Dart // o.out d = true}) (r : Fin (m.marks e.1)) : m.Mark o :=
  Sum.inr (Sum.inl ⟨e, r⟩)

/-- The `r`-th mark on the closed component `l` without crossings. -/
def loopMark (l : Fin D.loops) (r : Fin (m.loopMarks l)) : m.Mark o :=
  Sum.inr (Sum.inr ⟨l, r⟩)

/-- The marks on the oriented segment of the diagram that starts at the dart `e`, in the order in
which the segment meets them: the end point at which it starts, if it starts at one, the marks in
its interior, and the end point at which it ends, if it ends at one. -/
def arcMarks (e : {d : D.Dart // o.out d = true}) : List (m.Mark o) :=
  (match e.1 with
    | Sum.inr p => [m.boundaryMark o p]
    | Sum.inl _ => []) ++
  List.ofFn (m.arcMark o e) ++
  (match D.edge e.1 with
    | Sum.inr p => [m.boundaryMark o p]
    | Sum.inl _ => [])

/-- Every oriented segment of a marked diagram carries a mark, an end point of the diagram
counting as one. -/
theorem arcMarks_ne_nil (e : {d : D.Dart // o.out d = true}) : m.arcMarks o e ≠ [] := by
  obtain ⟨d, hd⟩ := e
  unfold arcMarks
  cases d with
  | inr p => simp
  | inl x =>
    cases h : D.edge (Sum.inl x) with
    | inr p => simp
    | inl y =>
      have hpos := m.marks_pos x y h
      simp only [List.nil_append, List.append_nil, ne_eq, List.ofFn_eq_nil_iff]
      omega

/-- The first mark on the oriented segment that starts at the dart `e`. -/
def firstMark (e : {d : D.Dart // o.out d = true}) : m.Mark o :=
  (m.arcMarks o e).head (m.arcMarks_ne_nil o e)

/-- The last mark on the oriented segment that starts at the dart `e`. -/
def lastMark (e : {d : D.Dart // o.out d = true}) : m.Mark o :=
  (m.arcMarks o e).getLast (m.arcMarks_ne_nil o e)

/-- The mark next to the dart `d` on its segment: the first mark of the segment if the segment
starts at `d`, the last one if it ends there.  For an end point of the diagram this is the end
point itself. -/
def nearMark (d : D.Dart) : m.Mark o :=
  if h : o.out d = true then m.firstMark o ⟨d, h⟩
  else m.lastMark o ⟨D.edge d, by rw [o.out_edge]; simpa using h⟩

/-- The arcs into which the marks cut the oriented segment that starts at the dart `d`, each
written as the pair of the mark at which it starts and the mark at which it ends; there are none
if the segment does not start at `d`. -/
def arcsAt (d : D.Dart) : List (m.Mark o × m.Mark o) :=
  if h : o.out d = true then (m.arcMarks o ⟨d, h⟩).zip (m.arcMarks o ⟨d, h⟩).tail else []

/-- The arcs into which the marks cut the closed component `l` without crossings: one from each
mark to the next, the last mark being followed by the first.  A single mark gives one arc from
this mark to itself, and no mark gives no arc. -/
def loopArcs (l : Fin D.loops) : List (m.Mark o × m.Mark o) :=
  List.ofFn fun r : Fin (m.loopMarks l) => (m.loopMark o l r, m.loopMark o l (finRotate _ r))

/-- The arcs of a marked oriented diagram: the oriented pieces into which the marks cut the
diagram away from its crossings, each written as the pair `(j, i)` of the mark `j` at which it
starts and the mark `i` at which it ends. -/
def arcs : List (m.Mark o × m.Mark o) :=
  (allDarts D).flatMap (m.arcsAt o) ++ (List.ofFn (m.loopArcs o)).flatten

/-- The closed components without crossings that carry no mark. -/
def marklessLoops : List (Fin D.loops) :=
  (List.finRange D.loops).filter fun l => m.loopMarks l = 0

end Marking

end KhovanovRozansky
