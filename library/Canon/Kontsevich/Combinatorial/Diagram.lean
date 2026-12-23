/-
Decomposed parenthesised diagrams of framed oriented links.
-/
import Canon.Diagram.Sliced
import Canon.Knot.IntFramed
import Canon.Lemmas.Tangle.ClosedLink
import Canon.Lemmas.Tangle.MorseWord
import Canon.Topology.Knot.Kontsevich.Word

/-!
# Decomposed parenthesised diagrams of framed links

A planar diagram of an oriented link is cut by horizontal lines into levels.  Every level has
vertical strands and at most one of: a crossing of two neighbouring strands, a maximum, a minimum.
The points on every cut are bracketed.  The two points of a crossing, a maximum or a minimum form
an innermost pair, and a level of vertical strands only moves one pair of brackets,
`A (B C) ↔ (A B) C`.  A level carries a word of signs on each of its two cuts, the directions of
the strands through the points with their brackets, and neighbouring levels share this word.

## Main definitions

* `Kontsevich.Level`: the levels, that is the elementary q-tangle diagrams, with the signed words
  on their two cuts.
* `Kontsevich.ParenthesizedDiagram k`: the decomposed, parenthesised diagrams of oriented links
  with `k` numbered components.
* `Kontsevich.ParenthesizedDiagram.selfWrithe`: the blackboard framing of a component.
* `Kontsevich.ParenthesizedDiagram.Draws`: the picture of a diagram is the projection of a
  closed tangle in a box.
* `Kontsevich.ParenthesizedDiagram.Presents`: a diagram presents a framed oriented link.
* `Kontsevich.ParenthesizedDiagram.hump`: the hump.
-/

open scoped Manifold ContDiff
open Diagram (Elementary)
open Autonomous.WordCat (Slab Gen)

namespace Kontsevich

namespace Level

/-- A word of points with a marked place: a tree `t` and the place `i < t.length` of one of its
leaves, counted from `0`.  `NonAssocWord.substAt v t i` is that word with the sub-word `v` at the
place. -/
abbrev Marked : Type := (t : FreeMagma Unit) × {i : ℕ // i < t.length}

/-- The kind of a level and its place among the brackets: a crossing, a maximum, a minimum, or a
move of brackets with its three sub-words.  See `Shape.crossing`, `Shape.cap`, `Shape.cup` and
`Shape.move`. -/
def Shape : Type :=
  (Bool × Marked) ⊕ Marked ⊕ Marked ⊕
    (Bool × Marked × FreeMagma Unit × FreeMagma Unit × FreeMagma Unit)

namespace Shape

/-- `crossing positive t i`: both cuts carry `t` with the pair `(x x)` at the place; the two
strands of the pair cross, the one from the bottom left to the top right passing over when
`positive` is true. -/
@[match_pattern] abbrev crossing (positive : Bool) (t : FreeMagma Unit) (i : ℕ)
    {hi : i < t.length} : Shape :=
  Sum.inl (positive, ⟨t, i, hi⟩)

/-- `cap t i`: a maximum; the cut below carries `t` with the pair `(x x)` at the place, the cut
above carries `t` with the place deleted. -/
@[match_pattern] abbrev cap (t : FreeMagma Unit) (i : ℕ) {hi : i < t.length} : Shape :=
  Sum.inr (Sum.inl ⟨t, i, hi⟩)

/-- `cup t i`: a minimum; the same as a maximum with the two cuts exchanged. -/
@[match_pattern] abbrev cup (t : FreeMagma Unit) (i : ℕ) {hi : i < t.length} : Shape :=
  Sum.inr (Sum.inr (Sum.inl ⟨t, i, hi⟩))

/-- `move reverse t i A B C`: vertical strands only; for `reverse = false` the cut above carries
`t` with `A (B C)` at the place and the cut below `t` with `(A B) C`; for `reverse = true` the
cuts are exchanged. -/
@[match_pattern] abbrev move (reverse : Bool) (t : FreeMagma Unit) (i : ℕ)
    (A B C : FreeMagma Unit) {hi : i < t.length} : Shape :=
  Sum.inr (Sum.inr (Sum.inr (reverse, ⟨t, i, hi⟩, A, B, C)))

/-- Case analysis on the four kinds of levels. -/
@[cases_eliminator]
theorem kind_cases {motive : Shape → Prop}
    (crossing : ∀ positive t i {hi}, motive (crossing positive t i (hi := hi)))
    (cap : ∀ t i {hi}, motive (cap t i (hi := hi)))
    (cup : ∀ t i {hi}, motive (cup t i (hi := hi)))
    (move : ∀ reverse t i A B C {hi}, motive (move reverse t i A B C (hi := hi))) :
    ∀ l, motive l
  | .crossing .. => crossing ..
  | .cap .. => cap ..
  | .cup .. => cup ..
  | .move .. => move ..

/-- The innermost pair `(x x)`. -/
def pair : NonAssocWord Unit := NonAssocWord.of () * NonAssocWord.of ()

/-- The word `A (B C)`. -/
def rightWord (A B C : FreeMagma Unit) : NonAssocWord Unit :=
  ((A * (B * C) : FreeMagma Unit) : WithOne (FreeMagma Unit))

/-- The word `(A B) C`. -/
def leftWord (A B C : FreeMagma Unit) : NonAssocWord Unit :=
  ((A * B * C : FreeMagma Unit) : WithOne (FreeMagma Unit))

/-- The bracketing of the cut above a level. -/
def above : Shape → NonAssocWord Unit
  | crossing _ t i => NonAssocWord.substAt pair t i
  | cap t i => NonAssocWord.substAt 1 t i
  | cup t i => NonAssocWord.substAt pair t i
  | move rev t i A B C =>
    NonAssocWord.substAt (if rev then leftWord A B C else rightWord A B C) t i

/-- The bracketing of the cut below a level. -/
def below : Shape → NonAssocWord Unit
  | crossing _ t i => NonAssocWord.substAt pair t i
  | cap t i => NonAssocWord.substAt pair t i
  | cup t i => NonAssocWord.substAt 1 t i
  | move rev t i A B C =>
    NonAssocWord.substAt (if rev then rightWord A B C else leftWord A B C) t i

/-- The number of points on the cut above a level. -/
def width (l : Shape) : ℕ := NonAssocWord.length l.above

/-- The row of elementary pieces that a level draws. -/
def row : Shape → List Elementary
  | crossing pos t i =>
    List.replicate i .id ++ [if pos then .crossPos else .crossNeg] ++
      List.replicate (t.length - 1 - i) .id
  | cap t i => List.replicate i .id ++ [.max] ++ List.replicate (t.length - 1 - i) .id
  | cup t i => List.replicate i .id ++ [.min] ++ List.replicate (t.length - 1 - i) .id
  | l@(move ..) => List.replicate l.width .id

end Shape

/-- The bracketing of a word of signs. -/
def unsigned (w : NonAssocWord Bool) : NonAssocWord Unit :=
  WithOne.map (FreeMagma.map fun _ => ()) w

/-- The signs of a word, from left to right. -/
def signList (w : NonAssocWord Bool) : List Bool :=
  FreeMonoid.toList (NonAssocWord.toFreeMonoid w)

end Level

/-- A **level** of a decomposed parenthesised diagram: an elementary q-tangle diagram.  It has
vertical strands and either one crossing of two neighbouring strands, one maximum or one minimum,
whose two points form an innermost pair of brackets, or one move of brackets `A (B C) ↔ (A B) C`.
Each of its two cuts carries a word of signs, the letters being the directions of the strands
through the points and the brackets those of the cut; the directions fit the pieces, so the
strands of a crossing keep theirs and the two ends of a maximum or a minimum are opposite.

See more: le-murakami-universal-vk p.6
See more: le-murakami-universal-vk p.7
Convention: one piece or one move to a level, as in the source; the picture is recorded as a row of elementary pieces, of positive type when the strand from the bottom left passes over; the sign `true` is upwards, the source's minus; every reversal of strands is allowed. -/
structure Level : Type where
  /-- The piece or move, with its place among the brackets. -/
  shape : Level.Shape
  /-- The word of signs on the cut above. -/
  top : NonAssocWord Bool
  /-- The word of signs on the cut below. -/
  bottom : NonAssocWord Bool
  /-- The word above has the brackets of the cut above. -/
  unsigned_top : Level.unsigned top = shape.above
  /-- The word below has the brackets of the cut below. -/
  unsigned_bottom : Level.unsigned bottom = shape.below
  /-- The directions fit the pieces. -/
  oriented :
    Diagram.Sliced.orientedRow shape.row (Level.signList top) (Level.signList bottom) = true

namespace Level

/-- The point on a cut through which a strand passes when it enters a piece at the end `g` of a
row: the cut above the row for a top end and the cut below it for a bottom end, with the number
of the point from the left.  Cuts are numbered from `0`, at the top. -/
def cutPoint (g : ℕ × Bool × ℕ) : ℕ × ℕ := (if g.2.1 then g.1 else g.1 + 1, g.2.2)

/-- All points on the cuts above the levels of a diagram, from the directions `dirs` of the
strands along the cuts and the number `n` of levels. -/
def cutPoints (dirs : List (List Bool)) (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j => (List.range (dirs.getD j []).length).map (Prod.mk j)

/-- The levels `ls`, from the top down, make up a product of elementary q-tangle diagrams with
the word `u` on its top line and the word `v` on its bottom line: each level has on top the word,
brackets and signs, that the one above has at the bottom. -/
abbrev IsProduct (u : NonAssocWord Bool) (ls : List Level) (v : NonAssocWord Bool) : Prop :=
  ls.map top ++ [v] = u :: ls.map bottom

/-- The pictures of a list of levels. -/
def shapes (ls : List Level) : List Shape := ls.map shape

/-- The directions along the cuts of a list of levels that ends at an empty cut. -/
def dirsOf (ls : List Level) : List (List Bool) := ls.map (fun l => signList l.top) ++ [[]]

/-- The list `w` of the points of a component begins at the first of its points at which the
component runs downwards, with the cuts taken from the top and the points of a cut from the left,
the directions along the cuts being `dirs`. -/
abbrev StartsFirst (dirs : List (List Bool)) (w : List (ℕ × ℕ)) : Prop :=
  ∀ y ∈ w, (dirs.getD y.1 []).getD y.2 false = false →
    (dirs.getD (w.headD y).1 []).getD (w.headD y).2 false = false ∧
      ((w.headD y).1 < y.1 ∨ (w.headD y).1 = y.1 ∧ (w.headD y).2 ≤ y.2)

end Level

/-- A **decomposed, parenthesised diagram** of an oriented link with `k` numbered components.
`slices` lists the levels from the top down.  They make up a product of elementary q-tangle
diagrams with the empty word on both outer lines: consecutive levels share the word of signs of
the cut between them, the same brackets and the same directions.  `walk c` lists the points of the cuts passed by the component
`c` when it is followed once round in its direction; the components pass once through every point
of every cut, and every component passes through at least one.  No base point is chosen: `walk c`
begins at the first downward point of the component, so the levels and the numbering of the
components determine the diagram.

See more: le-murakami-universal-vk p.6
See more: cdm-vassiliev-book p.301
Convention: links only, so the outer cuts are empty; a level has one piece other than vertical strands, or none and one move of brackets; cuts run downwards, points from the left, from `0`; components are numbered, and `walk c` begins by rule at the highest, then leftmost, downward point of `c`. -/
structure ParenthesizedDiagram (k : ℕ) where
  /-- The levels, from the top down. -/
  slices : List Level
  /-- The points of the cuts through which each component runs, in the order of its
  direction. -/
  walk : Fin k → List (ℕ × ℕ)
  /-- The outer cuts are empty and consecutive levels share their word of signs. -/
  joins : Level.IsProduct 1 slices 1
  /-- The list of a component is got by following the pieces from an end at which the component
  enters, in its direction. -/
  walk_follows : ∀ c, ∃ g : ℕ × Bool × ℕ,
    Diagram.Sliced.along (Level.dirsOf slices) g = true ∧
    (Diagram.Sliced.orbit ((Level.shapes slices).map Level.Shape.row) g).map Level.cutPoint = walk c
  /-- Every point of a cut lies on exactly one component, once. -/
  exhausts : (List.ofFn walk).flatten.Perm
    (Level.cutPoints (Level.dirsOf slices) (Level.shapes slices).length)
  /-- Every component passes through a point of a cut. -/
  walk_ne_nil : ∀ c, walk c ≠ []
  /-- The list of a component begins at its first downward point. -/
  walk_start : ∀ c, Level.StartsFirst (Level.dirsOf slices) (walk c)

namespace ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The pictures of the levels, from the top down. -/
def levels : List Level.Shape := Level.shapes D.slices

/-- The directions of the strands along the cuts, `true` for upwards. -/
def dirs : List (List Bool) := Level.dirsOf D.slices

/-- Consecutive levels share their bracketing and the outer cuts are empty. -/
theorem brackets : D.levels.map Level.Shape.above ++ [1] = 1 :: D.levels.map Level.Shape.below := by
  have h := congrArg (List.map Level.unsigned) D.joins
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map] at h
  have e1 : D.slices.map (Level.unsigned ∘ Level.top) = D.levels.map Level.Shape.above := by
    simp [levels, Level.shapes, Function.comp_def, fun l : Level => l.unsigned_top]
  have e2 : D.slices.map (Level.unsigned ∘ Level.bottom) = D.levels.map Level.Shape.below := by
    simp [levels, Level.shapes, Function.comp_def, fun l : Level => l.unsigned_bottom]
  rw [e1, e2] at h
  simpa [Level.unsigned] using h

/-- Every piece is directed consistently. -/
theorem isOrientation : Diagram.Sliced.IsOrientation (D.levels.map Level.Shape.row) D.dirs := by
  have key : ∀ ls : List Level,
      (ls.map Level.top ++ [1]).tail = ls.map Level.bottom →
      Diagram.Sliced.IsOrientation ((Level.shapes ls).map Level.Shape.row) (Level.dirsOf ls) := by
    intro ls
    induction ls with
    | nil => intro _; trivial
    | cons l r ih =>
      intro h
      cases r with
      | nil =>
        have hb : (1 : NonAssocWord Bool) = l.bottom := by simpa using h
        have := l.oriented
        rw [← hb] at this
        exact ⟨this, trivial⟩
      | cons m r =>
        simp only [List.map_cons, List.cons_append, List.tail_cons, List.cons.injEq] at h
        have := l.oriented
        rw [← h.1] at this
        exact ⟨this, ih h.2⟩
  exact key D.slices (by rw [D.joins]; rfl)

/-- The list of a component is got by following the pieces from an end at which it enters. -/
theorem walk_eq : ∀ c, ∃ g : ℕ × Bool × ℕ, Diagram.Sliced.along D.dirs g = true ∧
    (Diagram.Sliced.orbit (D.levels.map Level.Shape.row) g).map Level.cutPoint = D.walk c :=
  D.walk_follows

/-- Every point of a cut lies on exactly one component, once. -/
theorem covers : (List.ofFn D.walk).flatten.Perm (Level.cutPoints D.dirs D.levels.length) :=
  D.exhausts

/-- The rows of elementary pieces of a diagram: the picture without brackets. -/
def rows : List (List Elementary) := D.levels.map Level.Shape.row

/-- The short strands of a diagram, one through each point of the cuts. -/
abbrev Strand : Type := {x : ℕ × ℕ // x ∈ Level.cutPoints D.dirs D.levels.length}

/-- The direction of the strand at a point of a cut: `true` for upwards. -/
def isUp (x : ℕ × ℕ) : Bool := (D.dirs.getD x.1 []).getD x.2 false

/-- The contribution of the level `j` to the self-writhe of the component `c`: the sign of the
crossing of that level when both its strands belong to `c`. -/
def selfSign (c : Fin k) (j : ℕ) : Level.Shape → ℤ
  | .crossing pos _ i =>
    if (j, i) ∈ D.walk c ∧ (j, i + 1) ∈ D.walk c then
      (if pos then 1 else -1) * (if D.isUp (j, i) = D.isUp (j, i + 1) then 1 else -1)
    else 0
  | _ => 0

/-- The blackboard framing of the component `c`: the sum of the signs of the crossings at which
`c` crosses itself. -/
def selfWrithe (c : Fin k) : ℤ :=
  (List.ofFn fun j : Fin D.levels.length => D.selfSign c j D.levels[j]).sum

/-- The directions of the strands at the points of the cut `j`, from left to right, in the signs
of tangle diagrams, where `true` stands for a strand directed downwards. -/
def signs (j : ℕ) : List Bool := (D.dirs.getD j []).map not

/-- The slab of a tangle diagram that the level `j` draws: the crossing, the maximum or the
minimum with its strands and their signs on both sides, and nothing for a move of brackets. -/
def slab (j : ℕ) : Level.Shape → Option (Slab TangleB.RibbonCat.sig)
  | .crossing pos _ i =>
    some ⟨(D.signs j).take i, .box (pos, !D.isUp (j + 1, i), !D.isUp (j + 1, i + 1)),
      (D.signs j).drop (i + 2)⟩
  | .cap _ i => some ⟨(D.signs j).take i, .cap (D.isUp (j + 1, i)), (D.signs j).drop i⟩
  | .cup _ i =>
    some ⟨(D.signs (j + 1)).take i, .cup (!D.isUp (j, i)), (D.signs (j + 1)).drop i⟩
  | .move .. => none

/-- The picture of `D` is the diagram of the closed tangle `T`, seen from negative `y`: heights
`z 0 > z 1 > ⋯` cut the tangle, which lies strictly between the outer two, so that the level
`z j` is regular and carries the points of the cut `j` with their directions, the window below it
reads as the level `j` of `D`, and the `i`-th point from the left at the height `z j` is on the
closed curve `c` when the component `c` of `D` runs through the point `i` of the cut `j`. -/
def Draws (T : TangleB 0 k) : Prop :=
  ∃ z : ℕ → ℝ,
    (∀ j ∈ Set.Iio D.levels.length, z (j + 1) < z j) ∧
    (∀ p ∈ T.carrier, z D.levels.length < p.2.2 ∧ p.2.2 < z 0) ∧
    ∀ j : Fin D.levels.length,
      T.IsLevelWord 0 T.width (z j) (D.signs j) ∧
      T.IsWordIn 0 T.width (z (j + 1)) (z j) [] (D.slab j D.levels[j]).toList ∧
      ∀ c i, ((j : ℕ), i) ∈ D.walk c →
        ∃ p ∈ Set.range (T.circle c), p.2.2 = z j ∧
          {q ∈ T.carrier | q.2.2 = z j ∧ q.1 < p.1}.ncard = i

/-- The diagram `D` **presents** the framed oriented link `L`, with its blackboard framing: up
to isotopy, the link underlying `L` has the picture of `D` as its projection to a vertical plane,
component by component and with the same directions, and the framing of every component of `L`
is the self-writhe of that component of `D`.

See more: cdm-vassiliev-book p.32
See more: le-murakami-universal-vk p.6
Convention: a framing is an integer, the self-linking number, as in `Knot.IntFramedLink`; the point `(x, y, z)` has `x` to the right and `z` upwards, the plane is seen from negative `y`, and the projected link is recorded as a closed tangle in a box, in general position with respect to the height. -/
def Presents (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) : Prop :=
  (∀ c, L.framing c = D.selfWrithe c) ∧
    ∃ (T : TangleB 0 k) (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      D.Draws T ∧
      (∀ c t, L' c t =
        !₂[(T.circleLink c t).1, (T.circleLink c t).2.1, (T.circleLink c t).2.2]) ∧
      L.toLink.IsotopicB L'

/-- The hump `H`: the planar unknot with two maxima and two minima, directed upwards along its
left side.  The second maximum is born on the right of the first one as the innermost pair of
`x (x (x x))`, one move brings the brackets to `x ((x x) x)`, and the two middle points meet in a
minimum. -/
def hump : ParenthesizedDiagram 1 where
  slices :=
    let p : NonAssocWord Bool := .of true * .of false
    let q : NonAssocWord Bool := .of true * (.of false * (.of true * .of false))
    let r : NonAssocWord Bool := .of true * (.of false * .of true * .of false)
    [⟨.cap (.of ()) 0 (hi := by decide), 1, p, rfl, rfl, by decide⟩,
      ⟨.cap (.of () * (.of () * .of ())) 2 (hi := by decide), p, q, rfl, rfl, by decide⟩,
      ⟨.move false (.of () * .of ()) 1 (.of ()) (.of ()) (.of ()) (hi := by decide), q, r,
        rfl, rfl, by decide⟩,
      ⟨.cup (.of () * (.of () * .of ())) 1 (hi := by decide), r, p, rfl, rfl, by decide⟩,
      ⟨.cup (.of ()) 0 (hi := by decide), p, 1, rfl, rfl, by decide⟩]
  walk := fun _ =>
    [(1, 1), (2, 1), (3, 1), (3, 2), (2, 2), (2, 3), (3, 3), (4, 1), (4, 0), (3, 0), (2, 0), (1, 0)]
  joins := rfl
  walk_follows := fun _ => ⟨(1, true, 1), by decide, by decide⟩
  exhausts := by decide
  walk_ne_nil := by decide
  walk_start := by decide

end ParenthesizedDiagram

end Kontsevich
