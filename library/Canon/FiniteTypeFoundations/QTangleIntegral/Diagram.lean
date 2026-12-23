import Canon.Kontsevich.Combinatorial.Diagram

/-!
# Diagrams of q-tangles

A q-tangle diagram is a stack of elementary q-tangle diagrams (`Kontsevich.Level`: a crossing, a
maximum, a minimum or a move of brackets) between a top word and a bottom word of signs.  Its
components are arcs, which end on the boundary lines, and circles.

## Main definitions

* `FiniteTypeFoundations.QTangleDecomposition X`: q-tangle diagrams with components named by `X`.
-/

namespace FiniteTypeFoundations

open Kontsevich

namespace QTangle

/-- The rows of elementary pieces drawn by a stack of levels. -/
def rows (ls : List Level) : List (List Diagram.Elementary) := ls.map fun l => l.shape.row

/-- The directions along the cuts of a stack of levels below the word `top`: the cut `0` is above
the first level and the cut `j + 1` below the level `j`; `true` stands for upwards. -/
def dirs (top : NonAssocWord Bool) (ls : List Level) : List (List Bool) :=
  (top :: ls.map Level.bottom).map Level.signList

/-- The points of all cuts of a stack of levels, the top and bottom lines included. -/
def points (top : NonAssocWord Bool) (ls : List Level) : List (ℕ × ℕ) :=
  Level.cutPoints (dirs top ls) (ls.length + 1)

/-- The direction at a point `(j, i)` of a stack: `true` for upwards at the point number `i`,
from the left, of the cut `j`. -/
def isUp (top : NonAssocWord Bool) (ls : List Level) (s : ℕ × ℕ) : Bool :=
  ((dirs top ls).getD s.1 []).getD s.2 false

/-- The point on a cut at which a strand leaves the row `j` through its end `e`: on the cut `j`
for a top end, on the cut `j + 1` for a bottom end. -/
def exitPoint (j : ℕ) (e : Bool × ℕ) : ℕ × ℕ := (if e.1 then j else j + 1, e.2)

/-- The point of a cut that follows `s` along its strand, in the direction of the strand: a
strand directed downwards runs through the row below the cut, one directed upwards through the
row above it.  There is none where a strand leaves the picture. -/
def next? (top : NonAssocWord Bool) (ls : List Level) (s : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if isUp top ls s then
    if s.1 = 0 then none
    else some (exitPoint (s.1 - 1)
      (Diagram.simpleThrough ((rows ls).getD (s.1 - 1) []) (false, s.2)))
  else if s.1 < ls.length then
    some (exitPoint s.1 (Diagram.simpleThrough ((rows ls).getD s.1 []) (true, s.2)))
  else none

/-- Whether a strand enters the picture at the point `s`: it is on the top line and directed
downwards or on the bottom line and directed upwards. -/
def enters (top : NonAssocWord Bool) (ls : List Level) (s : ℕ × ℕ) : Bool :=
  (decide (s.1 = 0) && !isUp top ls s) || (decide (s.1 = ls.length) && isUp top ls s)

end QTangle

/-- A **parenthesized decomposition of a q-tangle diagram, with named components**, rather than
the q-tangle diagram itself: a product of elementary q-tangle diagrams (`Kontsevich.Level`) with
brackets chosen on every cut, the form from which the combinatorial integral of a parenthesized
tangle is computed.  The levels are stacked between a top word and a bottom word in the letters
`+`, `-` with brackets so that neighbours share their word; the letter `+` stands for a point at
which the tangle runs downwards and `-` for one at which it runs upwards.  The components are
named by `X`, and `closed x` says whether `x` is a circle or an arc.  `walk x` lists the points of the cuts through
which `x` passes in the direction of the tangle: for an arc from the end at which it enters to
the one at which it leaves, for a circle once around from its highest, then leftmost, downward
point.  Cuts are numbered from the top and points from the left, from `0`, and every component
meets a cut.  A drawn tangle with two words is `TangleB.QDiagram`; `QTangleDecomposition.Presents`
relates the two.

See more: cdm-vassiliev-book p.301
See more: cdm-vassiliev-book p.304
Convention: the passage's decomposition `T = T₁ ⋯ Tₙ` with brackets on each `Tᵢ`; `T` is the product of the levels, up to isotopy given by `Presents`; each factor is one elementary piece or one move of brackets; with no factor `T` is trivial; `false` is `+`; components are named. -/
structure QTangleDecomposition (X : Type) where
  /-- The elementary q-tangle diagrams, from the top down. -/
  levels : List Level
  /-- The word on the top line. -/
  top : NonAssocWord Bool
  /-- The word on the bottom line. -/
  bottom : NonAssocWord Bool
  /-- Neighbouring levels share their word, and the outer ones are the top and bottom words. -/
  joins : levels.map Level.top ++ [bottom] = top :: levels.map Level.bottom
  /-- Whether a component is a circle. -/
  closed : X → Bool
  /-- The points of the cuts along each component. -/
  walk : X → List (ℕ × ℕ)
  /-- A component passes through points of cuts only, each of them once. -/
  walk_nodup : ∀ x, (walk x).Nodup ∧ ∀ s ∈ walk x, s ∈ QTangle.points top levels
  /-- Every point of a cut lies on exactly one component. -/
  covers : ∀ s ∈ QTangle.points top levels, ∃! x, s ∈ walk x
  /-- Every component meets a cut. -/
  walk_ne_nil : ∀ x, walk x ≠ []
  /-- An arc runs from an end of the picture to an end of the picture. -/
  walk_arc : ∀ x, closed x = false → QTangle.enters top levels ((walk x).headD (0, 0)) = true ∧
    (walk x).map (QTangle.next? top levels) = (walk x).tail.map some ++ [none]
  /-- A circle closes up. -/
  walk_circle : ∀ x, closed x = true →
    (walk x).map (QTangle.next? top levels) = ((walk x).rotate 1).map some
  /-- The list of a circle begins at its first downward point. -/
  walk_start : ∀ x, closed x = true → Level.StartsFirst (QTangle.dirs top levels) (walk x)

namespace QTangleDecomposition

variable {X : Type} (D : QTangleDecomposition X)

/-- The short strands of a diagram, one at each point of a cut. -/
abbrev Strand : Type := {s : ℕ × ℕ // s ∈ QTangle.points D.top D.levels}

/-- The direction at a point of a cut: `true` for upwards. -/
def isUp (s : ℕ × ℕ) : Bool := QTangle.isUp D.top D.levels s

/-- The component through a point of a cut. -/
noncomputable def componentOf (s : D.Strand) : X :=
  Classical.choose (D.covers s.1 s.2).exists

/-- The component through a point is the one whose list contains it. -/
theorem componentOf_eq_iff (s : D.Strand) (x : X) : D.componentOf s = x ↔ s.1 ∈ D.walk x := by
  constructor
  · rintro rfl
    exact Classical.choose_spec (D.covers s.1 s.2).exists
  · exact fun h => (D.covers s.1 s.2).unique (Classical.choose_spec (D.covers s.1 s.2).exists) h

/-- The number of minima of the component `x`. -/
def numMinima (x : X) : ℕ :=
  (List.finRange D.levels.length).countP fun j =>
    match D.levels[j].shape with
    | .cup _ i => decide (((j : ℕ), i) ∈ D.walk x)
    | _ => false

end QTangleDecomposition

end FiniteTypeFoundations
