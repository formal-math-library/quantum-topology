/-
Arc tables of standard link diagrams.
-/
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Prod

/-!
# Arc tables of standard link diagrams

A diagram with `n` crossings has `4 n` darts, the pairs `(c, i)` of a crossing `c : Fin n` and a
position `i : ZMod 4` counted counterclockwise around `c`.  Its arcs are recorded by the involution
of the darts that exchanges the two ends of every arc.  This file lists these involutions for a few
standard diagrams, and proves for each that it is an involution without fixed points.  The tables
do not depend on the type of diagrams, so that tests of every layer can use them.

The tables of the knots with three or more crossings are read from planar diagram codes: the
symbol `X[a, b, c, d]` of a crossing lists the labels of the arcs at its darts `0`, `1`, `2`, `3`.
-/

namespace Diagram

namespace Example

/-- The arcs of the diagram of the unknot with one crossing: one arc joins the darts `0` and `1`,
the other the darts `2` and `3`. -/
def kinkEdge : Fin 1 × ZMod 4 → Fin 1 × ZMod 4
  | (0, 0) => (0, 1)
  | (0, 1) => (0, 0)
  | (0, 2) => (0, 3)
  | (0, 3) => (0, 2)

/-- `kinkEdge` exchanges the two ends of every arc. -/
theorem kinkEdge_edge : ∀ d, kinkEdge (kinkEdge d) = d := by decide

/-- The two ends of an arc of `kinkEdge` are different darts. -/
theorem kinkEdge_ne : ∀ d, kinkEdge d ≠ d := by decide

/-- The arcs of the standard diagram of the Hopf link with two crossings. -/
def hopfEdge : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (0, 0) => (1, 3)
  | (0, 1) => (1, 2)
  | (0, 2) => (1, 1)
  | (0, 3) => (1, 0)
  | (1, 0) => (0, 3)
  | (1, 1) => (0, 2)
  | (1, 2) => (0, 1)
  | (1, 3) => (0, 0)

/-- `hopfEdge` exchanges the two ends of every arc. -/
theorem hopfEdge_edge : ∀ d, hopfEdge (hopfEdge d) = d := by decide

/-- The two ends of an arc of `hopfEdge` are different darts. -/
theorem hopfEdge_ne : ∀ d, hopfEdge d ≠ d := by decide

/-- The arcs of the diagram of the unknot obtained from a round circle by pushing one arc across
another: two crossings, the same strand on top at both. -/
def twoCrossingUnknotEdge : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (0, 0) => (1, 2)
  | (0, 1) => (1, 1)
  | (0, 2) => (0, 3)
  | (0, 3) => (0, 2)
  | (1, 0) => (1, 3)
  | (1, 1) => (0, 1)
  | (1, 2) => (0, 0)
  | (1, 3) => (1, 0)

/-- `twoCrossingUnknotEdge` exchanges the two ends of every arc. -/
theorem twoCrossingUnknotEdge_edge : ∀ d, twoCrossingUnknotEdge (twoCrossingUnknotEdge d) = d := by decide

/-- The two ends of an arc of `twoCrossingUnknotEdge` are different darts. -/
theorem twoCrossingUnknotEdge_ne : ∀ d, twoCrossingUnknotEdge d ≠ d := by decide

/-- The arcs of the standard diagram of the trefoil with three crossings, read from the planar
diagram code `X[1,4,2,5] X[3,6,4,1] X[5,2,6,3]`: the dart `i` of the `c`-th crossing carries the
`i`-th label of the `c`-th symbol, and an arc joins the two darts with the same label. -/
def trefoilEdge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (1, 3)
  | (0, 1) => (1, 2)
  | (0, 2) => (2, 1)
  | (0, 3) => (2, 0)
  | (1, 0) => (2, 3)
  | (1, 1) => (2, 2)
  | (1, 2) => (0, 1)
  | (1, 3) => (0, 0)
  | (2, 0) => (0, 3)
  | (2, 1) => (0, 2)
  | (2, 2) => (1, 1)
  | (2, 3) => (1, 0)

/-- `trefoilEdge` exchanges the two ends of every arc. -/
theorem trefoilEdge_edge : ∀ d, trefoilEdge (trefoilEdge d) = d := by decide

/-- The two ends of an arc of `trefoilEdge` are different darts. -/
theorem trefoilEdge_ne : ∀ d, trefoilEdge d ≠ d := by decide

/-- The arcs of the standard diagram of the figure-eight knot with four crossings, read from the
planar diagram code `X[4,2,5,1] X[8,6,1,5] X[6,3,7,4] X[2,7,3,8]`. -/
def figureEightEdge : Fin 4 × ZMod 4 → Fin 4 × ZMod 4
  | (0, 0) => (2, 3)
  | (0, 1) => (3, 0)
  | (0, 2) => (1, 3)
  | (0, 3) => (1, 2)
  | (1, 0) => (3, 3)
  | (1, 1) => (2, 0)
  | (1, 2) => (0, 3)
  | (1, 3) => (0, 2)
  | (2, 0) => (1, 1)
  | (2, 1) => (3, 2)
  | (2, 2) => (3, 1)
  | (2, 3) => (0, 0)
  | (3, 0) => (0, 1)
  | (3, 1) => (2, 2)
  | (3, 2) => (2, 1)
  | (3, 3) => (1, 0)

/-- `figureEightEdge` exchanges the two ends of every arc. -/
theorem figureEightEdge_edge : ∀ d, figureEightEdge (figureEightEdge d) = d := by decide

/-- The two ends of an arc of `figureEightEdge` are different darts. -/
theorem figureEightEdge_ne : ∀ d, figureEightEdge d ≠ d := by decide

/-- The arcs of the standard diagram of the Whitehead link with five crossings, read from the
planar diagram code `X[6,1,7,2] X[10,7,5,8] X[4,5,1,6] X[2,10,3,9] X[8,4,9,3]`: one component
runs through the arcs `1` to `4`, the other through the arcs `5` to `10` and crosses itself at the
second crossing. -/
def whiteheadEdge : Fin 5 × ZMod 4 → Fin 5 × ZMod 4
  | (0, 0) => (2, 3)
  | (0, 1) => (2, 2)
  | (0, 2) => (1, 1)
  | (0, 3) => (3, 0)
  | (1, 0) => (3, 1)
  | (1, 1) => (0, 2)
  | (1, 2) => (2, 1)
  | (1, 3) => (4, 0)
  | (2, 0) => (4, 1)
  | (2, 1) => (1, 2)
  | (2, 2) => (0, 1)
  | (2, 3) => (0, 0)
  | (3, 0) => (0, 3)
  | (3, 1) => (1, 0)
  | (3, 2) => (4, 3)
  | (3, 3) => (4, 2)
  | (4, 0) => (1, 3)
  | (4, 1) => (2, 0)
  | (4, 2) => (3, 3)
  | (4, 3) => (3, 2)

/-- `whiteheadEdge` exchanges the two ends of every arc. -/
theorem whiteheadEdge_edge : ∀ d, whiteheadEdge (whiteheadEdge d) = d := by decide

/-- The two ends of an arc of `whiteheadEdge` are different darts. -/
theorem whiteheadEdge_ne : ∀ d, whiteheadEdge d ≠ d := by decide

/-- The arcs of the standard diagram with eight crossings of the knot `8_19`, the torus knot of
type `(3, 4)`, read from the planar diagram code
`X[4,2,5,1] X[8,4,9,3] X[9,15,10,14] X[5,13,6,12] X[13,7,14,6] X[11,1,12,16] X[15,11,16,10] X[2,8,3,7]`. -/
def knot819Edge : Fin 8 × ZMod 4 → Fin 8 × ZMod 4
  | (0, 0) => (1, 1)
  | (0, 1) => (7, 0)
  | (0, 2) => (3, 0)
  | (0, 3) => (5, 1)
  | (1, 0) => (7, 1)
  | (1, 1) => (0, 0)
  | (1, 2) => (2, 0)
  | (1, 3) => (7, 2)
  | (2, 0) => (1, 2)
  | (2, 1) => (6, 0)
  | (2, 2) => (6, 3)
  | (2, 3) => (4, 2)
  | (3, 0) => (0, 2)
  | (3, 1) => (4, 0)
  | (3, 2) => (4, 3)
  | (3, 3) => (5, 2)
  | (4, 0) => (3, 1)
  | (4, 1) => (7, 3)
  | (4, 2) => (2, 3)
  | (4, 3) => (3, 2)
  | (5, 0) => (6, 1)
  | (5, 1) => (0, 3)
  | (5, 2) => (3, 3)
  | (5, 3) => (6, 2)
  | (6, 0) => (2, 1)
  | (6, 1) => (5, 0)
  | (6, 2) => (5, 3)
  | (6, 3) => (2, 2)
  | (7, 0) => (0, 1)
  | (7, 1) => (1, 0)
  | (7, 2) => (1, 3)
  | (7, 3) => (4, 1)

/-- `knot819Edge` exchanges the two ends of every arc. -/
theorem knot819Edge_edge : ∀ d, knot819Edge (knot819Edge d) = d := by decide

/-- The two ends of an arc of `knot819Edge` are different darts. -/
theorem knot819Edge_ne : ∀ d, knot819Edge d ≠ d := by decide

/-- The arcs of the virtual Hopf link: one crossing, each of the two strands through it closes up
on itself.  This table cannot be drawn on the sphere. -/
def virtualHopfEdge : Fin 1 × ZMod 4 → Fin 1 × ZMod 4
  | (0, 0) => (0, 2)
  | (0, 1) => (0, 3)
  | (0, 2) => (0, 0)
  | (0, 3) => (0, 1)

/-- `virtualHopfEdge` exchanges the two ends of every arc. -/
theorem virtualHopfEdge_edge : ∀ d, virtualHopfEdge (virtualHopfEdge d) = d := by decide

/-- The two ends of an arc of `virtualHopfEdge` are different darts. -/
theorem virtualHopfEdge_ne : ∀ d, virtualHopfEdge d ≠ d := by decide

/-- The arcs of the virtual trefoil: one component through two crossings, which it meets in the
order first, second, first, second.  This table cannot be drawn on the sphere. -/
def virtualTrefoilEdge : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (0, 0) => (1, 2)
  | (0, 1) => (1, 0)
  | (0, 2) => (1, 3)
  | (0, 3) => (1, 1)
  | (1, 0) => (0, 1)
  | (1, 1) => (0, 3)
  | (1, 2) => (0, 0)
  | (1, 3) => (0, 2)

/-- `virtualTrefoilEdge` exchanges the two ends of every arc. -/
theorem virtualTrefoilEdge_edge : ∀ d, virtualTrefoilEdge (virtualTrefoilEdge d) = d := by decide

/-- The two ends of an arc of `virtualTrefoilEdge` are different darts. -/
theorem virtualTrefoilEdge_ne : ∀ d, virtualTrefoilEdge d ≠ d := by decide

end Example

end Diagram
