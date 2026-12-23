/-
Arc table of two overlapping circles with a curl.
-/
import Canon.Diagram.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Prod

/-!
# Arc table of two overlapping circles with a curl

The table of the Hopf link diagram (`Diagram.Example.hopfEdge` in
`Canon.Lemmas.Diagram.ExampleCodes`) with a third crossing put on the arc between the darts
`(0, 0)` and `(1, 3)`: the strand runs through the new crossing from its dart `0` to its dart
`2`, around a small loop to the dart `1`, and through the crossing again to the dart `3`.  With
suitable crossings it is a diagram of two unlinked circles, one lying over the other, with a curl
on one of them.  The table is kept apart from the tests, so that tests and counter-proofs of
every layer can use it, and Euler's formula for it is recorded as an instance, so that a diagram
code with these arcs can be written down.
-/

namespace Diagram

namespace Example

/-- The arcs of two overlapping circles with a curl: the arcs of the Hopf link diagram, the arc
between the darts `(0, 0)` and `(1, 3)` passing through a third crossing with a loop between its
darts `1` and `2`. -/
def overlapCurlEdge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (2, 0)
  | (0, 1) => (1, 2)
  | (0, 2) => (1, 1)
  | (0, 3) => (1, 0)
  | (1, 0) => (0, 3)
  | (1, 1) => (0, 2)
  | (1, 2) => (0, 1)
  | (1, 3) => (2, 3)
  | (2, 0) => (0, 0)
  | (2, 1) => (2, 2)
  | (2, 2) => (2, 1)
  | (2, 3) => (1, 3)

/-- `overlapCurlEdge` exchanges the two ends of every arc. -/
theorem overlapCurlEdge_edge : ∀ d, overlapCurlEdge (overlapCurlEdge d) = d := by decide

/-- The two ends of an arc of `overlapCurlEdge` are different darts. -/
theorem overlapCurlEdge_ne : ∀ d, overlapCurlEdge d ≠ d := by decide

/-- The arcs of two overlapping circles with a curl are those of a diagram in the plane. -/
instance : Fact (IsPlanarPairing overlapCurlEdge) := ⟨by decide⟩

end Example

end Diagram
