/-
Arc table of two overlapping circles with a curl, seen from the other side of the plane.
-/
import Canon.Lemmas.Diagram.OverlapCurlCode

/-!
# Arc table of two overlapping circles with a curl, seen from the other side

A diagram in the plane can be looked at from the other side of the plane.  The four ends at each
crossing are then met in the opposite cyclic order, so that the end `i` of a crossing is its
former end `-i`, and the arcs join the same ends as before.  This file records the arcs of
`Diagram.Example.overlapCurlEdge` seen in this way.  The table is kept apart from the tests, so
that tests and counter-proofs of every layer can use it, and Euler's formula for it is recorded
as an instance, so that a diagram code with these arcs can be written down.
-/

namespace Diagram

namespace Example

/-- The arcs of `overlapCurlEdge` seen from the other side of the plane: the four ends at each
crossing are met in the opposite cyclic order, the end `i` of a crossing being its former end
`-i`, and two ends are joined by an arc when the former ends are. -/
def overlapCurlTurnedEdge (d : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  ((overlapCurlEdge (d.1, -d.2)).1, -(overlapCurlEdge (d.1, -d.2)).2)

/-- `overlapCurlTurnedEdge` exchanges the two ends of every arc. -/
theorem overlapCurlTurnedEdge_edge :
    ∀ d, overlapCurlTurnedEdge (overlapCurlTurnedEdge d) = d := by decide

/-- The two ends of an arc of `overlapCurlTurnedEdge` are different darts. -/
theorem overlapCurlTurnedEdge_ne : ∀ d, overlapCurlTurnedEdge d ≠ d := by decide

/-- The arcs of two overlapping circles with a curl, seen from the other side of the plane, are
those of a diagram in the plane. -/
instance : Fact (IsPlanarPairing overlapCurlTurnedEdge) := ⟨by decide⟩

end Example

end Diagram
