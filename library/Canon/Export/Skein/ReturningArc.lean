/-
Returning arcs of stated tangle diagrams.
-/
import Canon.Skein.SimpleTangleDiagram
import Canon.Skein.TangleDiagram

/-!
# Returning arcs

An arc component of a tangle diagram is trivial when it can be moved, its ends fixed and clear of
the other components, into a boundary edge.  Such a component turns back to the edge that it
starts from.  Nothing is asked of the crossings of the other components.

## Main definitions

* `Export.HasReturningArc I T`: one component of the diagram of the stated tangle `T` is such a
  trivial arc.
-/

open scoped Manifold ContDiff

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The stated boundary tangle `T` of the thickened surface `S × ℝ` **has a returning arc**: its
diagram has a trivial arc component.  That is, `T` stands in diagram position and some embedded
arc `γ` with both ends on the boundary is a connected component of the projection of `T` to `S`,
so that nothing crosses it, and is trivial in this projection (`Skein.IsTrivialArcOf`): with its
ends fixed it can be moved, in the complement of the other components, into one boundary edge.
The other components may cross each other.

See more: le-triangular p.9
Convention: returning is read as trivial: an arc with both ends in one edge that cannot be moved into it (round a handle, past other components) is not one; the arc has no crossing on it, as being homotoped in the complement of the other components requires; boundary edges are components of the boundary. -/
def HasReturningArc (I : ModelWithCorners ℝ E H) {X : Set S} {L : Type*}
    (T : Skein.StatedTangle I X L) : Prop :=
  T.IsInDiagramPosition ∧
    ∃ γ : unitInterval → S, Topology.IsEmbedding γ ∧
      γ 0 ∈ I.boundary S ∧ γ 1 ∈ I.boundary S ∧
      Set.range γ = connectedComponentIn (Prod.fst '' T.1.1) (γ 0) ∧
      Skein.IsTrivialArcOf I (Prod.fst '' T.1.1) γ

end Export
