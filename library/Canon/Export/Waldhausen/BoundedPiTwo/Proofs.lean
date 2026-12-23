/-
Irreducible 3-manifolds with boundary have trivial second homotopy group: proof.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.HakenBoundary
import Canon.Export.Waldhausen.BoundedPiTwo.Statements

/-!
# The second homotopy group of an irreducible manifold with boundary
-/

open scoped Topology

namespace Export

/-- A compact connected orientable irreducible 3-manifold with non-empty boundary has trivial
second homotopy group at every base point.

Route: `Canon.IsIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty`,
which is the sphere theorem applied in a smooth side model; irreducibility is carried over by
`Manifold3.IsIrreducible.toOther`, orientability by
`Export.isOrientableManifold_three_of_orientation`, the boundary by
`TopManifold.IsTopologicalManifold.boundary_eq_other`. -/
theorem subsingleton_piTwo_of_manifoldBoundary_nonempty_proved {M : Type} [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hor : Nonempty (TopManifold.Orientation 3 M)) (hirr : Manifold3.IsIrreducible M)
    (hbd : (TopManifold.boundary 3 M).Nonempty) (x : M) :
    Subsingleton (π_ 2 M x) :=
  subsingleton_piTwo_of_boundary_nonempty hM hor hirr hbd x

end Export
