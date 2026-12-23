/-
Irreducible 3-manifolds with boundary have trivial second homotopy group: statement.
-/
import Canon.Manifold3.Irreducible
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.TopManifold.Orientation
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The second homotopy group of an irreducible manifold with boundary
-/

open scoped Topology

namespace Export

/-- Let `M` be a compact connected orientable irreducible 3-manifold whose boundary is not empty.
Then `π₂(M, x)` is trivial at every base point `x`.

Catalogue: qt-thm-w-export-isirreducible-subsingleton-pitwo-of-manifoldboundary-nonempty -/
theorem subsingleton_piTwo_of_manifoldBoundary_nonempty {M : Type} [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hor : Nonempty (TopManifold.Orientation 3 M)) (hirr : Manifold3.IsIrreducible M)
    (hbd : (TopManifold.boundary 3 M).Nonempty) (x : M) :
    Subsingleton (π_ 2 M x) :=
  sorry

end Export
