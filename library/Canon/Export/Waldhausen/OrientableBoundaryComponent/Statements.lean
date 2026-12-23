/-
Boundary components of orientable 3-manifolds are orientable: statement.
-/
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.TopManifold.Orientation

/-!
# Orientability of boundary components
-/

namespace Export

open TopManifold

/-- Let `M` be an orientable 3-manifold with boundary and `x` a point of `∂M`. With the subspace
topology, the connected component of `x` in `∂M` is a 2-manifold, has no boundary, and is
orientable.

Catalogue: qt-thm-w-export-isorientablemanifold-isorientablemanifold-boundarycomponent -/
theorem isOrientableManifold_boundaryComponent {M : Type} [TopologicalSpace M]
    (hM : IsTopologicalManifold 3 M) (hor : Nonempty (Orientation 3 M)) (x : boundary 3 M) :
    IsTopologicalManifold 2 (connectedComponent x) ∧
      boundary 2 (connectedComponent x) = ∅ ∧
      Nonempty (Orientation 2 (connectedComponent x)) :=
  sorry

end Export
