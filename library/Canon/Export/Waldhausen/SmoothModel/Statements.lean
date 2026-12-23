/-
Topological 3-manifolds have smooth models: statement.
-/
import Canon.Manifold3.Irreducible
import Canon.TopManifold.Basic
import Canon.TopManifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Smooth structures on 3-manifolds
-/

open scoped Manifold ContDiff

namespace Export

/-- **Moise's theorem.**

1. A compact connected orientable irreducible 3-manifold, possibly with boundary, is homeomorphic
   to a smooth 3-manifold with boundary, modelled on the closed half-space of `ℝ³`.
2. The same holds for every topological 3-manifold, possibly with boundary, compact or not.

Catalogue: qt-thm-w-export-isirreducible-exists-halfspacemodel -/
theorem exists_halfSpaceModel {M : Type*} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    (CompactSpace M → ConnectedSpace M → Nonempty (TopManifold.Orientation 3 M) →
        Manifold3.IsIrreducible M →
        ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
          (_ : IsManifold (𝓡∂ 3) ∞ X), Nonempty (M ≃ₜ X)) ∧
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
        (_ : IsManifold (𝓡∂ 3) ∞ X), Nonempty (M ≃ₜ X) :=
  sorry

end Export
