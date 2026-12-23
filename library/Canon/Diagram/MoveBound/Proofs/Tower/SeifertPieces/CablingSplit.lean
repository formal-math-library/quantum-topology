/-
The two sides of a separating torus of a drilled piece.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollarDrill
import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.TopManifold.Basic

/-!
# Sides of a separating torus

An inner torus of a drilled piece that is parallel to no boundary torus and separates the old
boundary from the tube divides the piece before drilling into an inner side, which holds the
tube, and an outer side.

## Main definitions

* `LowDimensionalTopology.Tower.IsCablingSplit`: the torus and its two polyhedral sides.

This file contains auxiliary definitions only.
-/

open Set
open NormalSurfaces.TorusUniqueness (IsInnerTorus IsParallelBy)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The inner side `V` with the tube and the outer side `C` of an inner torus `T` of the drilled
piece `X \ τ.openSet` that is parallel to no boundary torus. -/
structure IsCablingSplit (B : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3))) (τ : SolidTori 1)
    (T V C : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  union : V ∪ C = X
  inter : V ∩ C = T
  frontierV : frontier V = T
  frontierC : frontier C = frontier X ∪ T
  tube_subset : closure τ.openSet ⊆ interior V
  subset_interior : T ⊆ interior (X \ τ.openSet)
  isInnerTorus : IsInnerTorus (Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet))
  not_parallel : ∀ a ∈ Canon.manifoldBoundary 3 ↥(X \ τ.openSet), ∀ W,
    ¬ IsParallelBy (Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet))
      (connectedComponentIn (Canon.manifoldBoundary 3 ↥(X \ τ.openSet)) a) W
  polyhedronV : IsPolyhedronWith B V
  polyhedronC : IsPolyhedronWith B C
  isConnectedV : IsConnected V
  isConnectedC : IsConnected C
  manifoldV : TopManifold.IsTopologicalManifold 3 V
  manifoldC : TopManifold.IsTopologicalManifold 3 C

end LowDimensionalTopology.Tower
