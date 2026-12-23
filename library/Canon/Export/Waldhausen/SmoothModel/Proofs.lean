import Canon.Bridge.Proofs.Export.Manifold.SmoothModelThree
import Canon.Export.Waldhausen.SmoothModel.Statements

/-!
# Smooth structures on 3-manifolds: proof
-/

open scoped Manifold ContDiff

namespace Export

/-- Proof of `Export.exists_halfSpaceModel`.

Route: `Export.exists_halfSpaceModel_of_isTopologicalManifold`, which triangulates the manifold by
`Manifold3.exists_triangulation_proved` and smooths the polyhedron by
`Manifold3.smoothability_proved`. It needs neither compactness nor irreducibility, so it gives
both parts. -/
theorem exists_halfSpaceModel_proved {M : Type*} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    (CompactSpace M → ConnectedSpace M → Nonempty (TopManifold.Orientation 3 M) →
        Manifold3.IsIrreducible M →
        ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
          (_ : IsManifold (𝓡∂ 3) ∞ X), Nonempty (M ≃ₜ X)) ∧
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
        (_ : IsManifold (𝓡∂ 3) ∞ X), Nonempty (M ≃ₜ X) :=
  have h := exists_halfSpaceModel_of_isTopologicalManifold hM
  ⟨fun _ _ _ _ ↦ h, h⟩

end Export
