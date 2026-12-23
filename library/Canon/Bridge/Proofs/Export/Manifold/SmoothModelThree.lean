import Canon.Topology.ThreeManifold.Moise.Proofs
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.ExistsTriangulation
import Canon.TopManifold.Basic

/-!
# Smooth models of topological three-manifolds

Every topological 3-manifold with boundary, compact or not, is homeomorphic to a smooth one
whose points form a type of the lowest universe: the polyhedron of a triangulation, smoothed.

## Main results

* `Export.exists_halfSpaceModel_of_isTopologicalManifold`
-/

open scoped Manifold ContDiff

universe u

namespace Export

/-- Being a topological manifold with boundary passes along homeomorphisms. -/
theorem isTopologicalManifold_of_homeomorph {n : ℕ} {M : Type*} {N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (e : M ≃ₜ N) (h : TopManifold.IsTopologicalManifold n M) :
    TopManifold.IsTopologicalManifold n N := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨e.symm.isEmbedding.secondCountableTopology, e.symm.isEmbedding.t2Space, fun x ↦ ?_⟩
  rcases h₃ (e.symm x) with ⟨Φ, hΦ⟩ | ⟨i, Φ, hΦ, h0⟩
  · exact Or.inl ⟨e.symm.toOpenPartialHomeomorph.trans Φ, by simp, by simpa using hΦ⟩
  · exact Or.inr ⟨i, e.symm.toOpenPartialHomeomorph.trans Φ, ⟨by simp, by simpa using hΦ⟩, h0⟩

/-- Every topological 3-manifold with boundary is homeomorphic to a smooth one in the lowest
universe. -/
theorem exists_halfSpaceModel_of_isTopologicalManifold {M : Type u} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X), Nonempty (M ≃ₜ X) := by
  obtain ⟨E, _, _, K, -, -, -, ⟨f⟩⟩ := Manifold3.exists_triangulation_proved hM
  obtain ⟨cs, hcs⟩ :=
    Manifold3.smoothability_proved.{0, 0}.2 (isTopologicalManifold_of_homeomorph f.symm hM)
  exact ⟨K.Polyhedron, inferInstance, cs, hcs, ⟨f.symm⟩⟩

end Export
