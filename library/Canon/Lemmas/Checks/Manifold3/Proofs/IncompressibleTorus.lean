import Canon.Lemmas.Checks.Manifold3.Proofs.Incompressible
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Manifold3.TorusDecomposition

/-!
# Incompressible tori are incompressible surfaces

An incompressible torus of a 3-manifold is a smoothly embedded torus whose fundamental group injects
into that of the manifold.  Such a torus is an incompressible surface, and for two-sided tori the
converse holds, by the loop theorem.

## Main results

* `Checks.IncompressibleTorus.isIncompressible`
* `Checks.IncompressibleTorus.isIncompressibleTorus_iff`
-/

open Manifold3
open scoped Manifold ContDiff

namespace Checks.IncompressibleTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An incompressible torus of a 3-manifold is an incompressible surface. -/
theorem isIncompressible (hM : TopManifold.IsTopologicalManifold 3 M) {T : Set M}
    (h : IsIncompressibleTorus I T) : IsIncompressible T := by
  obtain ⟨⟨f, hf, rfl⟩, hp⟩ := h
  have e : Nonempty (Set.range f ≃ₜ Circle × Circle) := ⟨hf.isEmbedding.toHomeomorph.symm⟩
  exact (hp.isLoopContractible.isLoopIncompressible_of_torus e).isIncompressible_of_torus hM e

/-- **A two-sided embedded torus is an incompressible torus exactly when it is an incompressible
surface.** -/
theorem isIncompressibleTorus_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    {f : Circle × Circle → M} (hf : Manifold.IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) I ∞ f)
    (h2 : IsTwoSided (Set.range f)) :
    IsIncompressibleTorus I (Set.range f) ↔ IsIncompressible (Set.range f) := by
  refine ⟨isIncompressible hM, fun h => ⟨⟨f, hf, rfl⟩, ?_⟩⟩
  obtain ⟨-, hS, hbd, hc, hne, hsph, hproj, hdisc, -⟩ := id h
  exact (StronglyIncompressible.isIncompressible_iff hM hS hbd hc hne hsph hproj hdisc h2).1 h

end Checks.IncompressibleTorus
