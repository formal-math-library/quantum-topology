/-
The torus decomposition of the complement of a link of the 3-sphere.
-/
import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Lemmas.Manifold3.SeifertFibred.Regime
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeModels
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Other.Proofs.Manifold.Hyperbolic.JSJVolume

/-!
# The complement of a link of the 3-sphere as a manifold for torus decompositions

The complement of a link of the 3-sphere is an orientable topological 3-manifold without boundary
in both senses.

## Main results

* `Canon.HasJSJVolume.nonneg`: a total hyperbolic volume is not negative.
* `Knot.Link.isTopologicalManifold_complement`, `Knot.Link.boundary_complement_eq_empty`,
  `Knot.Link.isOrientableManifold3_complement`.
-/

noncomputable section

open scoped Manifold
open Set Metric

/-- A total hyperbolic volume is not negative. -/
theorem Canon.HasJSJVolume.nonneg {M : Type*} [TopologicalSpace M] {v : ℝ}
    (h : Canon.HasJSJVolume M v) : 0 ≤ v := by
  obtain ⟨-, -, pieces, vol, -, hs, hns, rfl⟩ := h
  refine Finset.sum_nonneg fun P hP => ?_
  by_cases hP' : Canon.IsSeifertFibred P
  · rw [hs P hP hP']
  · exact (hns P hP hP').1

namespace Knot.Link

variable {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- The complement of a link of the 3-sphere is a topological 3-manifold. -/
theorem isTopologicalManifold_complement : TopManifold.IsTopologicalManifold 3 ↥L.complement :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  .of_chartedSpace_euclideanSpace

/-- The complement of a link of the 3-sphere has no boundary. -/
theorem boundary_complement_eq_empty : TopManifold.boundary 3 ↥L.complement = ∅ :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  TopManifold.boundary_eq_empty_of_chartedSpace

/-- The complement of a link of the 3-sphere is an orientable 3-manifold in the sense of Seifert
fibrations. -/
theorem isOrientableManifold3_complement : Manifold3.IsOrientableManifold ↥L.complement :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  Manifold3.isOrientableManifold_sphere.of_isOpen L.complement.2

/-- The complement of a link of the 3-sphere is locally connected. -/
theorem locallyConnectedSpace_complement : LocallyConnectedSpace ↥L.complement :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : LocallyPathConnectedSpace ↥L.complement :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) ↥L.complement
  inferInstance

end Knot.Link

end
