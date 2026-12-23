import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Maps from manifolds of dimension zero to vertices

An injective map from a compact manifold of dimension zero to a manifold with corners is a smooth
embedding if each of its values is a vertex, that is, a point all of whose coordinates vanish in the
chart at this point.

## Main results

* `ComplementaryLemmas.isSmoothEmbedding_of_vertices`: such a map is a smooth embedding.
-/

open Set Topology Manifold
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- The quadrant of dimension zero is a point. -/
theorem subsingleton_quadrant_zero : Subsingleton (EuclideanQuadrant 0) :=
  ⟨fun _ _ => EuclideanQuadrant.ext _ _ (Subsingleton.elim _ _)⟩

/-- The domain of a chart of a manifold of dimension zero is a point. -/
theorem source_eq_singleton {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanQuadrant 0) P]
    (p : P) : (chartAt (EuclideanQuadrant 0) p).source = {p} := by
  have := subsingleton_quadrant_zero
  refine Subset.antisymm (fun q hq => ?_) (singleton_subset_iff.2 (mem_chart_source _ p))
  exact (chartAt (EuclideanQuadrant 0) p).injOn hq (mem_chart_source _ p) (Subsingleton.elim _ _)

/-- A manifold of dimension zero is discrete. -/
theorem discreteTopology_of_dim_zero (P : Type*) [TopologicalSpace P]
    [ChartedSpace (EuclideanQuadrant 0) P] : DiscreteTopology P :=
  discreteTopology_iff_isOpen_singleton.2 fun p =>
    source_eq_singleton p ▸ (chartAt (EuclideanQuadrant 0) p).open_source

/-- An injective map from a compact manifold of dimension zero to the vertices of a manifold with
corners is a smooth embedding. -/
theorem isSmoothEmbedding_of_vertices {m : ℕ} {P X : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanQuadrant 0) P]
    [IsManifold (modelWithCornersEuclideanQuadrant 0) ∞ P] [CompactSpace P]
    [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]
    [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ X] [T2Space X]
    (f : P × (Fin 0 → unitInterval) → X) (hf : Function.Injective f)
    (h0 : ∀ p, (chartAt (EuclideanQuadrant m) (f p) (f p)).1 = 0) :
    IsSmoothEmbedding ((modelWithCornersEuclideanQuadrant 0).prod
        (ModelWithCorners.pi fun _ : Fin 0 => 𝓡∂ 1))
      (modelWithCornersEuclideanQuadrant m) ∞ f := by
  have := discreteTopology_of_dim_zero P
  have : Unique (EuclideanSpace ℝ (Fin 0) × (Fin 0 → EuclideanSpace ℝ (Fin 1))) :=
    { default := 0, uniq := fun _ => Subsingleton.elim _ _ }
  have : IsManifold ((modelWithCornersEuclideanQuadrant 0).prod
      (ModelWithCorners.pi fun _ : Fin 0 => 𝓡∂ 1)) ∞ (P × (Fin 0 → unitInterval)) := inferInstance
  refine ⟨⟨EuclideanSpace ℝ (Fin m), inferInstance, inferInstance, fun p => ?_⟩,
    (continuous_of_discreteTopology.isClosedEmbedding hf).isEmbedding⟩
  have hsource : ∀ q ∈ (chartAt (ModelProd (EuclideanQuadrant 0)
      (ModelPi fun _ : Fin 0 => EuclideanHalfSpace 1)) p).source, q = p := fun q hq => by
    have h1 : q.1 ∈ (chartAt (EuclideanQuadrant 0) p.1).source := hq.1
    rw [source_eq_singleton] at h1
    exact Prod.ext h1 (Subsingleton.elim _ _)
  refine IsImmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.uniqueProd ℝ _ _)
    (chartAt _ p) (chartAt _ (f p)) (mem_chart_source _ p) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas p) (IsManifold.chart_mem_maximalAtlas _)
    (fun q hq => ?_) ?_
  · rw [hsource q hq]
    exact mem_chart_source _ _
  · intro u hu
    rw [OpenPartialHomeomorph.extend_target_eq_image_source] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    rw [Function.comp_apply, Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hq,
      hsource q hq]
    exact h0 p

end ComplementaryLemmas
