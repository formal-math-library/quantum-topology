/-
An immersion between curves with boundary keeps the boundary.
-/
import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.Lemmas.ComplementaryLemmas.CollarGluing.Bend
import Canon.Lemmas.Manifold.CodimensionZero

/-!
# Collars of one-dimensional cobordisms are not smooth embeddings

A smooth embedding in the sense of `Manifold.IsSmoothEmbedding` is in suitable charts the inclusion
of a linear subspace. Between manifolds of dimension one with boundary it therefore sends boundary
points to boundary points, so a collar of an end, whose inner end lies inside the cobordism, is not
a smooth embedding in this sense.

## Main results

* `ComplementaryLemmas.CollarGluing.isBoundaryPoint_of_isImmersionAt`: boundary points go to boundary
  points.
* `ComplementaryLemmas.CollarGluing.not_exists_isSmoothEmbedding`: the incoming end of a one-dimensional
  cobordism without outgoing end has no collar which is a smooth embedding.
* `ComplementaryLemmas.CollarGluing.exists_not_exists_isSmoothEmbedding`: there is such a cobordism, an
  arc with both end points incoming.
-/

open Set Topology Manifold ClosedOrientedManifold
open scoped Manifold ContDiff

universe u

namespace ComplementaryLemmas.CollarGluing

/-- A point of the half-line is in the interior exactly when it is positive. -/
theorem mem_interior_range_iff (v : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) :
    v ∈ interior (range ((𝓡 0).prod (𝓡∂ 1))) ↔ 0 < v.2 0 := by
  rw [ModelWithCorners.range_prod, interior_prod_eq,
    interior_range_modelWithCornersEuclideanHalfSpace]
  simp

/-- An immersion between manifolds of dimension one with boundary sends boundary points to
boundary points. -/
theorem isBoundaryPoint_of_isImmersionAt {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 0).prod (𝓡∂ 1)) ∞ M] [TopologicalSpace N]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) N]
    [IsManifold ((𝓡 0).prod (𝓡∂ 1)) ∞ N] {f : M → N} {x : M}
    (hf : IsImmersionAt ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) ∞ f x)
    (hx : ((𝓡 0).prod (𝓡∂ 1)).IsBoundaryPoint x) :
    ((𝓡 0).prod (𝓡∂ 1)).IsBoundaryPoint (f x) := by
  by_contra h
  obtain ⟨F, _, _, hF⟩ := hf
  have h1 := mem_interior_extend_target_of_mem_maximalAtlas (by simp)
    (IsManifold.chart_mem_maximalAtlas (f x)) hF.codChart_mem_maximalAtlas
    (mem_chart_source _ (f x)) hF.mem_codChart_source (ModelWithCorners.isInteriorPoint_iff.1
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (f x)).2 h))
  have h2 := (mem_interior_range_iff _).1
    (interior_mono (hF.codChart.extend_target_subset_range) h1)
  have h3 : hF.domChart.extend ((𝓡 0).prod (𝓡∂ 1)) x = 0 := by
    have h4 : ¬ 0 < (hF.domChart.extend ((𝓡 0).prod (𝓡∂ 1)) x).2 0 := fun h4 => by
      refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1
        (ModelWithCorners.isInteriorPoint_iff.2 ?_) hx
      exact mem_interior_extend_target_of_mem_maximalAtlas (by simp)
        hF.domChart_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hF.mem_domChart_source
        (mem_chart_source _ x) (hF.domChart.mem_interior_extend_target
          (hF.domChart.map_source hF.mem_domChart_source) ((mem_interior_range_iff _).2 h4))
    have h5 : 0 ≤ (hF.domChart.extend ((𝓡 0).prod (𝓡∂ 1)) x).2 0 := (hF.domChart x).2.2
    refine Prod.ext (Subsingleton.elim _ _) (PiLp.ext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact le_antisymm (not_lt.1 h4) h5
  have h5 := hF.writtenInCharts (hF.domChart.extend _ |>.map_source (by
    rw [hF.domChart.extend_source]; exact hF.mem_domChart_source))
  simp only [Function.comp_apply, h3] at h5
  rw [← h3, hF.domChart.extend_left_inv hF.mem_domChart_source, h3] at h5
  rw [h5, show ((0 : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)), (0 : F)) = 0 from rfl,
    map_zero] at h2
  exact lt_irrefl _ h2

/-- The incoming end of a one-dimensional cobordism without outgoing end has no collar which is a
smooth embedding: the inner end of the collar would be a boundary point, hence an incoming point,
and would lie in the outer end. -/
theorem not_exists_isSmoothEmbedding {Y₀ Y₁ : ClosedOrientedManifold.{u} 0} [Nonempty Y₀]
    [IsEmpty Y₁] (W : Cobordism Y₀ Y₁) :
    ¬ ∃ c : Y₀ × unitInterval → W.W,
      IsSmoothEmbedding ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) ∞ c ∧
        ∀ y, c (y, 0) = W.inclIn y := by
  rintro ⟨c, hc, h0⟩
  obtain ⟨y⟩ := ‹Nonempty Y₀›
  have h1 : c (y, 1) ∈ ((𝓡 0).prod (𝓡∂ 1)).boundary W.W :=
    isBoundaryPoint_of_isImmersionAt (hc.isImmersion.isImmersionAt (y, 1)) (by
      change (y, 1) ∈ ((𝓡 0).prod (𝓡∂ 1)).boundary (Y₀ × Icc (0 : ℝ) 1)
      rw [boundary_product]
      exact ⟨mem_univ _, Or.inr rfl⟩)
  rw [← W.range_union, range_eq_empty W.inclOut, union_empty] at h1
  obtain ⟨z, hz⟩ := h1
  have := hc.isEmbedding.injective ((h0 z).trans hz)
  exact zero_ne_one (congrArg Prod.snd this)

/-- There is a one-dimensional cobordism whose incoming end has no collar which is a smooth
embedding: an arc with both end points incoming. -/
theorem exists_not_exists_isSmoothEmbedding :
    ∃ (Y₀ Y₁ : ClosedOrientedManifold.{0} 0) (W : Cobordism Y₀ Y₁),
      ¬ ∃ c : Y₀ × unitInterval → W.W,
        IsSmoothEmbedding ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) ∞ c ∧
          ∀ y, c (y, 0) = W.inclIn y :=
  have ⟨Y₀, Y₁, W, _, _, _⟩ := exists_arc
  ⟨Y₀, Y₁, W, not_exists_isSmoothEmbedding W⟩

end ComplementaryLemmas.CollarGluing
