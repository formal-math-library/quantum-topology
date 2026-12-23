import Canon.Geometry.Manifold.Chain.Intersection
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# An end of the interval, as an oriented submanifold

The left end of the interval `[0, 1]` is a closed submanifold of dimension `0` which lies in the
boundary of the interval.
-/

open scoped Manifold ContDiff

open Set Manifold

namespace ComplementaryLemmas

/-- The quadrant of dimension `0` has one point. -/
theorem subsingleton_euclideanQuadrant_zero : Subsingleton (EuclideanQuadrant 0) :=
  ⟨fun _ _ ↦ Subtype.ext (PiLp.ext fun i ↦ i.elim0)⟩

/-- The quadrant of dimension `0` has no boundary. -/
theorem boundary_euclideanQuadrant_zero :
    (modelWithCornersEuclideanQuadrant 0).boundary (EuclideanQuadrant 0) = ∅ := by
  ext x
  rw [ModelWithCorners.boundary, mem_ofPred_eq,
    ← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  refine iff_of_true ?_ (notMem_empty x)
  change extChartAt _ x x ∈ interior (range _)
  rw [(range_eq_univ.2 fun y ↦ ⟨0, Subsingleton.elim _ _⟩ :
    range (modelWithCornersEuclideanQuadrant 0) = univ), interior_univ]
  exact mem_univ _

/-- The left end of the interval `[0, 1]`, as a compact oriented `0`-manifold mapped to it. -/
noncomputable def intervalEndpoint : OrientedCornerMap.{0} (𝓡∂ 1) (Icc (0 : ℝ) 1) 0 where
  carrier := EuclideanQuadrant 0
  compactSpace := have := subsingleton_euclideanQuadrant_zero; Finite.compactSpace
  t2Space := have := subsingleton_euclideanQuadrant_zero; inferInstance
  orientation := fun _ ↦ (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation
  orientation_coordChange := fun _ ↦ Filter.Eventually.of_forall fun _ e _ ↦
    Orientation.map_of_isEmpty (x := (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation) (f := e)
  toFun := fun _ ↦ ⊥
  contMDiff_toFun := contMDiff_const

/-- The inclusion of the left end of `[0, 1]` is a smooth embedding. -/
theorem isSmoothEmbedding_intervalEndpoint :
    IsSmoothEmbedding (modelWithCornersEuclideanQuadrant 0) (𝓡∂ 1) ∞ intervalEndpoint.toFun := by
  have : Subsingleton intervalEndpoint.carrier := subsingleton_euclideanQuadrant_zero
  refine ⟨(IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun u ↦ ?_),
    .of_subsingleton _⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuousAt_const
    (ContinuousLinearEquiv.uniqueProd ℝ _ _) (chartAt _ u) (chartAt _ ⊥)
    (mem_chart_source _ _) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
    (IsManifold.chart_mem_maximalAtlas _) ?_
  intro v _
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply]
  change ((chartAt (EuclideanHalfSpace 1) (⊥ : Icc (0 : ℝ) 1)).extend (𝓡∂ 1)) ⊥ = _
  rw [Icc_chartedSpaceChartAt_of_le_top (by simp), IccLeftChart_extend_bot]
  simp

end ComplementaryLemmas
