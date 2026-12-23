import Canon.Geometry.Manifold.Bordism.Halation.TwoHalo
import Canon.Lemmas.Bordism.HalationOriginPlane

/-!
# The chain `pt ⊆ (ℝ, 0) ⊆ (ℝ², 0)` is a chain of halations

The point at the origin of the line is a halation of dimension `1`, the same point at the origin
of the plane is a halation of dimension `2`, and the germ of the `x`-axis between the two systems
of neighbourhoods is an inclusion of the first halation into the second: it is induced by an
embedding of a neighbourhood of the origin of the line into the plane.
-/

open CategoryTheory Manifold Module TopologicalSpace Topology SmoothManifoldCat
open scoped ContDiff

noncomputable section

namespace HalationModels

/-- The `x`-axis `t ↦ (t, 0)` on the largest neighbourhood of the origin of the line, as an
embedding into the plane. -/
def xAxisEmbedding : (line.ofOpens origin.interiorNbhd.1).InteriorEmbedding plane where
  toFun q := (q.1, 0)
  isSmoothEmbedding := by
    refine ⟨⟨ℝ, inferInstance, inferInstance, fun q => ?_⟩,
      (isEmbedding_prodMkLeft (0 : ℝ)).comp .subtypeVal⟩
    refine IsImmersionAtOfComplement.mk_of_charts (.refl ℝ (ℝ × ℝ)) (chartAt ℝ q)
      (chartAt (ℝ × ℝ) (q.1, (0 : ℝ))) (mem_chart_source _ q) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas q) (IsManifold.chart_mem_maximalAtlas _)
      (by simp [chartAt_self_eq]) fun y hy => ?_
    have hinv := ((chartAt ℝ q).extend 𝓘(ℝ, ℝ)).right_inv hy
    simp [chartAt_self_eq] at hinv ⊢
    exact hinv
  range_subset_interior := by simp [ModelWithCorners.interior_eq_univ]

/-- The embedding of the `x`-axis is the smooth map whose germ is the inclusion of the
neighbourhoods of the origin. -/
theorem toHom_xAxisEmbedding : xAxisEmbedding.toHom = xAxisGerm :=
  rfl

/-- The origin of the line is a halation of dimension `1` of the point. -/
theorem isHalationOfDim_toNbhd_origin : ProManifold.IsHalationOfDim origin.toNbhd 1 :=
  ⟨line, origin, dim_origin, ⟨Iso.refl _⟩⟩

/-- The point inside the germ of the plane, through the germ of the line, is a halation of
dimension `2`. -/
theorem isHalationOfDim_toNbhd_origin_comp_pointToPlane :
    ProManifold.IsHalationOfDim (origin.toNbhd ≫ pointToPlane) 2 :=
  ⟨plane, originPlane, dim_originPlane, ⟨eqToIso (congrArg Under.mk pointToPlane_spec)⟩⟩

/-- The germ at the origin of the `x`-axis is an inclusion of the halation of the point in the
line into its halation in the plane. -/
theorem isInclusion_toNbhd_origin_pointToPlane :
    ProManifold.TwoHalo.IsInclusion origin.toNbhd pointToPlane := by
  refine ⟨line, plane, origin, originPlane, Iso.refl _,
    eqToIso (congrArg Under.mk pointToPlane_spec), origin.interiorNbhd, xAxisEmbedding, ?_⟩
  rw [ProManifold.refl_inv_right_comp_eqToIso_hom_right origin.toNbhd pointToPlane
    pointToPlane_spec, toHom_xAxisEmbedding]
  exact isInducedBy_pointToPlane

end HalationModels

end
