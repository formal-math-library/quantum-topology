import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Transition

namespace Manifold.BoundaryChart

open scoped Manifold ContDiff

open Manifold Manifold.BoundaryStatement Manifold.BoundaryChartChange Set

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- `insertZero n` lands in the half-space. -/
theorem insertZero_mem_range (z : EuclideanSpace ℝ (Fin (n - 1))) :
    insertZero n z ∈ range (𝓡∂ n) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact (insertZero_apply_zero z).ge

/-- The inverse of the restricted chart at `x`: on the target, `insertZero` followed by the
inverse of the extended chart at `x` (a boundary point); elsewhere the point `d`. -/
noncomputable def boundaryChartInv (x : M) (d : (𝓡∂ n).boundary M)
    (w : EuclideanSpace ℝ (Fin (n - 1))) : (𝓡∂ n).boundary M :=
  haveI := Classical.propDecidable
  if hw : insertZero n w ∈ (extChartAt (𝓡∂ n) x).target then
    ⟨(extChartAt (𝓡∂ n) x).symm (insertZero n w), symm_mem_boundary hw (insertZero_apply_zero w)⟩
  else d

/-- On the target, the inverse of the restricted chart is `insertZero` followed by the inverse of
the extended chart. -/
theorem coe_boundaryChartInv {x : M} (d : (𝓡∂ n).boundary M)
    {w : EuclideanSpace ℝ (Fin (n - 1))} (hw : insertZero n w ∈ (extChartAt (𝓡∂ n) x).target) :
    (boundaryChartInv x d w : M) = (extChartAt (𝓡∂ n) x).symm (insertZero n w) := by
  rw [boundaryChartInv, dif_pos hw]

/-- The restricted chart of `∂M` at `x`: the chart of `M` at `x` on the boundary points of its
source, followed by forgetting the first coordinate. -/
noncomputable def boundaryChart (x : M) (d : (𝓡∂ n).boundary M) :
    OpenPartialHomeomorph ((𝓡∂ n).boundary M) (EuclideanSpace ℝ (Fin (n - 1))) where
  toFun z := dropZero n (extChartAt (𝓡∂ n) x z.1)
  invFun := boundaryChartInv x d
  source := {z | z.1 ∈ (chartAt (EuclideanHalfSpace n) x).source}
  target := insertZero n ⁻¹' (extChartAt (𝓡∂ n) x).target
  map_source' z hz := by
    change insertZero n (dropZero n (extChartAt (𝓡∂ n) x z.1)) ∈ (extChartAt (𝓡∂ n) x).target
    rw [insertZero_dropZero_of_apply_zero (extChartAt_apply_zero_of_mem_boundary hz z.2)]
    exact (extChartAt (𝓡∂ n) x).map_source (by rwa [extChartAt_source])
  map_target' w hw := by
    change (boundaryChartInv x d w).1 ∈ (chartAt (EuclideanHalfSpace n) x).source
    rw [coe_boundaryChartInv d hw, ← extChartAt_source (𝓡∂ n)]
    exact (extChartAt (𝓡∂ n) x).map_target hw
  left_inv' z hz := by
    have h0 := insertZero_dropZero_of_apply_zero (extChartAt_apply_zero_of_mem_boundary hz z.2)
    have hs : z.1 ∈ (extChartAt (𝓡∂ n) x).source := by rwa [extChartAt_source]
    have ht : insertZero n (dropZero n (extChartAt (𝓡∂ n) x z.1)) ∈
        (extChartAt (𝓡∂ n) x).target := by
      rw [h0]; exact (extChartAt (𝓡∂ n) x).map_source hs
    apply Subtype.ext
    rw [coe_boundaryChartInv d ht, h0, (extChartAt (𝓡∂ n) x).left_inv hs]
  right_inv' w hw := by
    rw [coe_boundaryChartInv d hw, (extChartAt (𝓡∂ n) x).right_inv hw, dropZero_insertZero]
  open_source := (chartAt (EuclideanHalfSpace n) x).open_source.preimage continuous_subtype_val
  open_target := by
    have h : insertZero n ⁻¹' (extChartAt (𝓡∂ n) x).target =
        ((𝓡∂ n).symm ∘ insertZeroL n) ⁻¹' (chartAt (EuclideanHalfSpace n) x).target := by
      ext w
      simp only [mem_preimage, extChartAt_target, mem_inter_iff, Function.comp_apply,
        coe_insertZeroL, insertZero_mem_range w, and_true]
    rw [h]
    exact (chartAt (EuclideanHalfSpace n) x).open_target.preimage
      ((𝓡∂ n).continuous_symm.comp (insertZeroL n).continuous)
  continuousOn_toFun := by
    have h : ContinuousOn (fun z : (𝓡∂ n).boundary M => extChartAt (𝓡∂ n) x z.1)
        {z | z.1 ∈ (chartAt (EuclideanHalfSpace n) x).source} :=
      (continuousOn_extChartAt x).comp continuous_subtype_val.continuousOn
        fun z hz => by rwa [extChartAt_source]
    exact (dropZeroL n).continuous.comp_continuousOn h
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ((continuousOn_extChartAt_symm x).comp (insertZeroL n).continuous.continuousOn
      fun w hw => hw).congr fun w hw => ?_
    exact coe_boundaryChartInv d hw

/-- The source of the restricted chart at `x` is the set of boundary points in the source of
M's chart at `x`. -/
theorem boundaryChart_source (x : M) (d : (𝓡∂ n).boundary M) :
    (boundaryChart x d).source = {z | z.1 ∈ (chartAt (EuclideanHalfSpace n) x).source} := rfl

/-- The target of the restricted chart at `x` is the set of `w` with `(0, w)` in the target of
the extended chart of `M` at `x`. -/
theorem boundaryChart_target (x : M) (d : (𝓡∂ n).boundary M) :
    (boundaryChart x d).target = insertZero n ⁻¹' (extChartAt (𝓡∂ n) x).target := rfl

/-- The restricted chart at `x` is `boundaryChartFun x`: M's chart, then forget the first
coordinate. -/
theorem boundaryChart_apply (x : M) (d : (𝓡∂ n).boundary M) (z : (𝓡∂ n).boundary M) :
    boundaryChart x d z = boundaryChartFun x z := rfl

/-- On the target, the inverse of the restricted chart at `x` is `insertZero` followed by the
inverse of M's extended chart. -/
theorem coe_boundaryChart_symm_apply {x : M} (d : (𝓡∂ n).boundary M)
    {w : EuclideanSpace ℝ (Fin (n - 1))} (hw : w ∈ (boundaryChart x d).target) :
    ((boundaryChart x d).symm w : M) = (extChartAt (𝓡∂ n) x).symm (insertZero n w) :=
  coe_boundaryChartInv d hw

/-- `(0, ·)` of the restricted chart at `x` is M's extended chart at `x`, on boundary points of
its source. -/
theorem insertZero_boundaryChart {x : M} (d : (𝓡∂ n).boundary M) {z : (𝓡∂ n).boundary M}
    (hz : z ∈ (boundaryChart x d).source) :
    insertZero n (boundaryChart x d z) = extChartAt (𝓡∂ n) x z.1 :=
  insertZero_dropZero_of_apply_zero (extChartAt_apply_zero_of_mem_boundary hz z.2)

/-- The chart change between two restricted charts is the boundary chart change
`boundaryTransition`, on its source. -/
theorem boundaryChart_trans_apply {x x' : M} (d d' : (𝓡∂ n).boundary M)
    {w : EuclideanSpace ℝ (Fin (n - 1))} (hw : w ∈ (boundaryChart x d).target) :
    ((boundaryChart x d).symm ≫ₕ boundaryChart x' d') w = boundaryTransition x x' w := by
  change dropZero n (extChartAt (𝓡∂ n) x' ((boundaryChart x d).symm w : M)) = _
  rw [coe_boundaryChart_symm_apply d hw]
  rfl

end Manifold.BoundaryChart

namespace Manifold.BoundaryChart

open scoped Manifold ContDiff

open Manifold Manifold.BoundaryStatement Manifold.BoundaryChartChange Set

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

variable (n M) in
/-- The charted space structure on `∂M` over `ℝ^{n-1}` whose chart at a boundary point `y` is
the restriction of M's chart at `y`, and whose atlas holds only these charts. -/
@[instance_reducible] noncomputable def boundaryChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M) where
  atlas := range fun y : (𝓡∂ n).boundary M => boundaryChart y.1 y
  chartAt y := boundaryChart y.1 y
  mem_chart_source y := mem_chart_source (EuclideanHalfSpace n) y.1
  chart_mem_atlas y := mem_range_self y

variable (n M) in
/-- P3: the charts of `boundaryChartedSpace` are M's charts, restricted to `∂M` with the first
coordinate forgotten, and its atlas holds only these charts. -/
theorem chartsRestrict_boundaryChartedSpace :
    ChartsRestrict (n := n) (M := M) (boundaryChartedSpace n M) :=
  ⟨fun y => ⟨boundaryChart_source y.1 y, fun _ _ => rfl⟩, rfl⟩

/-- The boundary chart change is smooth on the source of the composite of two restricted
charts: it is M's chart change between `insertZero` and `dropZero`. -/
theorem contDiffOn_boundaryTransition (x x' : M) (d d' : (𝓡∂ n).boundary M) :
    ContDiffOn ℝ ∞ (boundaryTransition x x')
      ((boundaryChart x d).symm ≫ₕ boundaryChart x' d').source := by
  have hM : ContDiffOn ℝ ∞ (transition x x')
      ((extChartAt (𝓡∂ n) x).symm ≫ extChartAt (𝓡∂ n) x').source :=
    contDiffOn_ext_coord_change x' x
  have hmaps : MapsTo (insertZero n) ((boundaryChart x d).symm ≫ₕ boundaryChart x' d').source
      ((extChartAt (𝓡∂ n) x).symm ≫ extChartAt (𝓡∂ n) x').source := by
    intro w hw
    rw [OpenPartialHomeomorph.trans_source] at hw
    obtain ⟨hw, hw'⟩ := hw
    refine ⟨hw, ?_⟩
    change (extChartAt (𝓡∂ n) x).symm (insertZero n w) ∈ (extChartAt (𝓡∂ n) x').source
    rw [← coe_boundaryChart_symm_apply d hw, extChartAt_source]
    exact hw'
  have hc := hM.comp (insertZeroL n).contDiff.contDiffOn hmaps
  exact (dropZeroL n).contDiff.comp_contDiffOn hc

variable (n M) in
/-- P4: with the restricted charts, `∂M` is a smooth `(n - 1)`-manifold. -/
theorem isManifold_boundary :
    letI := boundaryChartedSpace n M
    IsManifold (𝓡 (n - 1)) ∞ ((𝓡∂ n).boundary M) := by
  let := boundaryChartedSpace n M
  refine isManifold_of_contDiffOn (𝓡 (n - 1)) ∞ ((𝓡∂ n).boundary M) fun e e' he he' => ?_
  obtain ⟨y, rfl⟩ := he
  obtain ⟨y', rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  refine (contDiffOn_boundaryTransition y.1 y'.1 y y').congr fun w hw => ?_
  rw [OpenPartialHomeomorph.trans_source] at hw
  exact boundaryChart_trans_apply y y' hw.1

variable (n M) in
/-- `∂M` with the restricted charts is a smooth `(n - 1)`-manifold: the header's
`BoundaryManifoldStatement`. -/
theorem boundaryManifold : BoundaryManifoldStatement (n := n) M :=
  ⟨boundaryChartedSpace n M, chartsRestrict_boundaryChartedSpace n M, isManifold_boundary n M⟩

end Manifold.BoundaryChart

namespace Manifold.BoundaryChart

open scoped Manifold ContDiff Topology

open Manifold Manifold.BoundaryStatement Manifold.BoundaryChartChange Set

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- For restricted charts on `∂M`, the inclusion read in the charts at `y` is `insertZero` on
the target of the chart of `∂M` at `y`. -/
theorem writtenInExtChartAt_subtypeVal
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M))
    (hcs : ChartsRestrict cs) (y : (𝓡∂ n).boundary M) {w : EuclideanSpace ℝ (Fin (n - 1))}
    (hw : w ∈ (cs.chartAt y).target) :
    (letI := cs; writtenInExtChartAt (𝓡 (n - 1)) (𝓡∂ n) y
      (Subtype.val : (𝓡∂ n).boundary M → M) w) = insertZero n w := by
  let := cs
  set z := (cs.chartAt y).symm w with hz
  have hzs : z ∈ (cs.chartAt y).source := (cs.chartAt y).map_target hw
  have hz1 : z.1 ∈ (chartAt (EuclideanHalfSpace n) y.1).source := by
    have h := hzs
    rw [(hcs.1 y).1] at h
    exact h
  have hzw : dropZero n (extChartAt (𝓡∂ n) y.1 z.1) = w := by
    have h := (cs.chartAt y).right_inv hw
    rw [← hz, (hcs.1 y).2 z hzs] at h
    exact h
  have h0 := insertZero_dropZero_of_apply_zero (extChartAt_apply_zero_of_mem_boundary hz1 z.2)
  rw [hzw] at h0
  exact h0.symm

/-- For restricted charts on `∂M`, the inclusion `∂M → M` has differential `insertZero` at every
boundary point, in the preferred charts. -/
theorem hasMFDerivAt_subtypeVal
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M))
    (hcs : ChartsRestrict cs) (y : (𝓡∂ n).boundary M) :
    letI := cs
    HasMFDerivAt (𝓡 (n - 1)) (𝓡∂ n) (Subtype.val : (𝓡∂ n).boundary M → M) y (insertZeroL n) := by
  let := cs
  have hmem : (cs.chartAt y).target ∈ 𝓝 (extChartAt (𝓡 (n - 1)) y y) :=
    (cs.chartAt y).open_target.mem_nhds ((cs.chartAt y).map_source (cs.mem_chart_source y))
  have hd : HasFDerivAt (writtenInExtChartAt (𝓡 (n - 1)) (𝓡∂ n) y
      (Subtype.val : (𝓡∂ n).boundary M → M)) (insertZeroL n) (extChartAt (𝓡 (n - 1)) y y) := by
    refine (insertZeroL n).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with w hw
    exact writtenInExtChartAt_subtypeVal cs hcs y hw
  have hd' : HasFDerivWithinAt (writtenInExtChartAt (𝓡 (n - 1)) (𝓡∂ n) y
      (Subtype.val : (𝓡∂ n).boundary M → M)) (insertZeroL n) (range (𝓡 (n - 1)))
      (extChartAt (𝓡 (n - 1)) y y) := by
    rw [modelWithCornersSelf_coe, range_id]
    exact hd.hasFDerivWithinAt
  exact ⟨continuous_subtype_val.continuousAt, hd'⟩

/-- For restricted charts on `∂M`, the differential of the inclusion `∂M → M` in the preferred
charts is `z ↦ (0, z)`: the differential half of the header's `InclusionStatement`. -/
theorem mfderiv_subtypeVal
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M))
    (hcs : ChartsRestrict cs) (y : (𝓡∂ n).boundary M) (v : EuclideanSpace ℝ (Fin (n - 1))) :
    letI := cs
    (mfderiv (𝓡 (n - 1)) (𝓡∂ n) (Subtype.val : (𝓡∂ n).boundary M → M) y v :
      EuclideanSpace ℝ (Fin n)) = insertZero n v := by
  let := cs
  rw [(hasMFDerivAt_subtypeVal cs hcs y).mfderiv]
  rfl

/-- For restricted charts on `∂M`, the inclusion `∂M → M` is smooth. -/
theorem contMDiff_subtypeVal
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M))
    (hcs : ChartsRestrict cs) :
    letI := cs
    ContMDiff (𝓡 (n - 1)) (𝓡∂ n) ∞ (Subtype.val : (𝓡∂ n).boundary M → M) := by
  let := cs
  intro y
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  refine ((insertZeroL n).contDiff.contDiffAt).congr_of_eventuallyEq ?_
  have hmem : (cs.chartAt y).target ∈ 𝓝 (extChartAt (𝓡 (n - 1)) y y) :=
    (cs.chartAt y).open_target.mem_nhds ((cs.chartAt y).map_source (cs.mem_chart_source y))
  filter_upwards [hmem] with w hw
  exact writtenInExtChartAt_subtypeVal cs hcs y hw

end Manifold.BoundaryChart
