import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts

namespace Manifold.BoundaryChart

open scoped Manifold ContDiff

open Manifold Manifold.BoundaryStatement Manifold.BoundaryChartChange Set

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- For restricted charts on `∂M`, `(0, w)` lies in the target of M's extended chart at `y` when
`w` lies in the target of the chart of `∂M` at `y`, and the inverse chart of `∂M` at `w` is the
inverse of M's extended chart at `(0, w)`. -/
theorem chartsRestrict_symm
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M))
    (hcs : ChartsRestrict cs) (y : (𝓡∂ n).boundary M) {w : EuclideanSpace ℝ (Fin (n - 1))}
    (hw : w ∈ (cs.chartAt y).target) :
    insertZero n w ∈ (extChartAt (𝓡∂ n) y.1).target ∧
      ((cs.chartAt y).symm w : M) = (extChartAt (𝓡∂ n) y.1).symm (insertZero n w) := by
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
  have hs : z.1 ∈ (extChartAt (𝓡∂ n) y.1).source := by rwa [extChartAt_source]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact (extChartAt (𝓡∂ n) y.1).map_source hs
  · rw [h0, (extChartAt (𝓡∂ n) y.1).left_inv hs]

/-- The boundary chart change is smooth wherever `(0, w)` lies in the source of M's chart
change. -/
theorem contDiffOn_boundaryTransition' (x x' : M) :
    ContDiffOn ℝ ∞ (boundaryTransition x x')
      (insertZero n ⁻¹' ((extChartAt (𝓡∂ n) x).symm ≫ extChartAt (𝓡∂ n) x').source) := by
  have hM : ContDiffOn ℝ ∞ (transition x x')
      ((extChartAt (𝓡∂ n) x).symm ≫ extChartAt (𝓡∂ n) x').source :=
    contDiffOn_ext_coord_change x' x
  have hc := hM.comp (insertZeroL n).contDiff.contDiffOn fun w hw => hw
  exact (dropZeroL n).contDiff.comp_contDiffOn hc

/-- For restricted charts on `∂M`, the chart change from the chart at `y` to the chart at `y'`
is the boundary chart change `boundaryTransition y y'` on its source, and `(0, w)` lies in the
source of M's chart change there. -/
theorem chartsRestrict_trans
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M))
    (hcs : ChartsRestrict cs) (y y' : (𝓡∂ n).boundary M) {w : EuclideanSpace ℝ (Fin (n - 1))}
    (hw : w ∈ ((cs.chartAt y).symm ≫ₕ cs.chartAt y').source) :
    insertZero n w ∈ ((extChartAt (𝓡∂ n) y.1).symm ≫ extChartAt (𝓡∂ n) y'.1).source ∧
      ((cs.chartAt y).symm ≫ₕ cs.chartAt y') w = boundaryTransition y.1 y'.1 w := by
  rw [OpenPartialHomeomorph.trans_source] at hw
  obtain ⟨hw, hw'⟩ := hw
  obtain ⟨ht, hsymm⟩ := chartsRestrict_symm cs hcs y hw
  have hw'' : ((cs.chartAt y).symm w).1 ∈ (chartAt (EuclideanHalfSpace n) y'.1).source := by
    have h : (cs.chartAt y).symm w ∈ (cs.chartAt y').source := hw'
    rw [(hcs.1 y').1] at h
    exact h
  refine ⟨⟨ht, ?_⟩, ?_⟩
  · change (extChartAt (𝓡∂ n) y.1).symm (insertZero n w) ∈ (extChartAt (𝓡∂ n) y'.1).source
    rw [← hsymm, extChartAt_source]
    exact hw''
  · change cs.chartAt y' ((cs.chartAt y).symm w) = _
    rw [(hcs.1 y').2 _ hw']
    change dropZero n (extChartAt (𝓡∂ n) y'.1 ((cs.chartAt y).symm w).1) = _
    rw [hsymm]
    rfl

/-- Every charted space on `∂M` of restricted charts makes `∂M` a smooth `(n - 1)`-manifold. -/
theorem isManifold_of_chartsRestrict
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M))
    (hcs : ChartsRestrict cs) :
    letI := cs
    IsManifold (𝓡 (n - 1)) ∞ ((𝓡∂ n).boundary M) := by
  let := cs
  refine isManifold_of_contDiffOn (𝓡 (n - 1)) ∞ ((𝓡∂ n).boundary M) fun e e' he he' => ?_
  have hat : cs.atlas = range cs.chartAt := hcs.2
  have he2 : e ∈ range cs.chartAt := hat ▸ he
  have he2' : e' ∈ range cs.chartAt := hat ▸ he'
  obtain ⟨y, rfl⟩ := he2
  obtain ⟨y', rfl⟩ := he2'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  refine ((contDiffOn_boundaryTransition' y.1 y'.1).mono fun w hw =>
    (chartsRestrict_trans cs hcs y y' hw).1).congr fun w hw => ?_
  exact (chartsRestrict_trans cs hcs y y' hw).2

end Manifold.BoundaryChart

namespace Manifold.BoundaryChart

open scoped Manifold ContDiff

open Manifold Manifold.BoundaryStatement Manifold.BoundaryChartChange Set

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- `dropZero` kills the first basis vector `e₁`. -/
theorem dropZero_single_zero :
    dropZero n (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = 0 := by
  ext j
  simp [dropZero, Fin.ext_iff]

variable (n) in
/-- The linear isomorphism `ℝ^{n-1} × ℝ ≃ ℝ^n`, `(z, t) ↦ (0, z) + t e₁`; its inverse is
`v ↦ (dropZero v, v₁)`. -/
noncomputable def splitEquivₗ :
    (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun p := insertZero n p.1 + p.2 • EuclideanSpace.single 0 1
  invFun v := (dropZero n v, v 0)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, ← coe_insertZeroL, map_add, add_smul]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, ← coe_insertZeroL, map_smul, smul_add, smul_smul,
      RingHom.id_apply, smul_eq_mul]
  left_inv p := by
    have h1 := dropZero_single_zero (n := n)
    refine Prod.ext ?_ ?_
    · change dropZeroL n (insertZero n p.1 + p.2 • EuclideanSpace.single 0 1) = p.1
      rw [map_add, map_smul, coe_dropZeroL, h1, smul_zero, add_zero, dropZero_insertZero]
    · simp
  right_inv v := by
    ext i
    by_cases h : (i : ℕ) = 0
    · have hi : i = 0 := Fin.ext (by simpa using h)
      subst hi
      simp
    · have hi : (⟨(i : ℕ) - 1 + 1, by have := i.isLt; omega⟩ : Fin n) = i :=
        Fin.ext (by simp only; omega)
      have hi0 : i ≠ 0 := fun h' => h (by simp [h'])
      simp only [insertZero, dropZero, h, dite_false, PiLp.toLp_apply, hi, PiLp.add_apply,
        PiLp.smul_apply, PiLp.single_apply, hi0, if_false, smul_zero, add_zero]

variable (n) in
/-- `splitEquivₗ n` as a continuous linear isomorphism. -/
noncomputable def splitEquiv :
    (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (splitEquivₗ n).toContinuousLinearEquiv

/-- On `ℝ^{n-1} × {0}`, the isomorphism `splitEquiv n` is `insertZero`. -/
theorem splitEquiv_apply_zero (z : EuclideanSpace ℝ (Fin (n - 1))) :
    splitEquiv n (z, 0) = insertZero n z := by
  change insertZero n z + (0 : ℝ) • EuclideanSpace.single 0 1 = insertZero n z
  rw [zero_smul, add_zero]

/-- For restricted charts on `∂M`, the inclusion `∂M → M` is a smooth immersion, with
complement `ℝ`. -/
theorem isImmersion_subtypeVal
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M))
    (hcs : ChartsRestrict cs) :
    letI := cs
    IsImmersion (𝓡 (n - 1)) (𝓡∂ n) ∞ (Subtype.val : (𝓡∂ n).boundary M → M) := by
  let := cs
  have hM : IsManifold (𝓡 (n - 1)) ∞ ((𝓡∂ n).boundary M) := isManifold_of_chartsRestrict cs hcs
  refine ⟨ℝ, inferInstance, inferInstance, fun y => ⟨
    { domChart := cs.chartAt y
      codChart := chartAt (EuclideanHalfSpace n) y.1
      mem_domChart_source := mem_chart_source _ y
      mem_codChart_source := mem_chart_source _ y.1
      domChart_mem_maximalAtlas := IsManifold.chart_mem_maximalAtlas y
      codChart_mem_maximalAtlas := IsManifold.chart_mem_maximalAtlas y.1
      source_subset_preimage_source := fun z hz => by
        have h := hz
        rw [(hcs.1 y).1] at h
        exact h
      property := ⟨splitEquiv n, fun w hw => ?_⟩ }⟩⟩
  rw [OpenPartialHomeomorph.extend_target] at hw
  have hw' : w ∈ (cs.chartAt y).target := hw.1
  exact (writtenInExtChartAt_subtypeVal cs hcs y hw').trans (splitEquiv_apply_zero w).symm

/-- For restricted charts on `∂M`, the inclusion `∂M → M` is a smooth embedding. -/
theorem isSmoothEmbedding_subtypeVal
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M))
    (hcs : ChartsRestrict cs) :
    letI := cs
    IsSmoothEmbedding (𝓡 (n - 1)) (𝓡∂ n) ∞ (Subtype.val : (𝓡∂ n).boundary M → M) := by
  let := cs
  exact ⟨isImmersion_subtypeVal cs hcs, Topology.IsEmbedding.subtypeVal⟩

variable (M) in
/-- P6: for restricted charts on `∂M`, the inclusion `∂M → M` is a smooth embedding whose
differential in the preferred charts is `z ↦ (0, z)`: the header's `InclusionStatement`. -/
theorem inclusion : InclusionStatement (n := n) M :=
  fun cs hcs => ⟨isSmoothEmbedding_subtypeVal cs hcs, mfderiv_subtypeVal cs hcs⟩

end Manifold.BoundaryChart

namespace Manifold.BoundaryChartChange

open scoped Manifold ContDiff

open Manifold Manifold.BoundaryStatement

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- Milnor–Stasheff's induced orientation of `τ^{n-1}(∂M)` for a Hausdorff σ-compact `M`: for
restricted charts on `∂M`, every orientation `o` of `M` induces an orientation of the manifold
`∂M` that agrees at every boundary point with `FormOrientation.boundary o`. -/
def BoundaryOrientationStatementT2 : Prop :=
  ∀ [T2Space M] [SigmaCompactSpace M], BoundaryOrientationStatement (n := n) M

/-- The old statement implies the proposed one: the proposed one only adds hypotheses. -/
theorem boundaryOrientationStatementT2_of
    (h : BoundaryOrientationStatement (n := n) M) : BoundaryOrientationStatementT2 n M :=
  fun {_ _} => h

end Manifold.BoundaryChartChange
