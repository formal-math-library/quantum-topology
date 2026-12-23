/-
Charts that are products along a collar of the boundary.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.Manifold.FiniteSetChart
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SurfaceSlab
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RetractionCoordinates

/-!
# Charts along a collar

A map of an open set of a 3-manifold onto an open set of the half-space that is smooth, keeps the
boundary and has injective differential is a chart of the smooth structure. So the height of a
collar and the coordinates of the projection in a chart of the boundary make a chart.

## Main results

* `Canon.mem_maximalAtlas_of_injective_mfderiv`
* `Canon.contMDiffAt_boundary_codRestrict`
* `Canon.CutFrame.exists_productChart`
-/

noncomputable section

open Set Function Filter Topology
open Manifold.BoundaryChart
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **A smooth homeomorphism to the half-space with injective differential is a chart.** -/
theorem mem_maximalAtlas_of_injective_mfderiv
    {K : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hK : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun z => (K z).val) K.source)
    (hb : ∀ z ∈ K.source, (K z).val 0 = 0 ↔ z ∈ manifoldBoundary 3 M)
    (hd : ∀ z ∈ K.source, ∀ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun y => (K y).val) z v =
        (0 : EuclideanSpace ℝ (Fin 3)) → v = 0) :
    K ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M := by
  refine StructureGroupoid.mem_maximalAtlas_of_forall_restr fun z hz => ?_
  set e := chartAt (EuclideanHalfSpace 3) z
  have he : e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M := IsManifold.chart_mem_maximalAtlas z
  have hze : z ∈ e.source := mem_chart_source _ z
  set W : Set (EuclideanSpace ℝ (Fin 3)) := (𝓡∂ 3).symm ⁻¹' (e.target ∩ e.symm ⁻¹' K.source)
  have hW : IsOpen W :=
    (e.isOpen_inter_preimage_symm K.open_source).preimage (𝓡∂ 3).continuous_symm
  set F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => (K (e.symm ((𝓡∂ 3).symm q))).val
  have hF : ContDiffOn ℝ ∞ F (W ∩ upperHalf) :=
    (hK.comp ((contMDiffOn_chart_symm_model he).mono fun q hq => ⟨hq.1.1, hq.2⟩)
      fun q hq => hq.1.2).contDiffOn
  have hpW : (e z).val ∈ W := by
    show (𝓡∂ 3).symm (e z).val ∈ e.target ∩ e.symm ⁻¹' K.source
    rw [show (𝓡∂ 3).symm (e z).val = e z from (𝓡∂ 3).left_inv (e z)]
    exact ⟨e.map_source hze, by rwa [mem_preimage, e.left_inv hze]⟩
  have hdiff := ((hK.contMDiffAt (K.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
    ).hasMFDerivAt
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun y => (K y).val) z
  have hD : HasFDerivWithinAt F D (W ∩ upperHalf) (e z).val := by
    refine (hdiff.2.congr_of_eventuallyEq (Eventually.of_forall fun q => rfl) rfl).mono
      fun q hq => ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hq.2
  have hinj : Injective D.toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun v hv => hd z hz v hv
  obtain ⟨e', hpe', he'm, he'⟩ := exists_openPartialHomeomorph_halfSpace (F := F) hW hF
    (p := e z) hpW ((LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv) hD fun q hq => by
      refine ⟨(K _).2, (hb _ hq.1.2).trans ?_⟩
      rw [manifoldBoundary_eq_boundary, mem_boundary_iff_chart_zero e (e.map_target hq.1.1),
        chart_symm_model_symm hq.2 hq.1.1]
  have hsub : ∀ y ∈ (e.trans e').source, y ∈ K.source ∧ e' (e y) = K y := fun y hy => by
    obtain ⟨⟨-, hW'⟩, hval⟩ := he' _ hy.2
    have hy' : e.symm ((𝓡∂ 3).symm (e y).val) = y := by
      rw [show (𝓡∂ 3).symm (e y).val = e y from (𝓡∂ 3).left_inv _, e.left_inv hy.1]
    refine ⟨(congrArg (· ∈ K.source) hy').mp hW', Subtype.ext (hval.trans ?_)⟩
    exact congrArg (fun w => (K w).val) hy'
  refine ⟨(e.trans e').source, (e.trans e').open_source, ⟨hze, hpe'⟩,
    StructureGroupoid.mem_maximalAtlas_of_eqOnSource ⟨?_, ?_⟩ (trans_mem_maximalAtlas he he'm)⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ (e.trans e').open_source]
    exact inter_eq_right.2 fun y hy => (hsub y hy).1
  · intro y hy
    rw [OpenPartialHomeomorph.restr_source' _ _ (e.trans e').open_source] at hy
    exact (hsub y hy.2).2.symm

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The boundary as the zeros of the height of a collar. -/
theorem IsSurfaceCollar.height_eq_zero_iff {S : Set M}
    {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} {ρ : M → M} {τ : M → ℝ}
    (hc : IsSurfaceCollar S c ρ τ) {z : M} (hz : z ∈ range c) :
    τ z = 0 ↔ z ∈ manifoldBoundary 3 M := by
  obtain ⟨p, rfl⟩ := hz
  rw [hc.height_apply]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [show p = (p.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext h), hc.apply_zero]
    exact p.1.2
  · rw [show p = (⟨c p, h⟩, ⟨0, by simp⟩) from
      hc.isOpenEmbedding.injective (hc.apply_zero ⟨c p, h⟩).symm]

/-- A smooth map into the manifold with values in the boundary is smooth into the boundary. -/
theorem contMDiffAt_boundary_codRestrict {N : Type*} [TopologicalSpace N]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I : ModelWithCorners ℝ E' H'} [ChartedSpace H' N] {f : N → (𝓡∂ 3).boundary M} {x : N}
    (hf : ContMDiffAt I (𝓡∂ 3) ∞ (fun y => (f y : M)) x) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
      boundaryChartedSpace 3 M
    ContMDiffAt I (𝓡 2) ∞ f x := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    boundaryChartedSpace 3 M
  rw [contMDiffAt_iff_target] at hf ⊢
  refine ⟨IsInducing.subtypeVal.continuousAt_iff.2 hf.1, ?_⟩
  exact ((Manifold.BoundaryChartChange.dropZeroL 3).contDiff.contMDiff.contMDiffAt.comp x
    hf.2).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)

/-- Forgetting the first coordinate in three dimensions. -/
theorem dropZero_three (v : EuclideanSpace ℝ (Fin 3)) :
    Manifold.BoundaryStatement.dropZero 3 v = !₂[v 1, v 2] := by
  ext j
  fin_cases j <;> rfl

/-- The first coordinate and the others of a point put together. -/
theorem dropZero_smul_add_insertZero (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Manifold.BoundaryStatement.insertZero 3 w : EuclideanSpace ℝ (Fin 3)) 0 = t ∧
      Manifold.BoundaryStatement.dropZero 3 (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Manifold.BoundaryStatement.insertZero 3 w) = w := by
  constructor
  · simp [Manifold.BoundaryStatement.insertZero]
  · ext j
    fin_cases j <;>
      simp [Manifold.BoundaryStatement.insertZero, Manifold.BoundaryStatement.dropZero]

open Manifold.BoundaryChartChange Manifold.BoundaryStatement in
/-- **The chart of a boundary chart and the height of the collar**, cut off at a height. -/
theorem CutFrame.exists_productChart [T2Space M] {S : Set M} (D : CutFrame S)
    (a : (𝓡∂ 3).boundary M)
    (Θ : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) (EuclideanSpace ℝ (Fin 2)))
    (hΘ : letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
        boundaryChartedSpace 3 M
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ Θ Θ.source ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ Θ.symm Θ.target)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M,
      e.target = {p | p.1 0 < 1 ∧ !₂[p.1 1, p.1 2] ∈ Θ.target} ∧
      ∀ z ∈ e.source, z ∈ range D.collar ∧ D.height z < δ ∧ D.height z = δ * (e z).1 0 ∧
        ∃ hz : D.proj z ∈ (𝓡∂ 3).boundary M,
          ⟨D.proj z, hz⟩ ∈ Θ.source ∧ Θ ⟨D.proj z, hz⟩ = !₂[(e z).1 1, (e z).1 2] := by
  classical
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    boundaryChartedSpace 3 M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) := isManifold_boundary 3 M
  obtain ⟨hΘs, hΘi⟩ := hΘ
  have hbd : manifoldBoundary 3 M = (𝓡∂ 3).boundary M := manifoldBoundary_eq_boundary
  have hcol := D.isCollar
  -- the collar over the chart
  let κ : manifoldBoundary 3 M ≃ₜ (𝓡∂ 3).boundary M := Homeomorph.setCongr hbd
  let U : Set (manifoldBoundary 3 M × Ico (0 : ℝ) 1) :=
    {p | κ p.1 ∈ Θ.source ∧ (p.2 : ℝ) < δ}
  have hU : IsOpen U := (Θ.open_source.preimage (κ.continuous.comp continuous_fst)).inter
    (isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd))
  set O : Set M := D.collar '' U
  have hO : IsOpen O := hcol.isOpenEmbedding.isOpenMap _ hU
  have hOc : O ⊆ range D.collar := image_subset_range _ _
  let pr : M → (𝓡∂ 3).boundary M := fun z =>
    if h : D.proj z ∈ (𝓡∂ 3).boundary M then ⟨D.proj z, h⟩ else a
  have hpr : ∀ z ∈ range D.collar, (pr z : M) = D.proj z := by
    rintro _ ⟨p, rfl⟩
    have h : D.proj (D.collar p) ∈ (𝓡∂ 3).boundary M := by
      rw [hcol.proj_apply, ← hbd]
      exact p.1.2
    simp only [pr, dif_pos h]
  have hpr' : ∀ p, pr (D.collar p) = κ p.1 := fun p => Subtype.ext
    ((hpr _ (mem_range_self p)).trans (hcol.proj_apply p))
  let ψ : M → EuclideanSpace ℝ (Fin 2) := fun z => Θ (pr z)
  let F : M → EuclideanSpace ℝ (Fin 3) := fun z =>
    (max (D.height z / δ) 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + insertZeroL 3 (ψ z)
  have hF0 : ∀ z, F z 0 = max (D.height z / δ) 0 := fun z =>
    (dropZero_smul_add_insertZero _ (ψ z)).1
  have hF1 : ∀ z, dropZero 3 (F z) = ψ z := fun z => (dropZero_smul_add_insertZero _ (ψ z)).2
  let clip : ℝ → Ico (0 : ℝ) 1 := fun t =>
    if h : t ∈ Ico (0 : ℝ) 1 then ⟨t, h⟩ else ⟨0, le_rfl, one_pos⟩
  let T : Set (EuclideanHalfSpace 3) := {p | p.1 0 < 1 ∧ !₂[p.1 1, p.1 2] ∈ Θ.target}
  let inv : EuclideanHalfSpace 3 → M := fun p =>
    D.collar (κ.symm (Θ.symm (dropZero 3 p.1)), clip (δ * p.1 0))
  have hclip : ∀ p ∈ T, (clip (δ * p.1 0) : ℝ) = δ * p.1 0 := fun p hp => by
    have h : δ * p.1 0 ∈ Ico (0 : ℝ) 1 := ⟨mul_nonneg hδ.le p.2, by nlinarith [hp.1, p.2]⟩
    simp only [clip, dif_pos h]
  have hT : ∀ p ∈ T, dropZero 3 p.1 ∈ Θ.target := fun p hp => by
    rw [dropZero_three]; exact hp.2
  have hcoll : ∀ q ∈ U, D.height (D.collar q) = q.2 ∧ F (D.collar q) 0 = q.2 / δ ∧
      dropZero 3 (F (D.collar q)) = Θ (κ q.1) := fun q hq => by
    rw [hF0, hF1, hcol.height_apply, max_eq_left (div_nonneg q.2.2.1 hδ.le)]
    exact ⟨rfl, rfl, congrArg Θ (hpr' q)⟩
  let e : OpenPartialHomeomorph M (EuclideanHalfSpace 3) :=
  { toFun := fun z => ⟨F z, (hF0 z).symm ▸ le_max_right _ _⟩
    invFun := inv
    source := O
    target := T
    map_source' := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨-, h0, h1⟩ := hcoll q hq
      refine ⟨?_, ?_⟩
      · show F (D.collar q) 0 < 1
        rw [h0, div_lt_one hδ]
        exact hq.2
      · show !₂[F (D.collar q) 1, F (D.collar q) 2] ∈ Θ.target
        rw [← dropZero_three, h1]
        exact Θ.map_source hq.1
    map_target' := fun p hp => by
      refine mem_image_of_mem _ ⟨?_, ?_⟩
      · show κ (κ.symm _) ∈ Θ.source
        rw [κ.apply_symm_apply]
        exact Θ.map_target (hT p hp)
      · show (clip (δ * p.1 0) : ℝ) < δ
        rw [hclip p hp]
        nlinarith [hp.1]
    left_inv' := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨-, h0, h1⟩ := hcoll q hq
      show D.collar (κ.symm (Θ.symm (dropZero 3 (F (D.collar q)))), clip (δ * F (D.collar q) 0)) =
        D.collar q
      rw [h0, h1, Θ.left_inv hq.1, κ.symm_apply_apply, mul_div_cancel₀ _ hδ.ne']
      congr 1
      refine Prod.ext rfl ?_
      simp only [clip, dif_pos q.2.2]
    right_inv' := fun p hp => by
      set q : manifoldBoundary 3 M × Ico (0 : ℝ) 1 :=
        (κ.symm (Θ.symm (dropZero 3 p.1)), clip (δ * p.1 0))
      have hq : q ∈ U := ⟨by
        show κ (κ.symm _) ∈ Θ.source
        rw [κ.apply_symm_apply]
        exact Θ.map_target (hT p hp), by
        show (clip (δ * p.1 0) : ℝ) < δ
        rw [hclip p hp]
        nlinarith [hp.1]⟩
      obtain ⟨-, h0, h1⟩ := hcoll q hq
      rw [show (q.2 : ℝ) = δ * p.1 0 from hclip p hp, mul_div_cancel_left₀ _ hδ.ne'] at h0
      rw [show κ q.1 = _ from κ.apply_symm_apply _, Θ.right_inv (hT p hp)] at h1
      refine Subtype.ext (PiLp.ext fun i => ?_)
      have h2 := fun j => congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w j) h1
      fin_cases i
      · exact h0
      · exact h2 0
      · exact h2 1
    open_source := hO
    open_target := (isOpen_Iio.preimage
      ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 0).comp
        continuous_subtype_val)).inter
      (Θ.open_target.preimage ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
        !₂[v 1, v 2]).comp continuous_subtype_val))
    continuousOn_toFun := by
      refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      refine ((((hcol.smooth_height.continuousOn.mono hOc).div_const δ).sup
        continuousOn_const).smul continuousOn_const).add
        ((insertZeroL 3).continuous.comp_continuousOn (Θ.continuousOn.comp ?_ ?_))
      · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
        exact (hcol.smooth_proj.continuousOn.mono hOc).congr fun z hz => hpr z (hOc hz)
      · rintro _ ⟨q, hq, rfl⟩
        rw [hpr']
        exact hq.1
    continuousOn_invFun := by
      refine hcol.isOpenEmbedding.continuous.comp_continuousOn (ContinuousOn.prodMk
        (κ.symm.continuous.comp_continuousOn (Θ.continuousOn_symm.comp
          ((dropZeroL 3).continuous.comp continuous_subtype_val).continuousOn hT)) ?_)
      refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      exact (continuous_const.mul ((by fun_prop :
        Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 0).comp continuous_subtype_val)
          ).continuousOn.congr hclip }
  -- smoothness
  have hprΘ : ∀ z ∈ O, pr z ∈ Θ.source := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hpr']
    exact hq.1
  have hψ : ContMDiffOn (𝓡∂ 3) (𝓡 2) ∞ ψ O := fun z hz => by
    have h1 : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (fun y => (pr y : M)) z :=
      (hcol.smooth_proj.contMDiffAt (hcol.isOpenEmbedding.isOpen_range.mem_nhds (hOc hz))
        ).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hcol.isOpenEmbedding.isOpen_range.mem_nhds (hOc hz)) hpr)
    exact ((hΘs.contMDiffAt (Θ.open_source.mem_nhds (hprΘ z hz))).comp z
      (contMDiffAt_boundary_codRestrict h1)).contMDiffWithinAt
  have hFeq : ∀ z ∈ O,
      F z = (D.height z / δ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + insertZeroL 3 (ψ z) := by
    rintro _ ⟨q, hq, rfl⟩
    simp only [F]
    rw [max_eq_left]
    rw [hcol.height_apply]
    exact div_nonneg q.2.2.1 hδ.le
  have hFs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ F O :=
    ((((hcol.smooth_height.mono hOc).div_const δ).smul contMDiffOn_const).add
      ((insertZeroL 3).contDiff.contMDiff.comp_contMDiffOn hψ)).congr hFeq
  refine ⟨e, mem_maximalAtlas_of_injective_mfderiv hFs (fun z hz => ?_) (fun z hz v hv => ?_),
    rfl, fun z hz => ?_⟩
  · show F z 0 = 0 ↔ _
    rw [← hcol.height_eq_zero_iff (hOc hz)]
    obtain ⟨q, hq, rfl⟩ := hz
    rw [(hcoll q hq).1, (hcoll q hq).2.1, div_eq_zero_iff, or_iff_left hδ.ne']
  · have hzn := hO.mem_nhds hz
    have hFd := ((hFs.contMDiffAt hzn).mdifferentiableAt (by simp)).hasMFDerivAt
    set DF := mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F z
    have hDF : DF v = (0 : EuclideanSpace ℝ (Fin 3)) := hv
    -- the height
    have hτ : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height z v = (0 : ℝ) := by
      have heq : D.height =ᶠ[𝓝 z]
          ((δ • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∘ F) :=
        eventuallyEq_of_mem hzn fun y hy => by
          obtain ⟨q, hq, rfl⟩ := hy
          show D.height (D.collar q) = δ * F (D.collar q) 0
          rw [(hcoll q hq).1, (hcoll q hq).2.1, mul_div_cancel₀ _ hδ.ne']
      rw [(((ContinuousLinearMap.hasFDerivAt _).hasMFDerivAt).comp z hFd
        ).congr_of_eventuallyEq heq |>.mfderiv]
      show (δ • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) (DF v) = 0
      rw [hDF, map_zero]
    -- the projection
    have hρ : mfderiv (𝓡∂ 3) (𝓡∂ 3) D.proj z v = (0 : EuclideanSpace ℝ (Fin 3)) := by
      have hg : ContMDiffAt (𝓡 2) (𝓡∂ 3) ∞ (fun w => (Θ.symm w : M)) (ψ z) :=
        (contMDiff_subtypeVal (n := 3) _ (chartsRestrict_boundaryChartedSpace 3 M) _).comp _
          (hΘi.contMDiffAt (Θ.open_target.mem_nhds (Θ.map_source (hprΘ z hz))))
      have hψd : HasMFDerivAt (𝓡∂ 3) (𝓡 2) ψ z ((dropZeroL 3).comp DF) :=
        (((dropZeroL 3).hasFDerivAt).hasMFDerivAt.comp z hFd).congr_of_eventuallyEq
          (Eventually.of_forall fun y => (hF1 y).symm)
      have heq : D.proj =ᶠ[𝓝 z] ((fun w => (Θ.symm w : M)) ∘ ψ) :=
        eventuallyEq_of_mem hzn fun y hy => by
          show D.proj y = (Θ.symm (Θ (pr y)) : M)
          rw [Θ.left_inv (hprΘ y hy), hpr y (hOc hy)]
      rw [((hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp z hψd).congr_of_eventuallyEq heq
        |>.mfderiv]
      show mfderiv (𝓡 2) (𝓡∂ 3) (fun w => (Θ.symm w : M)) (ψ z) (dropZeroL 3 (DF v)) = _
      rw [hDF, map_zero]
      exact map_zero _
    exact hcol.injective_mfderiv z (hOc hz) v hρ hτ
  · obtain ⟨q, hq, rfl⟩ := hz
    obtain ⟨hh, h0, h1⟩ := hcoll q hq
    refine ⟨mem_range_self q, hh.trans_lt hq.2, ?_, ?_⟩
    · show _ = δ * F (D.collar q) 0
      rw [hh, h0, mul_div_cancel₀ _ hδ.ne']
    · have hm : D.proj (D.collar q) ∈ (𝓡∂ 3).boundary M := by
        rw [hcol.proj_apply, ← hbd]
        exact q.1.2
      have hk : (⟨D.proj (D.collar q), hm⟩ : (𝓡∂ 3).boundary M) = κ q.1 :=
        Subtype.ext (hcol.proj_apply q)
      refine ⟨hm, hk ▸ hq.1, ?_⟩
      show _ = !₂[F (D.collar q) 1, F (D.collar q) 2]
      rw [← dropZero_three, h1, hk]

end Canon

end
