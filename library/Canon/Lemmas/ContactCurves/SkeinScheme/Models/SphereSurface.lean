/-
The Riemann sphere as a Riemann surface with empty boundary in the model half-plane.
-/
import Canon.Lemmas.SkeinCount.DiscModel
import Canon.Models.RiemannSphereOnePoint
import Canon.Geometry.SkeinCount.Curve

/-!
# The sphere as a bordered surface

The coordinates `z` and `1 / z` on the discs of radius two, moved up by `3 i`, are charts of
`OnePoint ℂ` in the upper half-plane whose images miss the real line.  They make it a Riemann
surface with boundary whose boundary is empty, with its complex orientation.

## Main definitions

* `ContactCurves.SkeinScheme.SphereSurface.chart`: the two charts.
* `ContactCurves.SkeinScheme.SphereSurface.orientation`: the complex orientation.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc Canon.Models.RiemannSphereOnePoint

namespace ContactCurves.SkeinScheme.SphereSurface

/-- The point `3 i`, by which the charts are moved up. -/
def lift : ℂ := ⟨0, 3⟩

theorem im_add_lift {z : ℂ} (hz : ‖z‖ < 2) : 1 < (z + lift).im := by
  have := (abs_le.1 (Complex.abs_im_le_norm z)).1
  simp [lift]
  linarith

/-- The disc of radius two, moved up into the half-plane. -/
def raised : OpenPartialHomeomorph ℂ (EuclideanHalfSpace 2) where
  toFun z := ofComplex (z + lift)
  invFun v := toComplex v - lift
  source := Metric.ball 0 2
  target := (fun v => toComplex v - lift) ⁻¹' Metric.ball 0 2
  map_source' z hz := by
    have := im_add_lift (mem_ball_zero_iff.1 hz)
    simp [toComplex_ofComplex (show 0 ≤ (z + lift).im by linarith), mem_ball_zero_iff.1 hz]
  map_target' v hv := hv
  left_inv' z hz := by
    have := im_add_lift (mem_ball_zero_iff.1 hz)
    simp [toComplex_ofComplex (show 0 ≤ (z + lift).im by linarith)]
  right_inv' v _ := by simp [ofComplex_toComplex]
  open_source := Metric.isOpen_ball
  open_target := Metric.isOpen_ball.preimage
    (continuous_toComplex.sub continuous_const)
  continuousOn_toFun := (continuous_ofComplex.comp (continuous_id.add continuous_const)).continuousOn
  continuousOn_invFun := (continuous_toComplex.sub continuous_const).continuousOn

theorem toComplex_raised {z : ℂ} (hz : ‖z‖ < 2) : toComplex (raised z) = z + lift :=
  toComplex_ofComplex (le_of_lt (by linarith [im_add_lift hz]))

/-- The coordinate `z`, and for `true` the coordinate `1 / z`. -/
def coord : Bool → OpenPartialHomeomorph (OnePoint ℂ) ℂ
  | false => chartZero
  | true => chartInfty

/-- The inverse of a coordinate, on the whole plane. -/
def param : Bool → ℂ → OnePoint ℂ
  | false => (↑)
  | true => fun z => sphereInv (z : OnePoint ℂ)

theorem coord_symm (b : Bool) (z : ℂ) : (coord b).symm z = param b z := by
  cases b
  · exact chartZero_symm_apply z
  · exact chartInfty_symm_apply z

theorem coord_target (b : Bool) : (coord b).target = univ := by
  cases b
  · exact chartZero_target
  · exact chartInfty_target

theorem param_mem_source (b : Bool) (z : ℂ) : param b z ∈ (coord b).source :=
  coord_symm b z ▸ (coord b).map_target (coord_target b ▸ mem_univ z)

theorem coord_param (b : Bool) (z : ℂ) : coord b (param b z) = z := by
  rw [← coord_symm b z]
  exact (coord b).right_inv (coord_target b ▸ mem_univ z)

theorem param_coord {b : Bool} {x : OnePoint ℂ} (hx : x ∈ (coord b).source) :
    param b (coord b x) = x := by
  rw [← coord_symm b]
  exact (coord b).left_inv hx

theorem continuous_param (b : Bool) : Continuous (param b) := by
  cases b
  · exact OnePoint.continuous_coe
  · exact continuous_sphereInv.comp OnePoint.continuous_coe

/-- The chart of one coordinate. -/
def chart (b : Bool) : OpenPartialHomeomorph (OnePoint ℂ) (EuclideanHalfSpace 2) :=
  coord b ≫ₕ raised

theorem mem_chart_source {b : Bool} {x : OnePoint ℂ} :
    x ∈ (chart b).source ↔ x ∈ (coord b).source ∧ ‖coord b x‖ < 2 := by
  simp [chart, raised]

open Classical in
/-- The index of the chart at a point. -/
def index (x : OnePoint ℂ) : Bool :=
  decide (x ∉ (chart false).source)

theorem mem_source_index (x : OnePoint ℂ) : x ∈ (chart (index x)).source := by
  classical
  by_cases h : x ∈ (chart false).source
  · simp [index, h]
  simp only [index, h, not_false_eq_true, decide_true]
  rw [mem_chart_source] at h ⊢
  cases x using OnePoint.rec with
  | infty =>
    have e : coord true (OnePoint.infty : OnePoint ℂ) = 0 := by
      have h' := coord_param true 0
      simpa [param] using h'
    refine ⟨?_, by rw [e, norm_zero]; norm_num⟩
    simpa [param] using param_mem_source true 0
  | coe z =>
    have hz : 2 ≤ ‖z‖ := by
      by_contra hlt
      exact h ⟨param_mem_source false z, by
        rw [show coord false (z : OnePoint ℂ) = z from coord_param false z]
        exact lt_of_not_ge hlt⟩
    have hz0 : z ≠ 0 := fun e => by norm_num [e] at hz
    have e : (z : OnePoint ℂ) = param true z⁻¹ := by
      show _ = sphereInv _
      rw [sphereInv_coe_of_ne (inv_ne_zero hz0), inv_inv]
    rw [e, coord_param, norm_inv]
    refine ⟨param_mem_source true _, ?_⟩
    calc ‖z‖⁻¹ ≤ 2⁻¹ := by gcongr
      _ < 2 := by norm_num

/-- The two charts are an atlas. -/
@[reducible] def charts : ChartedSpace (EuclideanHalfSpace 2) (OnePoint ℂ) where
  atlas := range chart
  chartAt x := chart (index x)
  mem_chart_source := mem_source_index
  chart_mem_atlas x := ⟨index x, rfl⟩

attribute [local instance] charts

theorem chartAt_eq (x : OnePoint ℂ) : chartAt (EuclideanHalfSpace 2) x = chart (index x) := rfl

theorem toComplex_chart {b : Bool} {x : OnePoint ℂ} (hx : x ∈ (chart b).source) :
    toComplex (chart b x) = coord b x + lift :=
  toComplex_raised (mem_chart_source.1 hx).2

/-- A change of the two coordinates, read in the half-plane. -/
def transMap (b c : Bool) (w : ℂ) : ℂ :=
  if b = c then w else (w - lift)⁻¹ + lift

/-- Where that change is holomorphic. -/
def transDomain (b c : Bool) : Set ℂ :=
  if b = c then univ else {w | w ≠ lift}

theorem isOpen_transDomain (b c : Bool) : IsOpen (transDomain b c) := by
  unfold transDomain
  split_ifs
  · exact isOpen_univ
  · exact isOpen_ne

theorem differentiableOn_transMap (b c : Bool) :
    DifferentiableOn ℂ (transMap b c) (transDomain b c) := by
  unfold transMap transDomain
  split_ifs
  · exact differentiableOn_id
  · intro w hw
    exact (((differentiableAt_fun_id.sub_const lift).fun_inv (sub_ne_zero.2 hw)).add_const
      lift).differentiableWithinAt

theorem coord_param_of_ne {b c : Bool} (hbc : b ≠ c) {z : ℂ}
    (hz : param b z ∈ (coord c).source) : z ≠ 0 ∧ coord c (param b z) = z⁻¹ := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    cases b <;> cases c <;> simp_all [param, coord, chartZero_source, chartInfty_source]
  refine ⟨hz0, ?_⟩
  have e : param b z = param c z⁻¹ := by
    cases b <;> cases c <;>
      first
        | exact absurd rfl hbc
        | simp [param, sphereInv_coe_of_ne hz0, sphereInv_coe_of_ne (inv_ne_zero hz0)]
  rw [e, coord_param]

/-- The change of charts in complex coordinates. -/
theorem trans_spec {b c : Bool} {v : EuclideanHalfSpace 2}
    (hv : v ∈ ((chart b).symm ≫ₕ chart c).source) :
    toComplex v ∈ transDomain b c ∧
      toComplex (chart c ((chart b).symm v)) = transMap b c (toComplex v) := by
  obtain ⟨hv1, hv2⟩ := hv
  have hv1' : toComplex v - lift ∈ Metric.ball (0 : ℂ) 2 := by
    simpa [chart, raised, coord_target] using hv1
  have e : (chart b).symm v = param b (toComplex v - lift) := by
    show (coord b).symm (raised.symm v) = _
    rw [coord_symm]
    rfl
  replace hv2 : (chart b).symm v ∈ (chart c).source := hv2
  rw [e] at hv2
  obtain ⟨hc, -⟩ := mem_chart_source.1 hv2
  rw [e, toComplex_chart hv2]
  by_cases hbc : b = c
  · subst hbc
    simp [transDomain, transMap, coord_param]
  · obtain ⟨hz0, hce⟩ := coord_param_of_ne hbc hc
    simp only [transDomain, transMap, if_neg hbc]
    exact ⟨sub_ne_zero.1 hz0, by rw [hce]⟩

/-- The changes of charts are smooth. -/
theorem isManifold : IsManifold (𝓡∂ 2) ∞ (OnePoint ℂ) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨b, rfl⟩ ⟨c, rfl⟩
  let g := fun w : EuclideanSpace ℝ (Fin 2) =>
    SkeinsOnBranes.Disc.planeEquiv.symm (transMap b c (SkeinsOnBranes.Disc.planeEquiv w))
  have hU : IsOpen (SkeinsOnBranes.Disc.planeEquiv ⁻¹' transDomain b c) :=
    (isOpen_transDomain b c).preimage SkeinsOnBranes.Disc.planeEquiv.continuous
  have hg : ContDiffOn ℝ ∞ g (SkeinsOnBranes.Disc.planeEquiv ⁻¹' transDomain b c) :=
    SkeinsOnBranes.Disc.planeEquiv.symm.contDiff.comp_contDiffOn
      ((((differentiableOn_transMap b c).contDiffOn (isOpen_transDomain b c)).restrict_scalars
        ℝ).comp SkeinsOnBranes.Disc.planeEquiv.contDiff.contDiffOn fun _ h => h)
  have key : ∀ u ∈ (𝓡∂ 2).symm ⁻¹' ((chart b).symm ≫ₕ chart c).source ∩ range (𝓡∂ 2),
      u ∈ SkeinsOnBranes.Disc.planeEquiv ⁻¹' transDomain b c ∧
        ((𝓡∂ 2) ∘ ((chart b).symm ≫ₕ chart c) ∘ (𝓡∂ 2).symm) u = g u := by
    rintro u ⟨hu, hur⟩
    obtain ⟨h1, h2⟩ := trans_spec hu
    have hp : toComplex ((𝓡∂ 2).symm u) = SkeinsOnBranes.Disc.planeEquiv u := by
      have h := (𝓡∂ 2).right_inv hur
      simp only [modelWithCornersEuclideanHalfSpace_toFun] at h
      rw [SkeinsOnBranes.Disc.planeEquiv_apply, planeCoord_apply, toComplex, h]
    rw [hp] at h1 h2
    refine ⟨h1, ?_⟩
    show (chart c ((chart b).symm ((𝓡∂ 2).symm u))).val = _
    refine SkeinsOnBranes.Disc.planeEquiv.injective ?_
    show _ = SkeinsOnBranes.Disc.planeEquiv (SkeinsOnBranes.Disc.planeEquiv.symm _)
    rw [ContinuousLinearEquiv.apply_symm_apply, ← h2, SkeinsOnBranes.Disc.planeEquiv_apply,
      planeCoord_apply]
    rfl
  intro w hw
  exact (hg w (key w hw).1).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (hU.mem_nhds (key w hw).1)) |>.congr (fun u hu => (key u hu).2) (key w hw).2

/-- The sphere is a Riemann surface with boundary. -/
theorem surface : BorderedRiemannSurface (OnePoint ℂ) where
  toIsManifold := isManifold
  toT2Space := inferInstance
  isHolomorphicInside := by
    rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    refine BorderedRiemannSurface.isHolomorphicInside_of_eventuallyEq fun z hz hs =>
      ⟨transMap b c, ?_, ?_⟩
    · have h := (trans_spec hs).1
      rw [toComplex_ofComplex hz.le] at h
      exact (differentiableOn_transMap b c).differentiableAt
        ((isOpen_transDomain b c).mem_nhds h)
    · filter_upwards [continuous_ofComplex.continuousAt.eventually
        (((chart b).symm ≫ₕ chart c).open_source.mem_nhds hs),
        Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with u hu hu0
      show toComplex (chart c ((chart b).symm (ofComplex u))) = _
      rw [(trans_spec hu).2, toComplex_ofComplex hu0.le]

attribute [local instance] surface

/-- The chart at a point puts it above the real line. -/
theorem one_lt_extChartAt (x : OnePoint ℂ) : 1 < extChartAt (𝓡∂ 2) x x 0 := by
  have h : extChartAt (𝓡∂ 2) x x 0 = (toComplex (chart (index x) x)).im := rfl
  rw [h, toComplex_chart (mem_source_index x)]
  exact im_add_lift (mem_chart_source.1 (mem_source_index x)).2

/-- The sphere has no boundary. -/
theorem boundary_eq_empty : (𝓡∂ 2).boundary (OnePoint ℂ) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  replace hx : (𝓡∂ 2).IsBoundaryPoint x := hx
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace,
    mem_ofPred_eq] at hx
  linarith [one_lt_extChartAt x]

/-- The change to a chart at a nearby point preserves orientation. -/
theorem det_tangentCoordChange_nonneg {x x₀ : OnePoint ℂ}
    (hx : x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    0 ≤ LinearMap.det ((tangentCoordChange (𝓡∂ 2) x x₀ x :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  set P := SkeinsOnBranes.Disc.planeEquiv with hP
  set b := index x with hb
  set c := index x₀ with hc
  set w := extChartAt (𝓡∂ 2) x x with hw
  have hev : ∀ᶠ u in 𝓝[range (𝓡∂ 2)] w, P u ∈ transDomain b c ∧
      (extChartAt (𝓡∂ 2) x₀ ∘ (extChartAt (𝓡∂ 2) x).symm) u =
        P.symm (transMap b c (P u)) := by
    have hmem : ((extChartAt (𝓡∂ 2) x).symm ⁻¹' (extChartAt (𝓡∂ 2) x₀).source) ∈
        𝓝[range (𝓡∂ 2)] w := by
      have hnh : (extChartAt (𝓡∂ 2) x₀).source ∈ 𝓝 x :=
        (isOpen_extChartAt_source x₀).mem_nhds (by rwa [extChartAt_source])
      have h := extChartAt_preimage_mem_nhdsWithin (I := 𝓡∂ 2) (s := univ) (x := x)
        (by rwa [nhdsWithin_univ])
      simpa [hw] using h
    have htgt : (extChartAt (𝓡∂ 2) x).target ∈ 𝓝[range (𝓡∂ 2)] w :=
      extChartAt_target_mem_nhdsWithin x
    filter_upwards [hmem, htgt, self_mem_nhdsWithin] with u hu hut hur
    rw [mem_preimage, extChartAt_source] at hu
    have hv : ((𝓡∂ 2).symm u) ∈ ((chart b).symm ≫ₕ chart c).source := by
      rw [extChartAt, OpenPartialHomeomorph.extend_target] at hut
      exact ⟨hut.1, hu⟩
    obtain ⟨h1, h2⟩ := trans_spec hv
    have hp : toComplex ((𝓡∂ 2).symm u) = P u := by
      have h := (𝓡∂ 2).right_inv hur
      simp only [modelWithCornersEuclideanHalfSpace_toFun] at h
      rw [hP, SkeinsOnBranes.Disc.planeEquiv_apply, planeCoord_apply, toComplex, h]
    rw [hp] at h1 h2
    refine ⟨h1, ?_⟩
    show (chart c ((chart b).symm ((𝓡∂ 2).symm u))).val = _
    refine P.injective ?_
    rw [ContinuousLinearEquiv.apply_symm_apply, ← h2, hP,
      SkeinsOnBranes.Disc.planeEquiv_apply, planeCoord_apply]
    rfl
  have hwr : w ∈ range (𝓡∂ 2) := extChartAt_target_subset_range x (mem_extChartAt_target x)
  obtain ⟨hwdom, hweq⟩ := hev.self_of_nhdsWithin hwr
  have hd : HasFDerivAt (transMap b c) (fderiv ℂ (transMap b c) (P w)) (P w) :=
    ((differentiableOn_transMap b c).differentiableAt
      ((isOpen_transDomain b c).mem_nhds hwdom)).hasFDerivAt
  set h := fderiv ℂ (transMap b c) (P w) with hh
  have hG : HasFDerivAt (fun u => P.symm (transMap b c (P u)))
      ((P.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        ((h.restrictScalars ℝ).comp (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) w :=
    P.symm.hasFDerivAt.comp w ((hd.restrictScalars ℝ).comp w P.hasFDerivAt)
  have hF := (hG.hasFDerivWithinAt (s := range (𝓡∂ 2))).congr_of_eventuallyEq
    (hev.mono fun u hu => hu.2) hweq
  rw [tangentCoordChange_def, hF.fderivWithin ((𝓡∂ 2).uniqueDiffOn w hwr)]
  have e : (((P.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      ((h.restrictScalars ℝ).comp (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (P.symm.toLinearEquiv : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
        ((h.restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
          (P.symm.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) :=
    LinearMap.ext fun _ => rfl
  rw [e, LinearMap.det_conj, SkeinsOnBranes.Disc.det_mul_complex]
  exact Complex.normSq_nonneg _

/-- The complex orientation of the sphere. -/
def orientation : Manifold.Orientation (𝓡∂ 2) (OnePoint ℂ) where
  toFun _ := SkeinsOnBranes.halfPlaneFrame.orientation
  locally_const x₀ := by
    filter_upwards [(chartAt (EuclideanHalfSpace 2) x₀).open_source.mem_nhds
      (_root_.mem_chart_source _ x₀)] with x hx
    have hx₀ : x ∈ (extChartAt (𝓡∂ 2) x₀).source := by rwa [extChartAt_source]
    have hxx : x ∈ (extChartAt (𝓡∂ 2) x).source := mem_extChartAt_source x
    let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { (tangentCoordChange (𝓡∂ 2) x x₀ x).toLinearMap with
        invFun := tangentCoordChange (𝓡∂ 2) x₀ x x
        left_inv := fun v => by
          show tangentCoordChange (𝓡∂ 2) x₀ x x (tangentCoordChange (𝓡∂ 2) x x₀ x v) = v
          rw [tangentCoordChange_comp ⟨⟨hxx, hx₀⟩, hxx⟩, tangentCoordChange_self hxx]
        right_inv := fun v => by
          show tangentCoordChange (𝓡∂ 2) x x₀ x (tangentCoordChange (𝓡∂ 2) x₀ x x v) = v
          rw [tangentCoordChange_comp ⟨⟨hx₀, hxx⟩, hx₀⟩, tangentCoordChange_self hx₀] }
    refine ⟨L, fun v => rfl, ?_⟩
    refine (Orientation.map_eq_iff_det_pos SkeinsOnBranes.halfPlaneFrame.orientation L
      (by simp)).2 ?_
    exact lt_of_le_of_ne (det_tangentCoordChange_nonneg hx) (LinearEquiv.isUnit_det' L).ne_zero.symm

end ContactCurves.SkeinScheme.SphereSurface
