/-
The Riemann sphere as a bordered surface without boundary.
-/
import Canon.Lemmas.SkeinCount.PlaneEquiv
import Canon.Models.RiemannSphereOnePoint

/-!
# The Riemann sphere as a bordered surface without boundary

The two affine charts of the sphere, moved up into the half-plane, make it a bordered Riemann
surface with empty boundary.

* `ContactCurves.SkeinScheme.SphereSurface.chart`: the charts.
* `ContactCurves.SkeinScheme.SphereSurface.surface`: the bordered Riemann surface.
* `ContactCurves.SkeinScheme.SphereSurface.boundary_eq_empty`
-/

noncomputable section

open Set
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
  continuousOn_toFun :=
    (continuous_ofComplex.comp (continuous_id.add continuous_const)).continuousOn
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

end ContactCurves.SkeinScheme.SphereSurface
