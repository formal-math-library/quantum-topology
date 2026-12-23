/-
The integral of the propagator over the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.Straighten
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.BoundaryPoisson
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The integral of the propagator over the boundary

A form on pairs of points that vanishes when its first point stands at the boundary point `y` is
integrated over the second point on the boundary, while the first one stands at the height `t` above
`y`.  As `t` tends to zero, the integral tends to the integral of the limit of the densities over
all relative positions.

## Main results

* `BVBFV.tendsto_integral_sliceForm`: **the limit of the integrals**.
-/

open Filter MeasureTheory Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {η : P.PairForm n} {y : P.N}

/-- Scaling by a positive number does not change the sign of a frame. -/
theorem frameSign_smul_of_pos {V κ : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [Fintype κ] [DecidableEq κ] (o : _root_.Orientation ℝ V κ) (b : Basis κ ℝ V) {t : ℝ}
    (ht : 0 < t) {T : V →ₗ[ℝ] V} (hT : LinearMap.det T ≠ 0) :
    Manifold.frameSign o (fun i => t • T (b i)) = Manifold.frameSign o fun i => T (b i) := by
  have hd : LinearMap.det (t • T) = t ^ finrank ℝ V * LinearMap.det T := LinearMap.det_smul _ _
  have h1 := Manifold.frameSign_comp_basis o b (t • T)
    (by rw [hd]; exact mul_ne_zero (pow_pos ht _).ne' hT)
  rw [hd, sign_mul, sign_pos (pow_pos ht _), one_mul] at h1
  exact h1.trans (Manifold.frameSign_comp_basis o b T hT).symm

variable (n) in
/-- The standard basis, numbered by the rank. -/
def rankBasis : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)

/-- The vectors of the standard basis. -/
theorem rankBasis_apply (a : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    rankBasis n a = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 := by
  simp [rankBasis]

/-- The orientation sign of the chart at `y` at a boundary point. -/
def chartSignAt (P : PolarisedManifold n) (y z : P.N) : ℝ :=
  Manifold.frameSign (P.boundaryOrientation.toFun z) fun i =>
    tangentCoordChange (𝓡 n) y z z (rankBasis n i)

/-- The sign is `1` or `-1`. -/
theorem abs_chartSignAt (y z : P.N) : |chartSignAt P y z| = 1 :=
  abs_frameSign _ _

/-- At the point itself it is the sign of the relative positions. -/
theorem chartSignAt_self (y : P.N) :
    chartSignAt P y y = relativeSign P.boundaryOrientation y 1 := by
  rw [relativeSign, pow_one]
  refine congrArg (Manifold.frameSign (P.boundaryOrientation.toFun y)) (funext fun i => ?_)
  rw [rankBasis_apply]
  exact tangentCoordChange_self (mem_extChartAt_source _)

/-- The point at positive height tends to the boundary point. -/
theorem tendsto_pointAbove (P : PolarisedManifold n) (y : P.N) :
    Tendsto (pointAbove P y) (𝓝[>] 0) (𝓝 (P.incl y)) := by
  have h := (continuousAt_extChartAt_symm (I := 𝓡∂ (n + 1)) (P.incl y)).tendsto
  rw [extChartAt_to_inv] at h
  refine h.comp (Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ ?_) nhdsWithin_le_nhds)
  rw [zero_smul, add_zero]

/-- At small positive heights the point is an interior point. -/
theorem eventually_isInteriorPoint_pointAbove (P : PolarisedManifold n) (y : P.N) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (𝓡∂ (n + 1)).IsInteriorPoint (pointAbove P y t) := by
  have h1 : Tendsto (fun t : ℝ => extChartAt (𝓡∂ (n + 1)) (P.incl y) (P.incl y) +
      t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))) (𝓝[>] 0)
      (𝓝[range (𝓡∂ (n + 1))] extChartAt (𝓡∂ (n + 1)) (P.incl y) (P.incl y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ ?_)
      nhdsWithin_le_nhds, ?_⟩
    · rw [zero_smul, add_zero]
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [mem_range_halfSpace, PiLp.add_apply, extChartAt_incl_self_apply_zero]
      simpa using ht.le
  filter_upwards [h1.eventually (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) (P.incl y)),
    self_mem_nhdsWithin] with t ht (h0 : 0 < t)
  refine ((𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
  rw [Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (x := P.incl y)
    (by rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact (extChartAt _ _).map_target ht),
    pointAbove, (extChartAt _ _).right_inv ht, PiLp.add_apply,
    extChartAt_incl_self_apply_zero] at hb
  exact h0.ne' (by simpa using hb)

/-- With an interior first point the form on the boundary is smooth. -/
theorem isSmoothForm_sliceForm (hη : IsSmoothOnTwoPoints P η) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) : Manifold.IsSmoothForm (𝓡 n) (sliceForm η x) :=
  Manifold.isSmoothForm_of_forall_contDiffWithinAt fun z =>
    Manifold.contDiffWithinAt_formInChart_pullback
      (Eventually.of_forall fun z' => (contMDiff_const.prodMk P.smooth_incl) z')
      (hη.contDiffWithinAt (x, P.incl z) fun h => by
        have h1 := isBoundaryPoint_incl P z
        rw [← show x = P.incl z from h] at h1
        exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx h1)

/-- Scaling into a ball. -/
theorem mapsTo_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {s : Set E}
    {t r : ℝ} (ht : 0 < t) (hr : Metric.ball x r ⊆ s) :
    MapsTo (fun b => x + t • b) (Metric.ball 0 (r / t)) s := fun b hb => hr (by
  rw [mem_ball_zero_iff, lt_div_iff₀ ht] at hb
  rwa [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    mul_comm])

section Chart

variable {t r : ℝ} (ht : 0 < t)
  (hr : Metric.ball (extChartAt (𝓡 n) y y) r ⊆ (extChartAt (𝓡 n) y).target)

include ht hr

/-- The boundary point depends continuously on the relative position. -/
theorem continuousOn_collapseBase :
    ContinuousOn (fun b : EuclideanSpace ℝ (Fin n) => collapseBase y (t • b))
      (Metric.ball 0 (r / t)) :=
  (continuousOn_extChartAt_symm y).comp (by fun_prop) (mapsTo_add_smul ht hr)

/-- The boundary points stand in the chart. -/
theorem mapsTo_collapseBase :
    MapsTo (fun b : EuclideanSpace ℝ (Fin n) => collapseBase y (t • b)) (Metric.ball 0 (r / t))
      (extChartAt (𝓡 n) y).source :=
  fun _ hb => (extChartAt (𝓡 n) y).map_target (mapsTo_add_smul ht hr hb)

/-- The differential of the boundary point in the relative position. -/
theorem mfderiv_collapseBase {b : EuclideanSpace ℝ (Fin n)} (hb : b ∈ Metric.ball 0 (r / t)) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
        (fun b : EuclideanSpace ℝ (Fin n) => collapseBase y (t • b)) b ∧
      ∀ v : EuclideanSpace ℝ (Fin n), (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
        (fun b : EuclideanSpace ℝ (Fin n) => collapseBase y (t • b)) b v :
          EuclideanSpace ℝ (Fin n)) =
        t • tangentCoordChange (𝓡 n) y (collapseBase y (t • b)) (collapseBase y (t • b)) v := by
  have hg : HasFDerivAt (fun b : EuclideanSpace ℝ (Fin n) => extChartAt (𝓡 n) y y + t • b)
      (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) b :=
    ((hasFDerivAt_id b).const_smul t).const_add _
  obtain ⟨h1, h2⟩ := mfderiv_eq_of_eventuallyEq (I := 𝓡 n)
    (f := fun b : EuclideanSpace ℝ (Fin n) => collapseBase y (t • b)) (x₀ := y) hg.differentiableAt
    (eventually_of_mem (Metric.isOpen_ball.mem_nhds hb) (mapsTo_add_smul ht hr)) .rfl
  refine ⟨h1, fun v => ?_⟩
  have h3 := DFunLike.congr_fun h2 v
  rw [hg.fderiv] at h3
  exact h3.trans (map_smul (tangentCoordChange (𝓡 n) y (collapseBase y (t • b))
    (collapseBase y (t • b))) t v)

/-- The density is a value of the form on the boundary. -/
theorem sliceDensity_eq_sliceForm {b : EuclideanSpace ℝ (Fin n)}
    (hb : b ∈ Metric.ball 0 (r / t)) : sliceDensity η y t b =
      sliceForm η (pointAbove P y t) (collapseBase y (t • b)) fun i =>
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
          (fun b : EuclideanSpace ℝ (Fin n) => collapseBase y (t • b)) b
            (EuclideanSpace.single i 1) := by
  have hd := mfderiv_comp b (g := fun z => (pointAbove P y t, P.incl z))
    (f := fun b : EuclideanSpace ℝ (Fin n) => collapseBase y (t • b))
    (I' := 𝓡 n) (I'' := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (mdifferentiableAt_const.prodMk (P.smooth_incl.mdifferentiableAt (by simp)))
    (mfderiv_collapseBase ht hr hb).1
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      η (boundaryPair P y t b) fun i => L (EuclideanSpace.single i 1)) hd

/-- The density is continuous in the relative position. -/
theorem continuousOn_sliceDensity (hη : IsSmoothOnTwoPoints P η)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint (pointAbove P y t)) :
    ContinuousOn (sliceDensity η y t) (Metric.ball 0 (r / t)) := by
  have h := ((isSmoothForm_sliceForm hη hx) y).continuousOn.comp
    (f := fun b => extChartAt (𝓡 n) y y + t • b) (by fun_prop) (mapsTo_add_smul ht hr)
  refine ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ fun i =>
    t • EuclideanSpace.single i 1).continuous.comp_continuousOn h).congr fun b hb => ?_
  rw [sliceDensity_eq_sliceForm ht hr hb]
  refine congrArg (sliceForm η (pointAbove P y t) (collapseBase y (t • b))) (funext fun i => ?_)
  refine ((mfderiv_collapseBase ht hr hb).2 _).trans ?_
  exact (map_smul (tangentCoordChange (𝓡 n) y (collapseBase y (t • b))
    (collapseBase y (t • b))) t _).symm

/-- Near the boundary point the integral is one over the relative positions. -/
theorem integral_sliceForm_near {ρ : P.N → ℝ}
    (hρ : ∀ z, ρ z ≠ 0 → z ∈ (extChartAt (𝓡 n) y).source ∧
      extChartAt (𝓡 n) y z ∈ Metric.ball (extChartAt (𝓡 n) y y) r)
    (hc : Manifold.ContinuousInCharts (𝓡 n) fun z =>
      ρ z • sliceForm η (pointAbove P y t) z) :
    Manifold.integral (𝓡 n) P.boundaryOrientation
        (fun z => ρ z • sliceForm η (pointAbove P y t) z) =
      ∫ b in Metric.ball 0 (r / t), chartSignAt P y (collapseBase y (t • b)) *
        (ρ (collapseBase y (t • b)) * sliceDensity η y t b) := by
  set e := extChartAt (𝓡 n) y
  have hinj : InjOn (fun b : EuclideanSpace ℝ (Fin n) => collapseBase y (t • b))
      (Metric.ball 0 (r / t)) := fun b hb b' hb' h => by
    have h1 := e.symm.injOn (mapsTo_add_smul ht hr hb) (mapsTo_add_smul ht hr hb') h
    exact smul_right_injective _ ht.ne' (add_left_cancel h1)
  rw [Manifold.integral_eq_setIntegral_of_null (𝓡 n) P.boundaryOrientation hc
    finrank_euclideanSpace_fin.symm (rankBasis n) measurableSet_ball
    (fun b hb => (mfderiv_collapseBase ht hr hb).1) hinj fun x => ?_]
  · rw [show (rankBasis n).addHaar = volume from (Basis.addHaar_reindex _ _).trans
      (EuclideanSpace.basisFun (Fin n) ℝ).addHaar_eq_volume]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun b hb => ?_
    refine congrArg₂ (· * ·) ?_ (congrArg (ρ (collapseBase y (t • b)) * ·) ?_)
    · refine (congrArg (Manifold.frameSign (P.boundaryOrientation.toFun (collapseBase y (t • b))))
        (funext fun i => (mfderiv_collapseBase ht hr hb).2 (rankBasis n i))).trans ?_
      let o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n)) _ :=
        P.boundaryOrientation.toFun (collapseBase y (t • b))
      exact frameSign_smul_of_pos o (rankBasis n) ht
        (T := (tangentCoordChange (𝓡 n) y (collapseBase y (t • b))
          (collapseBase y (t • b))).toLinearMap)
        (Manifold.det_tangentCoordChange_ne_zero (𝓡 n) (mapsTo_collapseBase ht hr hb))
    · rw [sliceDensity_eq_sliceForm ht hr hb]
      refine congrArg (sliceForm η (pointAbove P y t) (collapseBase y (t • b)))
        (funext fun i => ?_)
      rw [rankBasis_apply]
      rfl
  · refine measure_mono_null (fun z hz => ?_) measure_empty
    obtain ⟨h1, h2⟩ := hρ _ (left_ne_zero_of_smul hz.2.1)
    refine hz.2.2 ⟨t⁻¹ • (e ((extChartAt (𝓡 n) x).symm z) - e y), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht,
        inv_mul_lt_iff₀ ht, mul_div_cancel₀ _ ht.ne']
      exact mem_ball_iff_norm.1 h2
    · show e.symm (e y + t • _) = _
      rw [smul_inv_smul₀ ht.ne', add_sub_cancel, e.left_inv h1]

end Chart

/-- **The integral over the boundary tends to the integral of the limits of the densities**, as the
first point tends to the boundary. -/
theorem tendsto_integral_sliceForm (hη : IsSmoothOnTwoPoints P η) (h0 : VanishesAt η y)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ b, Tendsto (fun t => sliceDensity η y t b) (𝓝[>] 0) (𝓝 (g b))) :
    Tendsto (fun t => Manifold.integral (𝓡 n) P.boundaryOrientation
      (sliceForm η (pointAbove P y t))) (𝓝[>] 0) (𝓝 (chartSignAt P y y * ∫ b, g b)) := by
  obtain ⟨R, hR, K, hK, hb⟩ := exists_sliceDensity_bound hη h0
  set e := extChartAt (𝓡 n) y
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓡 n) y) (e y)
    (mem_extChartAt_target y)
  set r := min r₀ (R / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hR)
  have hrt : Metric.ball (e y) r ⊆ e.target :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  have hs : e.source ∩ e ⁻¹' Metric.ball (e y) r ∈ 𝓝 y :=
    inter_mem (extChartAt_source_mem_nhds y)
      ((continuousAt_extChartAt y).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  obtain ⟨f, hf, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓡 n) hs).mem_iff.1 hs
  have hfs : ∀ z, f z ≠ 0 → z ∈ e.source ∧ e z ∈ Metric.ball (e y) r := fun z hz =>
    hf (subset_tsupport _ hz)
  have hint := eventually_isInteriorPoint_pointAbove P y
  -- away from the point
  have hfar : Tendsto (fun t => Manifold.integral (𝓡 n) P.boundaryOrientation fun z =>
      (1 - f z) • sliceForm η (pointAbove P y t) z) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_integral_sliceForm_far hη h0 (contMDiff_const.sub f.contMDiff)
      (f.eventuallyEq_one.mono fun z hz => by simp [hz])).comp (tendsto_pointAbove P y)
  -- near the point
  have hnear : Tendsto (fun t => Manifold.integral (𝓡 n) P.boundaryOrientation fun z =>
      f z • sliceForm η (pointAbove P y t) z) (𝓝[>] 0)
      (𝓝 (chartSignAt P y y * ∫ b, g b)) := by
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < R / 2 ∧
        (𝓡∂ (n + 1)).IsInteriorPoint (pointAbove P y t) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hR), hint] with t ht ht' using ⟨ht.1, ht.2, ht'⟩
    have hlim : Tendsto (fun t => ∫ b, (Metric.ball (0 : EuclideanSpace ℝ (Fin n))
        (r / t)).indicator (fun b => chartSignAt P y (collapseBase y (t • b)) *
          (f (collapseBase y (t • b)) * sliceDensity η y t b)) b) (𝓝[>] 0)
        (𝓝 (∫ b, chartSignAt P y y * g b)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun b => K * (√(1 + ‖b‖ ^ 2))⁻¹ ^ (n + 1)) (hev.mono fun t ht => ?_)
        (hev.mono fun t ht => .of_forall fun b => ?_) ?_ (.of_forall fun b => ?_)
      · have hc := continuousOn_collapseBase ht.1 hrt
        refine (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).2
          (ContinuousOn.aestronglyMeasurable ?_ Metric.isOpen_ball.measurableSet)
        exact ((continuousOn_frameSign_tangentCoordChange (𝓡 n) P.boundaryOrientation y
          (rankBasis n)).comp hc (mapsTo_collapseBase ht.1 hrt)).mul
            ((f.contMDiff.continuous.comp_continuousOn hc).mul
            (continuousOn_sliceDensity ht.1 hrt hη ht.2.2))
      · by_cases hbt : b ∈ Metric.ball 0 (r / t)
        · rw [indicator_of_mem hbt, norm_mul, norm_mul, Real.norm_eq_abs, abs_chartSignAt, one_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hb t b ht.1 ?_)
          · rw [Real.norm_eq_abs, abs_of_nonneg f.nonneg]
            exact f.le_one
          · have h1 : √(1 + ‖b‖ ^ 2) ≤ 1 + ‖b‖ :=
              Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg b]⟩
            rw [mem_ball_zero_iff, lt_div_iff₀ ht.1] at hbt
            have h2 : r ≤ R / 2 := min_le_right _ _
            nlinarith [mul_le_mul_of_nonneg_left h1 ht.1.le, ht.2.1]
        · rw [indicator_of_notMem hbt, norm_zero]
          positivity
      · have h1 := (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin n))
          (μ := volume) (r := n + 1) (by simp)).const_mul K
        refine h1.congr (.of_forall fun b => congrArg (K * ·) ?_)
        have h2 : (0 : ℝ) ≤ 1 + ‖b‖ ^ 2 := by positivity
        generalize (1 + ‖b‖ ^ 2 : ℝ) = x at h2 ⊢
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2, ← Real.rpow_natCast, ← Real.rpow_mul h2]
        congr 1
        push_cast
        ring
      · have hc : Tendsto (fun t : ℝ => collapseBase y (t • b)) (𝓝[>] 0) (𝓝 y) := by
          have h1 := continuousAt_collapseBase (P := P) (y := y)
          rw [ContinuousAt, collapseBase_zero] at h1
          exact h1.comp (Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℝ b))
            nhdsWithin_le_nhds)
        have h2 := ((continuousOn_frameSign_tangentCoordChange (𝓡 n) P.boundaryOrientation y
          (rankBasis n)).continuousAt (extChartAt_source_mem_nhds y)).tendsto.comp hc
        have h3 := (f.contMDiff.continuous.tendsto y).comp hc
        rw [f.eventuallyEq_one.self_of_nhds] at h3
        have h4 := h2.mul (h3.mul (hg b))
        rw [Pi.one_apply, one_mul] at h4
        have h5 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * ‖b‖ < r :=
          (Tendsto.mono_left (Continuous.tendsto' (f := fun t : ℝ => t * ‖b‖) (by fun_prop) _ _
            (zero_mul ‖b‖)) nhdsWithin_le_nhds).eventually (eventually_lt_nhds hr)
        refine h4.congr' ?_
        filter_upwards [h5, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
        rw [indicator_of_mem (by rwa [mem_ball_zero_iff, lt_div_iff₀ ht0, mul_comm])]
        rfl
    rw [integral_const_mul] at hlim
    refine hlim.congr' (hev.mono fun t ht => ?_)
    rw [integral_indicator Metric.isOpen_ball.measurableSet]
    exact (integral_sliceForm_near ht.1 hrt hfs
      (((isSmoothForm_sliceForm hη ht.2.2).fun_smul f.contMDiff).continuousInCharts _)).symm
  have h := hnear.add hfar
  rw [add_zero] at h
  refine h.congr' (hint.mono fun t ht => ?_)
  have hs := isSmoothForm_sliceForm hη ht
  rw [← Manifold.integral_add_of_continuousInCharts (𝓡 n) _
    ((hs.fun_smul f.contMDiff).continuousInCharts _)
    ((hs.fun_smul (contMDiff_const.sub f.contMDiff)).continuousInCharts _)
    finrank_euclideanSpace_fin.symm]
  exact congrArg _ (funext fun z => by rw [← add_smul, add_sub_cancel, one_smul])

end BVBFV
