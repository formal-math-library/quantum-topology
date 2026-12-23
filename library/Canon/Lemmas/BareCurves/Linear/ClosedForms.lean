/-
The antilinear forms on a closed surface.
-/
import Canon.Lemmas.BareCurves.Linear.ChartForms
import Canon.Lemmas.BareCurves.Linear.BundleFunctions
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Periods
import Canon.Lemmas.StableMappingClass.HomSpaces.SurfaceEuler
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension

/-!
# The antilinear forms on a closed surface

A Riemann surface with boundary whose boundary is empty has charts in the complex plane, and its
antilinear forms are the forms of type `(0, 1)` in these charts.

## Main results

* `BareCurves.eq_of_dbar_eq_zero`: holomorphic functions are constant.
* `BareCurves.exists_antilinearForms_eq`: the dimension of the forms modulo the images of the
  functions.
-/

open Complex Module RiemannSurface Set SkeinCount StableMappingClass
open BorderedRiemannSurface (insideTarget isOpen_insideTarget)
open EuclideanHalfSpace (ofComplex)
open StableMappingClass.Moduli (IsSmoothFunction zeroOneForms)
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

theorem chartPoint_eq (q : S) (z : ℂ) :
    chartPoint q z = (chartAt (EuclideanHalfSpace 2) q).symm (ofComplex z) := by
  rw [chartPoint, ← planeEquiv.apply_symm_apply z, ofComplex_planeEquiv,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem chartPoint_mem_source {q : S} {z : ℂ}
    (hz : z ∈ insideTarget (chartAt (EuclideanHalfSpace 2) q)) :
    chartPoint q z ∈ (extChartAt (𝓡∂ 2) q).source :=
  (extChartAt (𝓡∂ 2) q).map_target (interior_subset (chartPoint_mem hz))

variable [BorderedRiemannSurface S] [BoundarylessManifold (𝓡∂ 2) S]

theorem chartCoord_mem_insideTarget {q p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source) :
    chartCoord q p ∈ insideTarget (chartAt (EuclideanHalfSpace 2) q) := by
  rw [extChartAt_source] at hp
  exact BorderedRiemannSurface.toComplex_mem_insideTarget (chart_mem_atlas _ q) hp
    (BoundarylessManifold.isInteriorPoint)

/-- The chart at `q` of a surface without boundary, in the complex plane. -/
def complexChart (q : S) : OpenPartialHomeomorph S ℂ where
  toFun := chartCoord q
  invFun := chartPoint q
  source := (extChartAt (𝓡∂ 2) q).source
  target := insideTarget (chartAt (EuclideanHalfSpace 2) q)
  map_source' _ hp := chartCoord_mem_insideTarget hp
  map_target' _ hz := chartPoint_mem_source hz
  left_inv' _ hp := chartPoint_chartCoord hp
  right_inv' _ hz := chartCoord_chartPoint hz
  open_source := isOpen_extChartAt_source q
  open_target := isOpen_insideTarget _
  continuousOn_toFun _ hp := (contMDiffAt_chartCoord hp).continuousAt.continuousWithinAt
  continuousOn_invFun _ hz := (contMDiffAt_chartPoint hz).continuousAt.continuousWithinAt

/-- The charts in the complex plane. -/
local instance complexCharts : ChartedSpace ℂ S where
  atlas := range complexChart
  chartAt := complexChart
  mem_chart_source p := mem_extChartAt_source p
  chart_mem_atlas := mem_range_self

local instance riemannSurface : RiemannSurface S where
  toIsManifold := by
    refine isManifold_of_contDiffOn 𝓘(ℂ) ω _ ?_
    rintro _ _ ⟨q, rfl⟩ ⟨r, rfl⟩
    have h := BorderedRiemannSurface.isHolomorphicInside _
      (chart_mem_atlas (EuclideanHalfSpace 2) q) _ (chart_mem_atlas (EuclideanHalfSpace 2) r)
    have h' : DifferentiableOn ℂ (complexChart r ∘ (complexChart q).symm)
        ((complexChart q).symm ≫ₕ complexChart r).source := by
      refine (h.mono fun z hz => ⟨hz.1.1, hz.1.2, ?_⟩).congr fun z hz => ?_
      · have h2 : chartPoint q z ∈ (extChartAt (𝓡∂ 2) r).source := hz.2
        rwa [extChartAt_source, chartPoint_eq] at h2
      · exact congrArg (chartCoord r) (chartPoint_eq q z)
    have h'' := h'.contDiffOn (n := ω) (OpenPartialHomeomorph.open_source _)
    simpa using h''
  toT2Space := inferInstance

/-- The chart at `q` as a member of the atlas. -/
def complexMem (q : S) : atlas ℂ S := ⟨complexChart q, mem_range_self q⟩

theorem chartCoord_mem_transition {q r p : S} (hq : p ∈ (extChartAt (𝓡∂ 2) q).source)
    (hr : p ∈ (extChartAt (𝓡∂ 2) r).source) :
    chartCoord q p ∈ ((complexChart q).symm.trans (complexChart r)).source :=
  have h : chartPoint q (chartCoord q p) ∈ (extChartAt (𝓡∂ 2) r).source := by
    rwa [chartPoint_chartCoord hq]
  ⟨chartCoord_mem_insideTarget hq, h⟩

/-- The differentials of two coordinates. -/
theorem chartDeriv_eq_deriv_mul {q r p : S} (hq : p ∈ (extChartAt (𝓡∂ 2) q).source)
    (hr : p ∈ (extChartAt (𝓡∂ 2) r).source) (v : EuclideanSpace ℝ (Fin 2)) :
    chartDeriv r p v =
      deriv ((complexChart q).symm.trans (complexChart r)) (chartCoord q p) * chartDeriv q p v := by
  set T := (complexChart q).symm.trans (complexChart r)
  have hT : DifferentiableAt ℂ T (chartCoord q p) :=
    Moduli.differentiableAt_transition (complexMem r) (complexMem q)
      (chartCoord_mem_transition hq hr)
  have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (chartCoord r) p
      ((fderiv ℝ T (chartCoord q p)).comp (chartDeriv q p)) := by
    refine ((hT.restrictScalars ℝ).hasFDerivAt.hasMFDerivAt.comp p
      (hasMFDerivAt_chartCoord hq)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source q).mem_nhds hq] with x hx
    exact congrArg (chartCoord r) (chartPoint_chartCoord hx).symm
  have h2 : chartDeriv r p = (fderiv ℝ T (chartCoord q p)).comp (chartDeriv q p) :=
    (hasMFDerivAt_chartCoord hr).mfderiv.symm.trans h1.mfderiv
  rw [h2]
  have h3 := (hT.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  show fderiv ℝ T (chartCoord q p) (chartDeriv q p v) = _
  rw [h3]
  exact mul_comm _ _

theorem chartDeriv_congr {q r p : S} (h : complexChart q = complexChart r)
    (hp : p ∈ (extChartAt (𝓡∂ 2) q).source) : chartDeriv q p = chartDeriv r p := by
  have hr : p ∈ (complexChart r).source := h ▸ hp
  have h1 : chartCoord q = chartCoord r :=
    congrArg (fun e : OpenPartialHomeomorph S ℂ => (e : S → ℂ)) h
  have h2 := hasMFDerivAt_chartCoord hp
  rw [h1] at h2
  exact h2.mfderiv.symm.trans (hasMFDerivAt_chartCoord hr).mfderiv

/-- The antilinear form with given coefficients. -/
def formOf : (atlas ℂ S → ℂ → ℂ) →ₗ[ℝ] S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 1 → ℂ) where
  toFun σ p := (conjCLE.toContinuousLinearMap.comp (chartDeriv p p)).smulRight
    fun _ => σ (complexMem p) (chartCoord p p)
  map_add' _ _ := funext fun p => ContinuousLinearMap.ext fun v => funext fun _ =>
    mul_add (conj (chartDeriv p p v)) _ _
  map_smul' c _ := funext fun p => ContinuousLinearMap.ext fun v => funext fun _ =>
    mul_smul_comm c (conj (chartDeriv p p v)) _

/-- The form in the chart at a point near by. -/
theorem formOf_apply {σ : atlas ℂ S → ℂ → ℂ} (hσ : σ ∈ zeroOneForms S) {q p : S}
    (hp : p ∈ (extChartAt (𝓡∂ 2) q).source) (v : EuclideanSpace ℝ (Fin 2)) :
    formOf σ p v = conj (chartDeriv q p v) • fun _ => σ (complexMem q) (chartCoord q p) := by
  have hpp := mem_extChartAt_source (I := 𝓡∂ 2) p
  have h1 : chartPoint p (chartCoord p p) = p := chartPoint_chartCoord hpp
  have h := (hσ (complexMem q) (complexMem p)).2.2 _ (chartCoord_mem_transition hpp hp)
  have h2 : ((complexMem p).1.symm.trans (complexMem q).1) (chartCoord p p) = chartCoord q p :=
    congrArg (chartCoord q) h1
  rw [h2] at h
  funext k
  show conj (chartDeriv p p v) * σ (complexMem p) (chartCoord p p) =
    conj (chartDeriv q p v) * σ (complexMem q) (chartCoord q p)
  rw [h, chartDeriv_eq_deriv_mul hpp hp, map_mul]
  show _ = conj (deriv ((complexMem p).1.symm.trans (complexMem q).1) (chartCoord p p)) * _ * _
  ring

theorem formOf_mem {σ : atlas ℂ S → ℂ → ℂ} (hσ : σ ∈ zeroOneForms S) :
    formOf σ ∈ antilinearForms S 1 := by
  refine ⟨fun v => ?_, fun p v => ?_⟩
  · set q := v.1
    have hq := mem_extChartAt_source (I := 𝓡∂ 2) q
    have h1 := conjCLE.contDiff.contMDiff.contMDiffAt.comp v (contMDiffAt_chartDeriv hq)
    have h2 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (σ (complexMem q) ∘ chartCoord q) q :=
      ((hσ (complexMem q) (complexMem q)).1.contDiffAt ((complexMem q).1.open_target.mem_nhds
        (chartCoord_mem_insideTarget hq))).contMDiffAt.comp q (contMDiffAt_chartCoord hq)
    have h3 : ContDiff ℝ ∞ fun x : ℂ × ℂ => (fun _ => x.1 * x.2 : Fin 1 → ℂ) :=
      contDiff_pi.2 fun _ => contDiff_fst.mul contDiff_snd
    refine (h3.contMDiff.contMDiffAt.comp v (h1.prodMk_space
      (h2.comp v (contMDiff_tangentProj v)))).congr_of_eventuallyEq ?_
    filter_upwards [(contMDiff_tangentProj v).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source q).mem_nhds hq)] with w hw
    exact formOf_apply hσ hw w.2
  · have hp := mem_extChartAt_source (I := 𝓡∂ 2) p
    rw [formOf_apply hσ hp, formOf_apply hσ hp, chartDeriv_turn hp, map_mul, conj_I, neg_smul,
      neg_mul, neg_smul, mul_smul]

/-- The coefficients of a form in two charts. -/
theorem coefficient_transition {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 1 → ℂ)}
    (hf : f ∈ antilinearForms S 1) {q r p : S} (hq : p ∈ (extChartAt (𝓡∂ 2) q).source)
    (hr : p ∈ (extChartAt (𝓡∂ 2) r).source) :
    f p (unitVector q p) 0 = f p (unitVector r p) 0 *
      conj (deriv ((complexChart q).symm.trans (complexChart r)) (chartCoord q p)) := by
  rw [apply_eq_smul hr hf, chartDeriv_eq_deriv_mul hq hr, chartDeriv_unitVector hq, mul_one]
  exact mul_comm _ _

/-- Every antilinear form has coefficients. -/
theorem exists_formOf_eq {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 1 → ℂ)}
    (hf : f ∈ antilinearForms S 1) : ∃ σ ∈ zeroOneForms S, formOf σ = f := by
  choose q hq using fun e : atlas ℂ S => e.2
  set c : S → ℂ → ℂ := fun q z => f (chartPoint q z) (unitVector q (chartPoint q z)) 0
  have hc : ∀ q r z, z ∈ ((complexChart q).symm.trans (complexChart r)).source → c q z =
      c r ((complexChart q).symm.trans (complexChart r) z) *
        conj (deriv ((complexChart q).symm.trans (complexChart r)) z) := fun q r z hz => by
    have h1 : chartPoint r (chartCoord r (chartPoint q z)) = chartPoint q z :=
      chartPoint_chartCoord hz.2
    have h2 := coefficient_transition hf (chartPoint_mem_source hz.1) hz.2
    rw [chartCoord_chartPoint hz.1] at h2
    refine h2.trans (congrArg (· * _) ?_)
    show _ = f (chartPoint r (chartCoord r (chartPoint q z)))
      (unitVector r (chartPoint r (chartCoord r (chartPoint q z)))) 0
    rw [h1]
  have hσ : (fun e : atlas ℂ S => e.1.target.indicator (c (q e))) ∈ zeroOneForms S := by
    refine fun e e' => ⟨?_, fun z hz => indicator_of_notMem hz _, fun z hz => ?_⟩
    · have h : ContDiffOn ℝ ∞ (c (q e)) (complexChart (q e)).target :=
        (contDiff_apply ℝ ℂ (0 : Fin 1)).comp_contDiffOn (contDiffOn_coefficient (q e) hf)
      rw [hq] at h
      exact h.congr fun z hz => indicator_of_mem hz _
    · have h := hc (q e') (q e) z
      rw [hq, hq] at h
      exact (indicator_of_mem (s := e'.1.target) hz.1 _).trans ((h hz).trans (congrArg (· * _)
        (indicator_of_mem (s := e.1.target) (e.1.map_source hz.2) _).symm))
  refine ⟨_, hσ, funext fun p => ContinuousLinearMap.ext fun v => ?_⟩
  have hp := mem_extChartAt_source (I := 𝓡∂ 2) p
  have h := hq (complexMem p)
  have hp' : p ∈ (complexChart (q (complexMem p))).source := h ▸ hp
  have h1 : chartPoint (q (complexMem p)) = chartPoint p :=
    congrArg (fun e : OpenPartialHomeomorph S ℂ => (e.symm : ℂ → S)) h
  rw [formOf_apply hσ hp, apply_eq_smul hp' hf, chartDeriv_congr h hp']
  refine congrArg (conj (chartDeriv p p v) • ·) (funext fun k => ?_)
  refine (indicator_of_mem (s := (complexMem p).1.target) (chartCoord_mem_insideTarget hp) _).trans
    ?_
  show f (chartPoint (q (complexMem p)) (chartCoord p p)) (unitVector (q (complexMem p))
    (chartPoint (q (complexMem p)) (chartCoord p p))) 0 = _
  rw [h1, chartPoint_chartCoord hp, Subsingleton.elim k 0]

theorem contMDiff_of_isSmoothFunction {u : S → ℂ} (hu : IsSmoothFunction u) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) ∞ fun p (_ : Fin 1) => u p := fun p => by
  have hp := mem_extChartAt_source (I := 𝓡∂ 2) p
  have h : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u p := by
    refine (((hu (complexMem p)).contDiffAt ((complexMem p).1.open_target.mem_nhds
      (chartCoord_mem_insideTarget hp))).contMDiffAt.comp p
        (contMDiffAt_chartCoord hp)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds hp] with x hx
    exact congrArg u (chartPoint_chartCoord hx).symm
  exact (contDiff_pi.2 fun _ => contDiff_id : ContDiff ℝ ∞ fun (x : ℂ) (_ : Fin 1) => x)
    |>.contMDiff.contMDiffAt.comp p h

theorem isSmoothFunction_of_contMDiff {w : S → Fin 1 → ℂ}
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) ∞ w) : IsSmoothFunction fun p => w p 0 := by
  rintro ⟨_, q, rfl⟩ z hz
  exact ((contDiff_apply ℝ ℂ (0 : Fin 1)).contDiffAt.comp z ((hw _).comp z
    (contMDiffAt_chartPoint hz)).contDiffAt).contDiffWithinAt

/-- The operator on functions in terms of the coefficients. -/
theorem dbar_eq_formOf {u : S → ℂ} (hu : IsSmoothFunction u) :
    dbar (fun p (_ : Fin 1) => u p) = formOf (Moduli.dbar fun p => 2 * u p) := by
  rw [(Moduli.dbar_const_mul 2 hu).1]
  funext p
  have hp := mem_extChartAt_source (I := 𝓡∂ 2) p
  set z := chartCoord p p with hz
  have hzt := chartCoord_mem_insideTarget hp
  set w : S → Fin 1 → ℂ := fun p _ => u p with hw
  set L := fderiv ℝ (u ∘ chartPoint p) z
  have h1 : HasFDerivAt (fun z (_ : Fin 1) => u (chartPoint p z))
      (ContinuousLinearMap.pi fun _ => L) z :=
    hasFDerivAt_pi.2 fun _ => (hu.differentiableAt (complexMem p) hzt).hasFDerivAt
  have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) w p
      ((ContinuousLinearMap.pi fun _ => L).comp (chartDeriv p p)) := by
    refine (h1.hasMFDerivAt.comp p (hasMFDerivAt_chartCoord hp)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds hp] with x hx
    exact funext fun _ => congrArg u (chartPoint_chartCoord hx).symm
  have h3 : dbar w ∈ antilinearForms S 1 :=
    dbar_mem_antilinearForms (contMDiff_of_isSmoothFunction hu)
  refine ContinuousLinearMap.ext fun v => ?_
  rw [apply_eq_smul hp h3]
  refine congrArg (conj (chartDeriv p p v) • ·) (funext fun k => ?_)
  have h4 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) w p :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 1 → ℂ)) =
        (ContinuousLinearMap.pi fun _ => L).comp (chartDeriv p p) := h2.mfderiv
  simp only [dbar, h4]
  show L (chartDeriv p p (unitVector p p)) + I * L (chartDeriv p p (turn (unitVector p p))) =
    2 * (complexMem p).1.target.indicator (Moduli.wirtingerBar (u ∘ chartPoint p)) z
  rw [chartDeriv_turn hp, chartDeriv_unitVector hp, mul_one, indicator_of_mem
    (show z ∈ (complexMem p).1.target from hzt), Moduli.wirtingerBar]
  ring

/-- A form with coefficients determines them. -/
theorem eq_zero_of_formOf_eq_zero {σ : atlas ℂ S → ℂ → ℂ} (hσ : σ ∈ zeroOneForms S)
    (h : formOf σ = 0) : σ = 0 := by
  funext e z
  by_cases hz : z ∈ e.1.target
  · obtain ⟨_, q, rfl⟩ := e
    have hp := chartPoint_mem_source hz
    have h1 := formOf_apply hσ hp (unitVector q (chartPoint q z))
    rw [chartDeriv_unitVector hp, map_one, one_smul, chartCoord_chartPoint hz, h] at h1
    exact (congrFun h1 0).symm
  · exact (hσ e e).2.1 hz

variable [CompactSpace S]

/-- Holomorphic functions on a closed connected surface are constant. -/
theorem eq_of_dbar_eq_zero [ConnectedSpace S] {w : S → Fin 1 → ℂ}
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) ∞ w) (h : dbar w = 0) (p q : S) : w p = w q := by
  have hu := isSmoothFunction_of_contMDiff hw
  have hu' := (Moduli.isSmoothFunction_const 2).mul hu
  have h1 : dbar w = formOf (Moduli.dbar fun p => 2 * w p 0) := by
    rw [← dbar_eq_formOf hu]
    exact congrArg dbar (funext fun p => funext fun k => congrArg (w p) (Subsingleton.elim k 0))
  have h2 := eq_zero_of_formOf_eq_zero (Moduli.dbar_mem hu') (h1.symm.trans h)
  obtain ⟨c, hc⟩ := CurveField.Complex.exists_eq_const_of_dbar_eq_zero hu' fun e z hz => by
    have h3 := congrFun (congrFun h2 e) z
    rwa [Moduli.dbar, indicator_of_mem hz] at h3
  refine funext fun k => ?_
  rw [Subsingleton.elim k 0]
  exact mul_left_cancel₀ two_ne_zero ((congrFun hc p).trans (congrFun hc q).symm)

theorem dualPairing_surjective :
    Function.Surjective (CurveField.Complex.dualPairing S) := fun φ => by
  obtain ⟨η, hη⟩ := Moduli.formToDual_surjective φ
  exact ⟨⟨_, Moduli.conjForm_mem η.2⟩, LinearMap.ext fun θ => LinearMap.congr_fun hη θ⟩

/-- A form is a combination of forms, up to the image of a function, exactly when its functional on
the holomorphic forms is the combination of theirs. -/
theorem exists_eq_dbar_add_iff {ι : Type*} [Fintype ι] {σ : zeroOneForms S}
    (τ : ι → zeroOneForms S) (a : ι → ℝ) :
    (∃ w ∈ realFunctions S 1, formOf σ.1 = dbar w + ∑ j, a j • formOf (τ j).1) ↔
      CurveField.Complex.dualPairing S σ =
        ∑ j, a j • CurveField.Complex.dualPairing S (τ j) := by
  set P := CurveField.Complex.dualPairing S
  have hP : P σ = ∑ j, a j • P (τ j) ↔ P (σ - ∑ j, a j • τ j) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [LinearMap.map_smul_of_tower]
  rw [hP, CurveField.Complex.dualPairing_eq_zero_iff]
  have hF : formOf (σ - ∑ j, a j • τ j : zeroOneForms S).1 =
      formOf σ.1 - ∑ j, a j • formOf (τ j).1 := by
    simp
  constructor
  · rintro ⟨w, hw, h⟩
    have hu := isSmoothFunction_of_contMDiff hw.1
    have hu' := (Moduli.isSmoothFunction_const 2).mul hu
    have h1 : dbar w = formOf (Moduli.dbar fun p => 2 * w p 0) := by
      rw [← dbar_eq_formOf hu]
      exact congrArg dbar (funext fun p => funext fun k => congrArg (w p) (Subsingleton.elim k 0))
    refine ⟨_, hu', sub_eq_zero.1 (eq_zero_of_formOf_eq_zero
      (sub_mem (Moduli.dbar_mem hu') (Subtype.prop _)) ?_)⟩
    rw [map_sub, hF, h, add_sub_cancel_right, h1]
    exact sub_self _
  · rintro ⟨u, hu, h⟩
    have hu' := (Moduli.isSmoothFunction_const 2⁻¹).mul hu
    have h1 : (fun p => 2 * (2⁻¹ * u p)) = u := funext fun p => mul_inv_cancel_left₀ two_ne_zero _
    refine ⟨_, ⟨contMDiff_of_isSmoothFunction hu', fun p hp => ?_⟩,
      eq_add_of_sub_eq (hF.symm.trans ?_)⟩
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
      exact hp.elim
    · rw [dbar_eq_formOf hu', ← h]
      exact congrArg (formOf ∘ Moduli.dbar) h1.symm

private theorem exists_forms [ConnectedSpace S] :
    ∃ (n : ℕ) (h : Fin n → antilinearForms S 1),
      (n : ℤ) = 2 - AlgebraicTopology.eulerCharacteristic S ∧ ∀ f ∈ antilinearForms S 1,
        ∃! a : Fin n → ℝ, ∃ w ∈ realFunctions S 1, f = dbar w + ∑ j, a j • (h j).1 := by
  have hfin : Module.Finite ℝ (Dual ℂ (holomorphicOneForms S)) := Module.Finite.trans ℂ _
  set b := finBasis ℝ (Dual ℂ (holomorphicOneForms S))
  choose τ hτ using fun j => dualPairing_surjective (b j)
  refine ⟨_, fun j => ⟨formOf (τ j).1, formOf_mem (τ j).2⟩, ?_, fun f hf => ?_⟩
  · rw [finrank_real_of_complex, Subspace.dual_finrank_eq, Moduli.finrank_holomorphicOneForms,
      HomSpaces.eulerCharacteristic_eq_of_isOfType (Moduli.isOfType_genus S)]
    push_cast
    ring
  · obtain ⟨σ, hσ, rfl⟩ := exists_formOf_eq hf
    simp only [exists_eq_dbar_add_iff (σ := ⟨σ, hσ⟩) τ, hτ]
    simpa only [Basis.equivFun_symm_apply, eq_comm] using b.equivFun.symm.bijective.existsUnique
      (CurveField.Complex.dualPairing S ⟨σ, hσ⟩)

omit [BoundarylessManifold (𝓡∂ 2) S] in
/-- **The antilinear forms on a closed connected surface**, modulo the images of the functions, have
the dimension `2 - χ`. -/
theorem exists_antilinearForms_eq [ConnectedSpace S] (hb : (𝓡∂ 2).boundary S = ∅) :
    ∃ (n : ℕ) (h : Fin n → antilinearForms S 1),
      (n : ℤ) = 2 - AlgebraicTopology.eulerCharacteristic S ∧ ∀ f ∈ antilinearForms S 1,
        ∃! a : Fin n → ℝ, ∃ w ∈ realFunctions S 1, f = dbar w + ∑ j, a j • (h j).1 :=
  have := ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 hb
  exists_forms

end BareCurves
