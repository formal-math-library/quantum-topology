/-
Functions and antilinear forms on a surface with boundary that live in one chart.
-/
import Canon.Lemmas.BareCurves.Linear.Dbar
import Canon.Lemmas.BareCurves.Linear.LinearisedEquation
import Canon.Lemmas.BareCurves.Linear.SupBound
import Canon.Lemmas.RiemannSurface.BorderedInterior

/-!
# Functions and forms in a chart

A map `ξ` of the plane with compact support in the image of a chart is a function on the surface,
and gives an antilinear form.  The operator `w ↦ dw + i dw ∘ i` is `∂ₛ + i ∂ₜ` in the chart.

## Main definitions

* `BareCurves.chartCoord`: the complex coordinate of the chart at a point.
* `BareCurves.ofChart`, `BareCurves.formOfChart`: the function and the form of a map of the plane.

## Main results

* `BareCurves.dbar_ofChart`: the operator in a chart.
-/

open Set SkeinCount
open EuclideanHalfSpace (ofComplex toComplex)
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The complex coordinate of the chart at `q`. -/
def chartCoord (q p : S) : ℂ := planeEquiv (extChartAt (𝓡∂ 2) q p)

/-- The numbers that are in the image of the chart at `q`, after their imaginary part is replaced by
zero if it is negative. -/
def chartRegion (q : S) : Set ℂ := ofComplex ⁻¹' (chartAt (EuclideanHalfSpace 2) q).target

theorem isOpen_chartRegion (q : S) : IsOpen (chartRegion q) :=
  (chartAt (EuclideanHalfSpace 2) q).open_target.preimage EuclideanHalfSpace.continuous_ofComplex

theorem toComplex_eq_chartCoord (q p : S) :
    toComplex (chartAt (EuclideanHalfSpace 2) q p) = chartCoord q p := rfl

theorem chartCoord_mem {q p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source) :
    chartCoord q p ∈ chartRegion q := by
  rw [extChartAt_source] at hp
  rw [← toComplex_eq_chartCoord, chartRegion, mem_preimage, EuclideanHalfSpace.ofComplex_toComplex]
  exact (chartAt (EuclideanHalfSpace 2) q).map_source hp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The function on the surface that is `ξ` in the chart at `q`, and zero outside. -/
def ofChart (q : S) (ξ : ℂ → F) : S → F :=
  (extChartAt (𝓡∂ 2) q).source.indicator (ξ ∘ chartCoord q)

omit [NormedSpace ℝ F] in
theorem ofChart_apply {q p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source) (ξ : ℂ → F) :
    ofChart q ξ p = ξ (chartCoord q p) :=
  indicator_of_mem hp _

omit [NormedSpace ℝ F] in
theorem ofChart_of_notMem {q p : S} (hp : p ∉ (extChartAt (𝓡∂ 2) q).source) (ξ : ℂ → F) :
    ofChart q ξ p = 0 :=
  indicator_of_notMem hp _

/-- The preimage of a compact set under the coordinate is compact. -/
theorem isCompact_chartCoord_preimage (q : S) {C : Set ℂ} (hC : IsCompact C)
    (h : C ⊆ chartRegion q) :
    IsCompact ((extChartAt (𝓡∂ 2) q).source ∩ chartCoord q ⁻¹' C) := by
  have : (extChartAt (𝓡∂ 2) q).source ∩ chartCoord q ⁻¹' C =
      (fun z => (chartAt (EuclideanHalfSpace 2) q).symm (ofComplex z)) '' (C ∩ {z | 0 ≤ z.im}) := by
    ext p
    constructor
    · rintro ⟨hp, hpC⟩
      refine ⟨chartCoord q p, ⟨hpC, (chartAt (EuclideanHalfSpace 2) q p).2⟩, ?_⟩
      rw [extChartAt_source] at hp
      simp only
      rw [← toComplex_eq_chartCoord, EuclideanHalfSpace.ofComplex_toComplex]
      exact (chartAt (EuclideanHalfSpace 2) q).left_inv hp
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      rw [extChartAt_source]
      refine ⟨(chartAt (EuclideanHalfSpace 2) q).map_target (h hz), ?_⟩
      rw [mem_preimage, ← toComplex_eq_chartCoord,
        (chartAt (EuclideanHalfSpace 2) q).right_inv (h hz),
        EuclideanHalfSpace.toComplex_ofComplex hz0]
      exact hz
  rw [this]
  exact (hC.inter_right (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn
    fun z hz => (((chartAt (EuclideanHalfSpace 2) q).continuousAt_symm (h hz.1)).comp
      EuclideanHalfSpace.continuous_ofComplex.continuousAt).continuousWithinAt

omit [NormedSpace ℝ F] in
theorem support_ofChart_subset (q : S) (ξ : ℂ → F) :
    (ofChart q ξ).support ⊆ (extChartAt (𝓡∂ 2) q).source ∩ chartCoord q ⁻¹' tsupport ξ :=
  fun p hp => by
    rw [ofChart, support_indicator] at hp
    exact ⟨hp.1, subset_tsupport ξ hp.2⟩

omit [NormedSpace ℝ F] in
theorem tsupport_ofChart_subset [T2Space S] (q : S) {ξ : ℂ → F} (hc : HasCompactSupport ξ)
    (hs : tsupport ξ ⊆ chartRegion q) :
    tsupport (ofChart q ξ) ⊆ (extChartAt (𝓡∂ 2) q).source ∩ chartCoord q ⁻¹' tsupport ξ :=
  closure_minimal (support_ofChart_subset q ξ) (isCompact_chartCoord_preimage q hc hs).isClosed

section Smooth

variable [BorderedRiemannSurface S]

theorem contMDiffAt_chartCoord {q p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (chartCoord q) p :=
  planeEquiv.contDiff.contMDiff.contMDiffAt.comp p
    (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hp))

/-- The differential of the coordinate, in the chart at the point. -/
def chartDeriv (q p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  planeEquiv.toContinuousLinearMap.comp (tangentCoordChange (𝓡∂ 2) p q p)

theorem hasMFDerivAt_chartCoord {q p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source) :
    HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (chartCoord q) p (chartDeriv q p) := by
  rw [extChartAt_source] at hp
  have h := hasMFDerivAt_extChartAt (I := 𝓡∂ 2) hp
  rw [mfderiv_chartAt_eq_tangentCoordChange hp] at h
  exact planeEquiv.hasFDerivAt.hasMFDerivAt.comp p h

theorem chartDeriv_turn {q p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source)
    (v : EuclideanSpace ℝ (Fin 2)) : chartDeriv q p (turn v) = Complex.I * chartDeriv q p v := by
  simp only [chartDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [tangentCoordChange_turn (mem_extChartAt_source p) hp, planeEquiv_turn]

/-- Functions in a chart are smooth. -/
theorem contMDiff_ofChart {q : S} {ξ : ℂ → F} (hξ : ξ ∈ smoothTests F (chartRegion q)) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, F) ∞ (ofChart q ξ) := by
  refine contMDiff_of_tsupport fun p hp => ?_
  have hp' := (tsupport_ofChart_subset q hξ.2.1 hξ.2.2 hp).1
  refine (hξ.1.contMDiff.contMDiffAt.comp p (contMDiffAt_chartCoord hp')).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source q).mem_nhds hp'] with r hr
  exact ofChart_apply hr ξ

/-- The antilinear form of a map of the plane, in the chart at `q`. -/
def formOfChart {n : ℕ} (q : S) (g : ℂ → Fin n → ℂ) (p : S) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
  (Complex.conjCLE.toContinuousLinearMap.comp (chartDeriv q p)).smulRight (ofChart q g p)

theorem formOfChart_apply {n : ℕ} (q : S) (g : ℂ → Fin n → ℂ) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) :
    formOfChart q g p v = starRingEnd ℂ (chartDeriv q p v) • ofChart q g p := rfl

theorem contMDiff_tangentProj : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2) ∞
    fun w : TangentBundle (𝓡∂ 2) S => w.1 :=
  Bundle.contMDiff_proj _

/-- The differential of the coordinate is smooth on the tangent bundle. -/
theorem contMDiffAt_chartDeriv {q : S} {v : TangentBundle (𝓡∂ 2) S}
    (hv : v.1 ∈ (extChartAt (𝓡∂ 2) q).source) : ContMDiffAt (𝓡∂ 2).tangent 𝓘(ℝ, ℂ) ∞
      (fun w : TangentBundle (𝓡∂ 2) S => chartDeriv q w.1 w.2) v := by
  refine (contMDiffAt_mfderiv (contMDiffAt_chartCoord hv)).congr_of_eventuallyEq ?_
  filter_upwards [(contMDiff_tangentProj v).continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source q).mem_nhds hv)] with w hw
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => L w.2)
    (hasMFDerivAt_chartCoord hw).mfderiv.symm

theorem tsupport_formOfChart_subset {n : ℕ} (q : S) {g : ℂ → Fin n → ℂ} (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ chartRegion q) :
    tsupport (formOfChart q g) ⊆ (extChartAt (𝓡∂ 2) q).source ∩ chartCoord q ⁻¹' tsupport g := by
  refine (closure_mono (t := (ofChart q g).support) fun p hp h =>
    Function.mem_support.1 hp ?_).trans (tsupport_ofChart_subset q hc hs)
  exact ContinuousLinearMap.ext fun v =>
    (congrArg (starRingEnd ℂ (chartDeriv q p v) • ·) h).trans (smul_zero _)

/-- Forms in a chart are smooth and antilinear. -/
theorem formOfChart_mem {n : ℕ} {q : S} {g : ℂ → Fin n → ℂ}
    (hg : g ∈ smoothTests (Fin n → ℂ) (chartRegion q)) : formOfChart q g ∈ antilinearForms S n := by
  refine ⟨fun v => ?_, fun p v => ?_⟩
  · have hπ := contMDiff_tangentProj v
    by_cases hv : v.1 ∈ tsupport (ofChart q g)
    · have h := Complex.conjCLE.contDiff.contMDiff.contMDiffAt.comp v (contMDiffAt_chartDeriv
        (tsupport_ofChart_subset q hg.2.1 hg.2.2 hv).1)
      exact (contDiff_fst.smul contDiff_snd : ContDiff ℝ ∞ fun x : ℂ × (Fin n → ℂ) => x.1 • x.2)
        |>.contMDiff.contMDiffAt.comp v (h.prodMk_space ((contMDiff_ofChart hg _).comp v hπ))
    · refine contMDiffAt_const (c := (0 : Fin n → ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hπ.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hv)] with w hw
      exact (congrArg _ (image_eq_zero_of_notMem_tsupport hw)).trans
        (smul_zero (starRingEnd ℂ (chartDeriv q w.1 w.2)))
  · rw [formOfChart_apply, formOfChart_apply]
    by_cases hp : p ∈ (extChartAt (𝓡∂ 2) q).source
    · rw [chartDeriv_turn hp, map_mul, Complex.conj_I, neg_smul, neg_mul, neg_smul, mul_smul]
    · rw [ofChart_of_notMem hp, smul_zero, smul_zero, smul_zero]

omit [BorderedRiemannSurface S] in
/-- The operator kills functions that are constant near a point. -/
theorem dbar_eq_zero_of_eventuallyEq {n : ℕ} {w : S → Fin n → ℂ} {p : S} {c : Fin n → ℂ}
    (h : w =ᶠ[𝓝 p] fun _ => c) : dbar w p = 0 := by
  have h' : (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) w p :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)) = 0 := h.mfderiv_eq.trans mfderiv_const
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [dbar, h']
  change (0 : Fin n → ℂ) + Complex.I • (0 : Fin n → ℂ) = 0
  simp

/-- The antilinear part of a real linear map. -/
private theorem apply_add_apply_I_mul {n : ℕ} (L : ℂ →L[ℝ] (Fin n → ℂ)) (ζ : ℂ) :
    L ζ + Complex.I • L (Complex.I * ζ) = starRingEnd ℂ ζ • (L 1 + Complex.I • L Complex.I) := by
  have h1 : L ζ = (ζ.re : ℂ) • L 1 + (ζ.im : ℂ) • L Complex.I := by
    rw [Complex.coe_smul, Complex.coe_smul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.re_add_im]
  have h2 : L (Complex.I * ζ) = (-ζ.im : ℂ) • L 1 + (ζ.re : ℂ) • L Complex.I := by
    rw [← Complex.ofReal_neg, Complex.coe_smul, Complex.coe_smul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h3 : starRingEnd ℂ ζ = ζ.re - ζ.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [h1, h2, h3]
  match_scalars
  · ring
  · linear_combination (ζ.im : ℂ) * Complex.I_mul_I

/-- **The operator in a chart** is `∂ₛ + i ∂ₜ`. -/
theorem dbar_ofChart {n : ℕ} {q : S} {ξ : ℂ → Fin n → ℂ}
    (hξ : ξ ∈ smoothTests (Fin n → ℂ) (chartRegion q)) : dbar (ofChart q ξ) =
      formOfChart q fun z => fderiv ℝ ξ z 1 + Complex.I • fderiv ℝ ξ z Complex.I := by
  funext p
  refine ContinuousLinearMap.ext fun v => ?_
  rw [formOfChart_apply]
  by_cases hp : p ∈ (extChartAt (𝓡∂ 2) q).source
  · have h : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) (ofChart q ξ) p
        ((fderiv ℝ ξ (chartCoord q p)).comp (chartDeriv q p)) := by
      refine ((hξ.1.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt.comp p
        (hasMFDerivAt_chartCoord hp)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source q).mem_nhds hp] with r hr
      exact ofChart_apply hr ξ
    rw [ofChart_apply hp, ← apply_add_apply_I_mul, ← chartDeriv_turn hp]
    have h' : (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) (ofChart q ξ) p :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)) =
          (fderiv ℝ ξ (chartCoord q p)).comp (chartDeriv q p) := h.mfderiv
    simp only [dbar, h']
    rfl
  · have h0 : ofChart q ξ =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport (ofChart q ξ)).isOpen_compl.mem_nhds fun h =>
        hp (tsupport_ofChart_subset q hξ.2.1 hξ.2.2 h).1] with r hr
      exact image_eq_zero_of_notMem_tsupport hr
    rw [ofChart_of_notMem hp, smul_zero, dbar_eq_zero_of_eventuallyEq h0]
    rfl

/-- The point with a given coordinate in the chart at `q`. -/
def chartPoint (q : S) (z : ℂ) : S := (extChartAt (𝓡∂ 2) q).symm (planeEquiv.symm z)

omit [BorderedRiemannSurface S] in
theorem chartPoint_chartCoord {q p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source) :
    chartPoint q (chartCoord q p) = p := by
  rw [chartPoint, chartCoord, ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt (𝓡∂ 2) q).left_inv hp

/-- The vector whose image under the differential of the coordinate is `1`. -/
def unitVector (q p : S) : EuclideanSpace ℝ (Fin 2) :=
  tangentCoordChange (𝓡∂ 2) q p p (planeEquiv.symm 1)

theorem chartDeriv_unitVector {q p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source) :
    chartDeriv q p (unitVector q p) = 1 := by
  simp only [chartDeriv, unitVector, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [tangentCoordChange_comp ⟨⟨hp, mem_extChartAt_source p⟩, hp⟩, tangentCoordChange_self hp,
    ContinuousLinearEquiv.apply_symm_apply]

theorem chartDeriv_injective {q p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source) :
    Function.Injective (chartDeriv q p) := fun v w h => by
  have h' : tangentCoordChange (𝓡∂ 2) q p p (tangentCoordChange (𝓡∂ 2) p q p v) =
      tangentCoordChange (𝓡∂ 2) q p p (tangentCoordChange (𝓡∂ 2) p q p w) :=
    congrArg _ (planeEquiv.injective h)
  have hpp := mem_extChartAt_source (I := 𝓡∂ 2) p
  rwa [tangentCoordChange_comp ⟨⟨hpp, hp⟩, hpp⟩, tangentCoordChange_comp ⟨⟨hpp, hp⟩, hpp⟩,
    tangentCoordChange_self hpp, tangentCoordChange_self hpp] at h'

/-- An antilinear form in the chart at `q`. -/
theorem apply_eq_smul {n : ℕ} {q p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source)
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)} (hf : f ∈ antilinearForms S n)
    (v : EuclideanSpace ℝ (Fin 2)) :
    f p v = starRingEnd ℂ (chartDeriv q p v) • f p (unitVector q p) := by
  set ζ := chartDeriv q p v with hζ
  have hv : v = ζ.re • unitVector q p + ζ.im • turn (unitVector q p) := by
    refine chartDeriv_injective hp ?_
    rw [map_add, map_smul, map_smul, chartDeriv_turn hp, chartDeriv_unitVector hp, ← hζ]
    apply Complex.ext <;> simp
  have h3 : starRingEnd ℂ ζ = ζ.re - ζ.im * Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul, hf.2]
  rw [h3, ← Complex.coe_smul, ← Complex.coe_smul]
  module

omit [BorderedRiemannSurface S] in
/-- The points with a coordinate inside the image of the chart. -/
theorem chartPoint_mem {q : S} {z : ℂ}
    (hz : z ∈ BorderedRiemannSurface.insideTarget (chartAt (EuclideanHalfSpace 2) q)) :
    planeEquiv.symm z ∈ interior (extChartAt (𝓡∂ 2) q).target := by
  have h1 : IsOpen {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  refine mem_interior.2 ⟨{v | 0 < v 0} ∩ (𝓡∂ 2).symm ⁻¹' (chartAt (EuclideanHalfSpace 2) q).target,
    fun v hv => ?_, h1.inter ((chartAt (EuclideanHalfSpace 2) q).open_target.preimage
      (𝓡∂ 2).continuous_symm), hz.1, ?_⟩
  · rw [extChartAt_target, range_modelWithCornersEuclideanHalfSpace]
    exact ⟨hv.2, (le_of_lt hv.1 : 0 ≤ v 0)⟩
  · rw [mem_preimage, ← ofComplex_planeEquiv, ContinuousLinearEquiv.apply_symm_apply]
    exact hz.2

omit [BorderedRiemannSurface S] in
/-- The coordinate of the point with a given coordinate. -/
theorem chartCoord_chartPoint {q : S} {z : ℂ}
    (hz : z ∈ BorderedRiemannSurface.insideTarget (chartAt (EuclideanHalfSpace 2) q)) :
    chartCoord q (chartPoint q z) = z := by
  rw [chartCoord, chartPoint, (extChartAt (𝓡∂ 2) q).right_inv (interior_subset (chartPoint_mem hz)),
    ContinuousLinearEquiv.apply_symm_apply]

theorem contMDiffAt_chartPoint {q : S} {z : ℂ}
    (hz : z ∈ BorderedRiemannSurface.insideTarget (chartAt (EuclideanHalfSpace 2) q)) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (chartPoint q) z :=
  ((contMDiffOn_extChartAt_symm q).contMDiffAt (mem_interior_iff_mem_nhds.1
    (chartPoint_mem hz))).comp z planeEquiv.symm.contDiff.contMDiff.contMDiffAt

/-- The coefficient of a smooth form in a chart is smooth. -/
theorem contDiffOn_coefficient {n : ℕ} (q : S)
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)} (hf : f ∈ antilinearForms S n) :
    ContDiffOn ℝ ∞ (fun z => f (chartPoint q z) (unitVector q (chartPoint q z)))
      (BorderedRiemannSurface.insideTarget (chartAt (EuclideanHalfSpace 2) q)) := by
  intro z hz
  have h1 := chartPoint_mem hz
  have h3 : chartPoint q z ∈ (extChartAt (𝓡∂ 2) q).source :=
    (extChartAt (𝓡∂ 2) q).map_target (interior_subset h1)
  have h4 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun p => (⟨p, unitVector q p⟩ : TangentBundle (𝓡∂ 2) S)) (chartPoint q z) := by
    refine (Bundle.Trivialization.contMDiffAt_iff (e := trivializationAt
      (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) q) ?_).2 ⟨contMDiffAt_id, ?_⟩
    · rw [Bundle.Trivialization.mem_source]
      exact (extChartAt_source (𝓡∂ 2) q ▸ h3 :)
    · refine (contMDiffAt_const (c := planeEquiv.symm 1)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source q).mem_nhds h3] with p hp
      exact planeEquiv.injective ((chartDeriv_unitVector hp).trans
        (planeEquiv.apply_symm_apply 1).symm)
  exact ((hf.1 _).comp z (h4.comp z (contMDiffAt_chartPoint hz))).contDiffAt.contDiffWithinAt

/-- **Forms with support inside a chart** are forms of maps of the plane. -/
theorem exists_formOfChart_eq [CompactSpace S] {n : ℕ} {q : S}
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)} (hf : f ∈ antilinearForms S n)
    {U : Set ℂ} (hUo : IsOpen U)
    (hU : U ⊆ BorderedRiemannSurface.insideTarget (chartAt (EuclideanHalfSpace 2) q))
    (hs : tsupport f ⊆ (extChartAt (𝓡∂ 2) q).source ∩ chartCoord q ⁻¹' U) :
    ∃ g ∈ smoothTests (Fin n → ℂ) U, formOfChart q g = f := by
  set c : ℂ → Fin n → ℂ := fun z => f (chartPoint q z) (unitVector q (chartPoint q z)) with hc
  have hK : IsCompact (chartCoord q '' tsupport f) :=
    (isClosed_tsupport f).isCompact.image_of_continuousOn fun p hp =>
      (contMDiffAt_chartCoord (hs hp).1).continuousAt.continuousWithinAt
  have hKU : chartCoord q '' tsupport f ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hs hp).2
  have h0 : ∀ z ∉ chartCoord q '' tsupport f, U.indicator c z = 0 := fun z hz => by
    by_contra h
    have hzU : z ∈ U := mem_of_indicator_ne_zero h
    rw [indicator_of_mem hzU] at h
    refine hz ⟨chartPoint q z, subset_tsupport f fun h' => h ?_, ?_⟩
    · rw [hc]
      simp only [h']
      rfl
    · rw [chartCoord, chartPoint, (extChartAt (𝓡∂ 2) q).right_inv
        (interior_subset (chartPoint_mem (hU hzU))), ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨U.indicator c, ⟨contDiff_iff_contDiffAt.2 fun z => ?_, HasCompactSupport.intro hK h0,
    (closure_minimal (fun z hz => by_contra fun h => Function.mem_support.1 hz (h0 z h))
      hK.isClosed).trans hKU⟩, ?_⟩
  · by_cases hz : z ∈ U
    · refine (((contDiffOn_coefficient q hf).mono hU).contDiffAt
        (hUo.mem_nhds hz)).congr_of_eventuallyEq ?_
      filter_upwards [hUo.mem_nhds hz] with y hy
      exact indicator_of_mem hy c
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKU h)] with y hy
      exact h0 y hy
  · funext p
    refine ContinuousLinearMap.ext fun v => ?_
    rw [formOfChart_apply]
    by_cases hp : p ∈ (extChartAt (𝓡∂ 2) q).source ∩ chartCoord q ⁻¹' U
    · rw [ofChart_apply hp.1, indicator_of_mem (mem_preimage.1 hp.2), apply_eq_smul hp.1 hf]
      simp only [hc, chartPoint_chartCoord hp.1]
    · have h1 : f p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hs h)
      have h2 : ofChart q (U.indicator c) p = 0 := by
        by_cases hp' : p ∈ (extChartAt (𝓡∂ 2) q).source
        · rw [ofChart_apply hp', indicator_of_notMem fun h : chartCoord q p ∈ U => hp ⟨hp', h⟩]
        · exact ofChart_of_notMem hp' _
      rw [h1, h2, smul_zero]
      rfl

end Smooth

end BareCurves
