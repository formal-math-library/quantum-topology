/-
Evaluations along nearby sections, and the stability of the sign of a speed.
-/
import Canon.Lemmas.FloerApplications.Signs.DualKernel
import Canon.Lemmas.FloerApplications.Signs.OrbitSlice
import Canon.Lemmas.FloerApplications.Signs.OrbitVelocity

/-!
# The sign of a speed is stable

Evaluations of readings depend continuously on the section and the time.  Where two readings
frame, the velocity of translation at a nearby section is the combination by their speeds of the
continuous dual vectors of the kernel, so the changes of their values over a short time, continuous
in the disk, fix the two speeds up to a small error: a speed keeps its sign.

## Main results

* `FarFloer.Signs.IsOrbitSetting.continuousAt_inFrame`: the evaluations.
* `FarFloer.Signs.IsOrbitSetting.exists_dual_kernel`: the dual vectors.
* `FarFloer.Signs.IsOrbitSetting.eventually_speed_mul_pos`: the speed keeps its sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FarFloer.Signs

open FloerAnalysis (translate stripForm)

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : FloerAnalysis.Orientation.FramedTori (d := d) Tα Tβ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}

omit [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The value of a section at a point is continuous in the section and the point together. -/
theorem continuous_rep_eval (hp : 2 < p) (hp' : p ≠ ⊤) :
    Continuous fun z : FloerAnalysis.TR.StripSections d p × strip =>
      FloerAnalysis.CR.rep z.1 z.2 :=
  continuous_eval.comp
    (((FloerAnalysis.TR.repBounded hp hp').continuous.comp continuous_fst).prodMk continuous_snd)

namespace IsOrbitSetting

variable {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {u : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ} {ξ : FloerAnalysis.TR.StripSections d p}

/-- Near a section and a time the value stays in a chart, and there the evaluation of a reading,
moved in time, depends continuously on both. -/
theorem continuousAt_inFrame (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) {e : PointReading d X} (he : e.point ∈ strip)
    {τ₀ : ℝ}
    (hz : stripForm u.1 (e.shift τ₀).point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source) :
    (∀ᶠ z : FloerAnalysis.TR.StripSections d p × ℝ in 𝓝 (ξ, τ₀),
      Φ ((e.shift z.2).point, FloerAnalysis.CR.rep z.1 (e.shift z.2).point) ∈
        (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source) ∧
      ContinuousAt (fun z : (FloerAnalysis.TR.StripSections d p × ℝ) ×
          FloerAnalysis.TR.StripSections d p =>
        (e.shift z.1.2).inFrame (FloerAnalysis.Transverse.chartRep Φ J
          (FloerAnalysis.CR.rep z.1.1)) (FloerAnalysis.CR.rep z.2 (e.shift z.1.2).point))
        ((ξ, τ₀), ξ) ∧
      ContinuousAt (fun z : FloerAnalysis.TR.StripSections d p × ℝ =>
        (e.shift z.2).inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep z.1)))
        (ξ, τ₀) ∧
      ∀ w, ContinuousAt (fun z : (FloerAnalysis.TR.StripSections d p × ℝ) ×
          FloerAnalysis.TR.StripSections d p =>
        (e.shift z.1.2).inFrame (FloerAnalysis.Transverse.chartRep Φ J
          (FloerAnalysis.CR.rep z.1.1)) (FloerAnalysis.CR.rep z.2 (e.shift z.1.2).point))
        ((ξ, τ₀), w) := by
  have hmem : ∀ τ, (e.shift τ).point ∈ strip := fun τ => ⟨he.1, mem_univ _⟩
  have hpt : Continuous fun τ : ℝ => (⟨(e.shift τ).point, hmem τ⟩ : strip) :=
    (continuous_const.prodMk (continuous_const.add continuous_id)).subtype_mk _
  have hp2 : Continuous fun z : FloerAnalysis.TR.StripSections d p × ℝ =>
      (⟨(e.shift z.2).point, hmem z.2⟩ : strip) := hpt.comp continuous_snd
  have hev' : Continuous fun z : FloerAnalysis.TR.StripSections d p × ℝ =>
      FloerAnalysis.CR.rep z.1 (e.shift z.2).point :=
    Continuous.comp (g := fun z : FloerAnalysis.TR.StripSections d p × strip =>
        FloerAnalysis.CR.rep z.1 z.2)
      (f := fun z : FloerAnalysis.TR.StripSections d p × ℝ =>
        ((z.1, ⟨(e.shift z.2).point, hmem z.2⟩) : FloerAnalysis.TR.StripSections d p × strip))
      (continuous_rep_eval hS.two_lt hS.ne_top) (continuous_fst.prodMk hp2)
  have hrep : Continuous fun z : FloerAnalysis.TR.StripSections d p × ℝ =>
      ((e.shift z.2).point, FloerAnalysis.CR.rep z.1 (e.shift z.2).point) :=
    Continuous.prodMk (continuous_subtype_val.comp hp2) hev'
  obtain ⟨hU, hgs⟩ := FloerAnalysis.Transverse.contDiffOn_chart_comp hc e.centre
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre ∘ Φ
  set U := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) e.centre).source
  have h₀ : ((e.shift τ₀).point, FloerAnalysis.CR.rep ξ (e.shift τ₀).point) ∈ U := by
    refine ⟨hc.subset_source ⟨hmem τ₀, hξ.mem_ball _⟩, ?_⟩
    rw [mem_preimage, ← hξ.2 _ (hmem τ₀)]
    rwa [extChartAt_source] at hz
  have hev : ∀ᶠ z : FloerAnalysis.TR.StripSections d p × ℝ in 𝓝 (ξ, τ₀),
      ((e.shift z.2).point, FloerAnalysis.CR.rep z.1 (e.shift z.2).point) ∈ U :=
    hrep.continuousAt.preimage_mem_nhds (hU.mem_nhds h₀)
  have hD : ContinuousAt (fun z : FloerAnalysis.TR.StripSections d p × ℝ => e.form.comp
      ((fderiv ℝ g ((e.shift z.2).point, FloerAnalysis.CR.rep z.1 (e.shift z.2).point)).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)))) (ξ, τ₀) :=
    continuousAt_const.clm_comp ((ContinuousAt.comp
      (f := fun z : FloerAnalysis.TR.StripSections d p × ℝ =>
        ((e.shift z.2).point, FloerAnalysis.CR.rep z.1 (e.shift z.2).point))
      ((hgs.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds h₀))
      hrep.continuousAt).clm_comp continuousAt_const)
  have hin : ContinuousAt (fun z : FloerAnalysis.TR.StripSections d p × ℝ =>
      (e.shift z.2).inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep z.1)))
      (ξ, τ₀) := by
    refine hD.congr (hev.mono fun z hz' => ?_)
    simp only [PointReading.inFrame]
    rw [show (e.shift z.2).centre = e.centre from rfl,
      FloerAnalysis.Transverse.frameInChart_chartRep hc hz'.1 hz'.2]
    rfl
  have key : ∀ {f : FloerAnalysis.TR.StripSections d p × ℝ → (Fin d → ℂ) →L[ℝ] ℝ},
      ContinuousAt f (ξ, τ₀) → ∀ w : FloerAnalysis.TR.StripSections d p,
      ContinuousAt (fun z : (FloerAnalysis.TR.StripSections d p × ℝ) ×
        FloerAnalysis.TR.StripSections d p => f z.1) ((ξ, τ₀), w) :=
    fun hf w => ContinuousAt.comp (f := Prod.fst) (x := ((ξ, τ₀), w)) hf continuousAt_fst
  refine ⟨hev.mono fun z hz' => by rw [extChartAt_source]; exact hz'.2, ?_, hin, fun w => ?_⟩
  all_goals
    exact (key hin _).clm_apply
      (((continuous_rep_eval hS.two_lt hS.ne_top).comp
        (continuous_snd.prodMk (hpt.comp (continuous_snd.comp continuous_fst)))).continuousAt)

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The evaluation of a reading as a form on the sections is continuous in the section. -/
theorem continuousAt_evalForm (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) {e : PointReading d X} (he : e.point ∈ strip)
    (hz : stripForm u.1 e.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source) :
    ContinuousAt (fun η : FloerAnalysis.TR.StripSections d p =>
      FloerAnalysis.Orientation.evalForm hS.two_lt hS.ne_top ⟨e.point, he⟩
        (e.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η)))) ξ := by
  have h0 : (e.shift 0) = e := by simp [PointReading.shift]
  obtain ⟨-, -, h, -⟩ := hS.continuousAt_inFrame hc hξ he (τ₀ := 0) (by rwa [h0])
  have h' : ContinuousAt (fun η : FloerAnalysis.TR.StripSections d p =>
      (e.shift 0).inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η))) ξ :=
    ContinuousAt.comp (f := fun η : FloerAnalysis.TR.StripSections d p => (η, (0 : ℝ))) h
      (continuousAt_id.prodMk continuousAt_const)
  rw [h0] at h'
  exact h'.clm_comp continuousAt_const

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The derivative of the equation is continuous at a section of a disk. -/
theorem continuousAt_fderiv_equation (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) :
    ContinuousAt (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J)) ξ := by
  obtain ⟨hU, heq⟩ := FloerAnalysis.Continuation.isOpen_and_contDiffOn_equation (p := p) hS.two_lt
    hS.ne_top (hS.straight.isStripCoeff hc)
  exact (heq.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hξ.1)

/-- Where two readings frame at a section they do so at the nearby ones, and two vectors dual to
their evaluations in the kernel depend continuously on it. -/
theorem exists_dual_kernel (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) {a b : PointReading d X} (ha : a.point ∈ strip)
    (hb : b.point ∈ strip)
    (hza : stripForm u.1 a.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre).source)
    (hzb : stripForm u.1 b.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) b.centre).source)
    (hfr : (pairBorder (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)) a
        b).IsFraming ((FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)).operator J)
      (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ wa wb : FloerAnalysis.TR.StripSections d p → FloerAnalysis.TR.StripSections d p,
      ContinuousAt wa ξ ∧ ContinuousAt wb ξ ∧
      (Function.Surjective
          (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ) ∧
        FiniteDimensional ℝ
          (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ).ker) ∧
      ∀ᶠ η in 𝓝 ξ,
        Function.Bijective (fun w : FloerAnalysis.TR.StripSections d p =>
          (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) η w,
            ![a.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η))
                (FloerAnalysis.CR.rep w a.point),
              b.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η))
                (FloerAnalysis.CR.rep w b.point)])) ∧
          (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) η (wa η) = 0 ∧
            a.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η))
              (FloerAnalysis.CR.rep (wa η) a.point) = 1 ∧
            b.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η))
              (FloerAnalysis.CR.rep (wa η) b.point) = 0) ∧
          (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) η (wb η) = 0 ∧
            a.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η))
              (FloerAnalysis.CR.rep (wb η) a.point) = 0 ∧
            b.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η))
              (FloerAnalysis.CR.rep (wb η) b.point) = 1) ∧
          ∀ w, fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) η w = 0 →
            w = a.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η))
                (FloerAnalysis.CR.rep w a.point) • wa η +
              b.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η))
                (FloerAnalysis.CR.rep w b.point) • wb η := by
  have := FloerAnalysis.completeSpace_stripBoundarySpace (V := Fin d → ℂ) (p := p) hS.two_lt
    hS.ne_top (fun _ => FloerAnalysis.CR.realSubspace d) (fun _ => FloerAnalysis.CR.realSubspace d)
  obtain ⟨wa, wb, hwa, hwb, hev⟩ := exists_dual_vectors
    (hS.continuousAt_fderiv_equation hc hξ) (hS.continuousAt_evalForm hc hξ ha hza)
    (hS.continuousAt_evalForm hc hξ hb hzb) ((hS.isFraming_pairBorder_iff hc u.2 hξ ha hb).1 hfr)
  exact ⟨wa, wb, hwa, hwb, surjective_and_finiteDimensional_ker hev.self_of_nhds.1
    hev.self_of_nhds.2.2.2, hev⟩

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The sections near one with values in a ball stay in a larger ball. -/
theorem eventually_norm_rep_le (hS : IsOrbitSetting p F J T φ)
    (hsmall : ∀ q, ‖FloerAnalysis.CR.rep ξ q‖ ≤ r) {r' : ℝ} (hr : r < r') :
    ∀ᶠ η : FloerAnalysis.TR.StripSections d p in 𝓝 ξ,
      ∀ q, ‖FloerAnalysis.CR.rep η q‖ ≤ r' := by
  filter_upwards [((FloerAnalysis.TR.repBounded (F₀ := fun _ => FloerAnalysis.CR.realSubspace d)
    (F₁ := fun _ => FloerAnalysis.CR.realSubspace d) hS.two_lt hS.ne_top).continuous.tendsto
    ξ).eventually (ball_mem_nhds _ (sub_pos.2 hr))] with η hη q
  by_cases hq : q ∈ strip
  · have h1 := norm_le_norm_add_norm_sub' (FloerAnalysis.CR.rep η q) (FloerAnalysis.CR.rep ξ q)
    have h2 : ‖FloerAnalysis.CR.rep η q - FloerAnalysis.CR.rep ξ q‖ ≤ r' - r :=
      ((BoundedContinuousFunction.norm_coe_le_norm
        (FloerAnalysis.TR.repBounded hS.two_lt hS.ne_top η -
          FloerAnalysis.TR.repBounded hS.two_lt hS.ne_top ξ) ⟨q, hq⟩).trans
            (by rw [← dist_eq_norm]; exact (mem_ball.1 hη).le))
    linarith [hsmall q]
  · rw [FloerAnalysis.CR.rep_of_notMem η hq, norm_zero]
    linarith [(norm_nonneg _).trans (hsmall (0, 0))]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The value of a reading is continuous at a disk with value in its chart. -/
theorem continuousAt_value {e : PointReading d X} (he : e.point ∈ strip)
    (hz : stripForm u.1 e.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source) :
    ContinuousAt (fun v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ => e.value v.1) u := by
  have hev : Continuous fun v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ =>
      stripForm v.1 e.point :=
    ((continuous_eval_const (FloerAnalysis.GLUB.stripPointIn ⟨e.point.1, he.1⟩ e.point.2)).comp
      continuous_subtype_val).congr fun v =>
        FloerAnalysis.GLUB.apply_stripPointIn v.1 ⟨e.point.1, he.1⟩ e.point.2
  exact e.form.continuous.continuousAt.comp (ContinuousAt.comp (x := u)
    (f := fun v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ => stripForm v.1 e.point)
    (continuousAt_extChartAt' hz) hev.continuousAt)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Near a disk with value at a point in a chart the values stay in the chart. -/
theorem eventually_value_mem {e : PointReading d X} (he : e.point ∈ strip)
    (hz : stripForm u.1 e.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source) :
    ∀ᶠ v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ in 𝓝 u,
      stripForm v.1 e.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source := by
  have hev : Continuous fun v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ =>
      stripForm v.1 e.point :=
    ((continuous_eval_const (FloerAnalysis.GLUB.stripPointIn ⟨e.point.1, he.1⟩ e.point.2)).comp
      continuous_subtype_val).congr fun v =>
        FloerAnalysis.GLUB.apply_stripPointIn v.1 ⟨e.point.1, he.1⟩ e.point.2
  exact hev.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds hz)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Where the velocity is a combination of two vectors by the speeds of two readings, the change of
a value over a time is the combination of the evaluations of the two vectors at a time between. -/
theorem exists_value_translate_sub_eq (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) (hr : 2 * r < ρ)
    (hsmall : ∀ q, ‖FloerAnalysis.CR.rep ξ q‖ ≤ r) {a b e : PointReading d X}
    (ha : a.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hb : b.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (he : e.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hza : stripForm u.1 a.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre).source)
    (hzb : stripForm u.1 b.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) b.centre).source) {h : ℝ}
    (hh : 0 < h)
    (hze : ∀ τ ∈ Icc (0 : ℝ) h,
      stripForm u.1 (e.shift τ).point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source)
    {wa wb : FloerAnalysis.TR.StripSections d p}
    (hspan : ∀ w, fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ w = 0 →
      w = a.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
          (FloerAnalysis.CR.rep w a.point) • wa +
        b.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
          (FloerAnalysis.CR.rep w b.point) • wb) :
    ∃ τ ∈ Icc (0 : ℝ) h, e.value (translate h u.1) - e.value u.1 =
      h * (a.speed u.1 * (e.shift τ).inFrame (FloerAnalysis.Transverse.chartRep Φ J
            (FloerAnalysis.CR.rep ξ)) (FloerAnalysis.CR.rep wa (e.shift τ).point) +
        b.speed u.1 * (e.shift τ).inFrame (FloerAnalysis.Transverse.chartRep Φ J
            (FloerAnalysis.CR.rep ξ)) (FloerAnalysis.CR.rep wb (e.shift τ).point)) := by
  obtain ⟨k, hk, hkv, -⟩ := hS.exists_velocity hc hξ hr hsmall
  have hd := fun τ hτ => hasDerivAt_value_translate (u := u) e he (hze τ hτ)
  obtain ⟨τ, hτm, hτe⟩ := exists_hasDerivAt_eq_slope (fun σ => e.value (translate σ u.1))
    (fun σ => (e.shift σ).speed u.1) hh
    (fun σ hσ => (hd σ hσ).continuousAt.continuousWithinAt)
    (fun σ hσ => hd σ (Ioo_subset_Icc_self hσ))
  refine ⟨τ, Ioo_subset_Icc_self hτm, ?_⟩
  have hk' := hspan k hk
  rw [hkv a ha hza, hkv b hb hzb] at hk'
  have hsp := hkv (e.shift τ) ⟨he.1, mem_univ _⟩ (hze τ (Ioo_subset_Icc_self hτm))
  rw [hk'] at hsp
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsp
  rw [hsp, hτe, sub_zero, mul_div_cancel₀ _ hh.ne']
  simp [FloerAnalysis.translate_eq_comp_diskShift, FloerAnalysis.diskShift_zero]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Near a section and the time zero the two dual vectors have nearly orthonormal evaluations by
two readings, with values in the charts. -/
theorem exists_window (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) {e : PointReading d X} (he : e.point ∈ strip)
    (hz : stripForm u.1 e.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source)
    {wa wb : FloerAnalysis.TR.StripSections d p → FloerAnalysis.TR.StripSections d p}
    (hwa : ContinuousAt wa ξ) (hwb : ContinuousAt wb ξ) {m n : ℝ}
    (hm : e.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
      (FloerAnalysis.CR.rep (wa ξ) e.point) = m)
    (hn : e.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
      (FloerAnalysis.CR.rep (wb ξ) e.point) = n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : FloerAnalysis.TR.StripSections d p × ℝ in 𝓝 (ξ, 0),
      Φ ((e.shift z.2).point, FloerAnalysis.CR.rep z.1 (e.shift z.2).point) ∈
        (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source ∧
      |(e.shift z.2).inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep z.1))
        (FloerAnalysis.CR.rep (wa z.1) (e.shift z.2).point) - m| ≤ ε ∧
      |(e.shift z.2).inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep z.1))
        (FloerAnalysis.CR.rep (wb z.1) (e.shift z.2).point) - n| ≤ ε := by
  have h0 : e.shift 0 = e := by simp [PointReading.shift]
  obtain ⟨hsrc, -, -, h⟩ := hS.continuousAt_inFrame hc hξ he (τ₀ := 0) (by rwa [h0])
  have key : ∀ {w : FloerAnalysis.TR.StripSections d p → FloerAnalysis.TR.StripSections d p},
      ContinuousAt w ξ → ∀ {v : ℝ}, e.inFrame (FloerAnalysis.Transverse.chartRep Φ J
        (FloerAnalysis.CR.rep ξ)) (FloerAnalysis.CR.rep (w ξ) e.point) = v →
      ∀ᶠ z : FloerAnalysis.TR.StripSections d p × ℝ in 𝓝 (ξ, 0),
      |(e.shift z.2).inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep z.1))
        (FloerAnalysis.CR.rep (w z.1) (e.shift z.2).point) - v| ≤ ε := fun {w} hw {v} hv => by
    have hH := ContinuousAt.comp (x := (ξ, (0 : ℝ)))
      (f := fun z : FloerAnalysis.TR.StripSections d p × ℝ => (z, w z.1))
      (h (w ξ)) (continuousAt_id.prodMk (ContinuousAt.comp (g := w) hw continuousAt_fst))
    have := hH.eventually (closedBall_mem_nhds _ hε)
    simp only [Function.comp_apply, h0, hv] at this
    exact this
  exact hsrc.and ((key hwa hm).and (key hwb hn))

/-- **A speed keeps its sign.**  Where two readings frame and the speed of the first is not zero,
its speed has the same sign at the nearby disks. -/
theorem eventually_speed_mul_pos (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) (hr : 2 * r < ρ)
    (hsmall : ∀ q, ‖FloerAnalysis.CR.rep ξ q‖ ≤ r) {a b : PointReading d X}
    (ha : a.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hb : b.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hza : stripForm u.1 a.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre).source)
    (hzb : stripForm u.1 b.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) b.centre).source)
    (hfr : (pairBorder (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)) a
        b).IsFraming ((FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)).operator J)
      (stripSections d) (stripTargets d) (stripForms d))
    (hne : a.speed u.1 ≠ 0) :
    ∀ᶠ v in 𝓝 u, 0 < a.speed v.1 * a.speed u.1 := by
  have hap : a.point ∈ strip := ⟨Ioo_subset_Icc_self ha.1, mem_univ _⟩
  have hbp : b.point ∈ strip := ⟨Ioo_subset_Icc_self hb.1, mem_univ _⟩
  obtain ⟨wa, wb, hwa, hwb, ⟨hsurj, hfin⟩, hdual⟩ :=
    hS.exists_dual_kernel hc hξ hap hbp hza hzb hfr
  obtain ⟨-, ⟨-, ha1, hb1⟩, ⟨-, ha2, hb2⟩, hspan⟩ := hdual.self_of_nhds
  obtain ⟨ε, hε, δ, hδ, hsign⟩ := exists_mul_pos_of_pair hne (b.speed u.1)
  obtain ⟨O, hO, I, hI, hOI⟩ := mem_nhds_prod_iff.1
    ((hS.exists_window hc hξ hap hza hwa hwb ha1 ha2 hε).and
      (hS.exists_window hc hξ hbp hzb hwa hwb hb1 hb2 hε))
  obtain ⟨μ, hμ, hμI⟩ := Metric.mem_nhds_iff.1 hI
  obtain ⟨h, hh, hhμ⟩ := exists_between hμ
  have hu : ξ ∈ O := mem_of_mem_nhds hO
  have hwin : ∀ {η}, η ∈ O → ∀ {τ}, τ ∈ Icc (0 : ℝ) h → _ := fun {η} hη {τ} hτ =>
    hOI (mk_mem_prod hη (hμI (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
      exact lt_of_le_of_lt hτ.2 hhμ)))
  have hsrc : ∀ (v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) η,
      FloerAnalysis.TR.IsSectionOf Φ ρ η v.1 → η ∈ O → ∀ τ ∈ Icc (0 : ℝ) h,
      stripForm v.1 (a.shift τ).point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre).source ∧
      stripForm v.1 (b.shift τ).point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) b.centre).source :=
    fun v η hη hηO τ hτ => by
    rw [hη.2 (a.shift τ).point ⟨hap.1, mem_univ _⟩, hη.2 (b.shift τ).point ⟨hbp.1, mem_univ _⟩]
    exact ⟨(hwin hηO hτ).1.1, (hwin hηO hτ).2.1⟩
  have hcont : ∀ e : PointReading d X, e.point ∈ strip →
      stripForm u.1 (e.shift h).point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source →
      stripForm u.1 e.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source →
      ∀ᶠ v in 𝓝 u, |(e.value (translate h v.1) - e.value v.1) -
        (e.value (translate h u.1) - e.value u.1)| ≤ h * δ := fun e he hz₁ hz₂ => by
    have hC := (continuousAt_value (e := e.shift h) (u := u) ⟨he.1, mem_univ _⟩ hz₁).sub
      (continuousAt_value he hz₂)
    filter_upwards [hC.eventually (closedBall_mem_nhds _ (mul_pos hh hδ))] with v hv
    rw [e.value_translate h he, e.value_translate h he]
    exact hv
  filter_upwards [hS.eventually_exists_section hc hξ hr hsmall hsurj
      (inter_mem hO ((hS.eventually_norm_rep_le hsmall
        (show r < (ρ + 2 * r) / 4 by linarith)).and hdual)),
    hcont a hap (hsrc u ξ hξ hu h ⟨hh.le, le_rfl⟩).1 hza,
    hcont b hbp (hsrc u ξ hξ hu h ⟨hh.le, le_rfl⟩).2 hzb]
    with v hsec hΔa hΔb
  obtain ⟨η, ⟨hηO, hηs, -, -, -, hηd⟩, hη, -⟩ := hsec
  have hr' : 2 * ((ρ + 2 * r) / 4) < ρ := by linarith
  have hsv := hsrc v η hη hηO
  have hsu := hsrc u ξ hξ hu
  have hv0 : stripForm v.1 a.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre).source ∧
      stripForm v.1 b.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) b.centre).source := by
    simpa [PointReading.shift] using hsv 0 ⟨le_rfl, hh.le⟩
  obtain ⟨τa, hτa, hea⟩ := hS.exists_value_translate_sub_eq hc hη hr' hηs ha hb ha hv0.1 hv0.2 hh
    (fun τ hτ => (hsv τ hτ).1) hηd
  obtain ⟨τb, hτb, heb⟩ := hS.exists_value_translate_sub_eq hc hη hr' hηs ha hb hb hv0.1 hv0.2 hh
    (fun τ hτ => (hsv τ hτ).2) hηd
  obtain ⟨σa, hσa, hea₀⟩ := hS.exists_value_translate_sub_eq hc hξ hr hsmall ha hb ha hza hzb hh
    (fun τ hτ => (hsu τ hτ).1) hspan
  obtain ⟨σb, hσb, heb₀⟩ := hS.exists_value_translate_sub_eq hc hξ hr hsmall ha hb hb hza hzb hh
    (fun τ hτ => (hsu τ hτ).2) hspan
  rw [hea, hea₀] at hΔa
  rw [heb, heb₀] at hΔb
  exact hsign hh (hwin hηO hτa).1.2 (hwin hηO hτb).2.2 (hwin hu hσa).1.2 (hwin hu hσb).2.2
    hΔa hΔb

end IsOrbitSetting

end FarFloer.Signs
