/-
Readings along sections of a chart family moved in time.
-/
import Canon.Lemmas.FloerApplications.Signs.PointReading
import Canon.Lemmas.FloerAnalysis.Transverse.ChartRep

/-!
# Readings along sections moved in time

Along a differentiable curve of sections of a chart family the value of a reading, moved in time,
is differentiable in the time and the parameter together: in the parameter its derivative is the
evaluation of the reading in the frame of the section at the velocity of the curve, in the time
it is the speed of the reading at the disk of the section.

## Main results

* `FarFloer.Signs.hasFDerivAt_rep_moved`: the value of a section moved in time.
* `FarFloer.Signs.exists_hasFDerivAt_reading`: the value of a reading.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FarFloer.Signs

open FloerAnalysis (stripForm)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The value of a curve of sections at a point moved in time. -/
theorem hasFDerivAt_rep_moved (hp : 2 < p) (hp' : p ≠ ⊤)
    {γ : ℝ → FloerAnalysis.TR.StripSections d p} {w : FloerAnalysis.TR.StripSections d p} {t₀ : ℝ}
    (hγ : HasDerivAt γ w t₀) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hd : DifferentiableWithinAt ℝ (FloerAnalysis.CR.rep (γ t₀)) strip q) :
    HasFDerivAt (fun z : ℝ × ℝ => FloerAnalysis.CR.rep (γ z.2) (q.1, q.2 + z.1))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (fderivWithin ℝ (FloerAnalysis.CR.rep (γ t₀)) strip q (0, 1)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (FloerAnalysis.CR.rep w q)) (0, t₀) := by
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : FloerAnalysis.TR.StripSections d p),
      ∀ x ∈ strip, ‖FloerAnalysis.CR.rep η x‖ ≤ C * ‖η‖ :=
    ⟨‖FloerAnalysis.TR.repBounded (F₀ := fun _ => FloerAnalysis.CR.realSubspace d)
        (F₁ := fun _ => FloerAnalysis.CR.realSubspace d) hp hp'‖,
          ContinuousLinearMap.opNorm_nonneg _,
      fun η x hx =>
      ((FloerAnalysis.TR.repBounded hp hp' η).norm_coe_le_norm ⟨x, hx⟩).trans
        (ContinuousLinearMap.le_opNorm _ _)⟩
  have hmem : ∀ z : ℝ × ℝ, (q.1, q.2 + z.1) ∈ strip := fun z => ⟨hq.1, mem_univ _⟩
  have hline : HasFDerivAt (fun z : ℝ × ℝ => (q.1, q.2 + z.1))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, t₀) :=
    (hasFDerivAt_const q.1 _).prodMk ((hasFDerivAt_fst).const_add q.2)
  -- the section itself
  have h₀ : HasFDerivAt (fun z : ℝ × ℝ => FloerAnalysis.CR.rep (γ t₀) (q.1, q.2 + z.1))
      ((fderivWithin ℝ (FloerAnalysis.CR.rep (γ t₀)) strip q).comp
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))) (0, t₀) := by
    refine hasFDerivWithinAt_univ.1 (HasFDerivWithinAt.comp _ ?_ hline.hasFDerivWithinAt
      fun z _ => hmem z)
    simpa using hd.hasFDerivWithinAt
  -- the motion of the curve
  have h₁ : HasFDerivAt (fun z : ℝ × ℝ =>
      FloerAnalysis.CR.rep (γ z.2 - γ t₀ - (z.2 - t₀) • w) (q.1, q.2 + z.1))
      (0 : ℝ × ℝ →L[ℝ] (Fin d → ℂ)) (0, t₀) := by
    rw [hasFDerivAt_iff_isLittleO]
    simp only [sub_self, zero_smul, map_zero, Pi.zero_apply, sub_zero,
      zero_apply]
    have hs : (fun z : ℝ × ℝ => γ z.2 - γ t₀ - (z.2 - t₀) • w) =o[𝓝 ((0 : ℝ), t₀)]
        fun z => z.2 - t₀ :=
      (hasDerivAt_iff_isLittleO.1 hγ).comp_tendsto continuous_snd.continuousAt
    refine (Asymptotics.IsBigO.trans_isLittleO ?_ hs).trans_isBigO
      (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_))
    · exact Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun z => hC _ _ (hmem z))
    · rw [one_mul]
      exact le_trans (by simp) (le_max_right _ _)
  -- the velocity moved
  have h₂ : HasFDerivAt (fun z : ℝ × ℝ => (z.2 - t₀) •
      FloerAnalysis.CR.rep w (q.1, q.2 + z.1))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (FloerAnalysis.CR.rep w q)) (0, t₀) := by
    have hc : Tendsto (fun z : ℝ × ℝ => FloerAnalysis.CR.rep w (q.1, q.2 + z.1))
        (𝓝 (0, t₀)) (𝓝 (FloerAnalysis.CR.rep w q)) := by
      have := (FloerAnalysis.CR.continuousOn_rep w).comp_continuous
        (f := fun z : ℝ × ℝ => (q.1, q.2 + z.1)) (by fun_prop) hmem
      simpa [Function.comp_def] using this.tendsto ((0 : ℝ), t₀)
    rw [hasFDerivAt_iff_isLittleO]
    simp only [sub_self, zero_smul, sub_zero, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_snd', Prod.snd_sub, ← smul_sub]
    have h := (Asymptotics.isBigO_refl (fun z : ℝ × ℝ => z.2 - t₀) (𝓝 ((0 : ℝ), t₀))).smul_isLittleO
      ((Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hc))
    refine h.trans_isBigO (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_))
    rw [one_mul, smul_eq_mul, mul_one]
    exact le_trans (by simp) (le_max_right _ _)
  refine ((h₀.add h₁).add h₂).congr_fderiv ?_ |>.congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  · refine ContinuousLinearMap.ext fun z => ?_
    have e : ((0 : ℝ), z.1) = z.1 • ((0 : ℝ), (1 : ℝ)) := by simp
    simp only [add_zero, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.smulRight_apply]
    erw [e, map_smul]
    rfl
  · simp only [Pi.add_apply]
    rw [map_sub, map_sub, map_smul]
    simp only [Pi.sub_apply, Pi.smul_apply]
    abel

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The value of a reading along a curve of sections moved in time. -/
theorem exists_hasFDerivAt_reading (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {γ : ℝ → FloerAnalysis.TR.StripSections d p} {w : FloerAnalysis.TR.StripSections d p} {t₀ : ℝ}
    (hγ : HasDerivAt γ w t₀) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : FloerAnalysis.TR.IsSectionOf Φ ρ (γ t₀) u)
    (hsm : ContDiffOn ℝ ∞ (FloerAnalysis.CR.rep (γ t₀)) strip) {a : PointReading d X}
    (ha : a.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hz : stripForm u a.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre).source) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun z : ℝ × ℝ => a.form (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre
        (Φ ((a.point.1, a.point.2 + z.1),
          FloerAnalysis.CR.rep (γ z.2) (a.point.1, a.point.2 + z.1))))) L (0, t₀) ∧
      L (1, 0) = a.speed u ∧
      L (0, 1) = a.inFrame (FloerAnalysis.Transverse.chartRep Φ J
        (FloerAnalysis.CR.rep (γ t₀))) (FloerAnalysis.CR.rep w a.point) := by
  set ξ := FloerAnalysis.CR.rep (γ t₀)
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre ∘ Φ with hg
  obtain ⟨hU, hgs⟩ := FloerAnalysis.Transverse.contDiffOn_chart_comp hc a.centre
  have hq : a.point ∈ strip := ⟨Ioo_subset_Icc_self ha.1, mem_univ _⟩
  have hnhds : strip ∈ 𝓝 a.point := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ha)
    (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hV : (a.point, ξ a.point) ∈ V := hc.subset_source ⟨hq, hu.mem_ball _⟩
  have hsrc : Φ (a.point, ξ a.point) ∈ (chartAt (Fin d → ℂ) a.centre).source := by
    rw [← hu.2 _ hq]
    rwa [extChartAt_source] at hz
  have hgd : HasFDerivAt g (fderiv ℝ g (a.point, ξ a.point)) (a.point, ξ a.point) :=
    ((hgs.contDiffAt (hU.mem_nhds ⟨hV, hsrc⟩)).differentiableAt (by simp)).hasFDerivAt
  have hrep := hasFDerivAt_rep_moved hp hp' hγ hq (hsm.differentiableOn (by simp) _ hq)
  have hline : HasFDerivAt (fun z : ℝ × ℝ => (a.point.1, a.point.2 + z.1))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, t₀) :=
    (hasFDerivAt_const a.point.1 _).prodMk ((hasFDerivAt_fst).const_add a.point.2)
  have hcomp := a.form.hasFDerivAt.comp (x := ((0 : ℝ), t₀))
    (HasFDerivAt.comp (x := ((0 : ℝ), t₀)) (g := g) (by simpa using hgd) (hline.prodMk hrep))
  refine ⟨_, hcomp, ?_, ?_⟩
  · have he : (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre (stripForm u q)) =ᶠ[𝓝 a.point]
        fun q => g (q, ξ q) := by
      filter_upwards [hnhds] with q hq
      rw [hu.2 q hq]
      rfl
    have hd := hgd.comp (f := fun q => (q, ξ q)) a.point ((hasFDerivAt_id a.point).prodMk
      (((hsm.differentiableOn (by simp) _ hq).differentiableAt hnhds).hasFDerivAt))
    rw [PointReading.speed, (hd.congr_of_eventuallyEq he).fderiv]
    simp [fderivWithin_of_mem_nhds hnhds, ξ]
  · simp [PointReading.inFrame, FloerAnalysis.Transverse.frameInChart_chartRep hc hV hsrc, g, ξ,
      Prod.mk_zero_zero]

end FarFloer.Signs
