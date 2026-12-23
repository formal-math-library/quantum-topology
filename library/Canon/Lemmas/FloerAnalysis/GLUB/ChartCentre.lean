/-
Centres of strips read in a chart along a disc, as linear constraints on sections.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.GLUA.CentreFunctional
import Canon.Lemmas.FloerAnalysis.GLUA.LocalFunctional
import Canon.Lemmas.FloerAnalysis.GLUA.Spliced
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Centres in a chart

Along a disc `f` let `Ψ (p, z)` be the coordinate of `z` in a chart at the point `p` of the strip.
Near an interior point where the velocity of `f` in the chart is not zero there is a weight `ψ` such
that `Φ u r = ∫ ψ p (Ψ (p, u (p + r)) - Ψ (p, f p))`, cut off in `u` away from the chart, is a
centre functional.  In the chart its zeros are a linear constraint on sections, and on a spliced
section this is the constraint of the piece.

## Main statements

* `FloerAnalysis.GLUB.exists_chartCentre`: the centre functional and its weight.
* `FloerAnalysis.GLUB.exists_chartVelocity_ne_zero`: a disc not constant in time has such a point.
* `FloerAnalysis.GLUB.ae_val_shift_splicedSection_left`,
  `FloerAnalysis.GLUB.ae_val_shift_splicedSection_right`: a spliced section on the two windows.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Metric MeasureTheory
open HeegaardFloer (strip)

noncomputable section

namespace FloerAnalysis.GLUB

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

section Velocity

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {W : Set ((ℝ × ℝ) × X)}
  {Ψ : (ℝ × ℝ) × X → V} {f : ℝ × ℝ → X}

/-- The derivative in time of `f`, read in the fixed chart at the point. -/
def chartVelocity (Ψ : (ℝ × ℝ) × X → V) (f : ℝ × ℝ → X) (p : ℝ × ℝ) : V :=
  deriv (fun τ => Ψ (p, f (p.1, τ))) p.2

/-- The disc seen in the chart at another point is smooth in both points. -/
theorem exists_contDiffOn_chart_along (hW : IsOpen W)
    (hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ Ψ W)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f (Ioo (0 : ℝ) 1 ×ˢ univ)) :
    ∃ Ω : Set ((ℝ × ℝ) × ℝ), IsOpen Ω ∧
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => Ψ (q.1, f (q.1.1, q.2))) Ω ∧
      ∀ q : (ℝ × ℝ) × ℝ, q.1.1 ∈ Ioo (0 : ℝ) 1 → (q.1, f (q.1.1, q.2)) ∈ W → q ∈ Ω := by
  set S : Set ((ℝ × ℝ) × ℝ) := (fun q => q.1.1) ⁻¹' Ioo (0 : ℝ) 1
  have hS : IsOpen S := isOpen_Ioo.preimage (by fun_prop)
  have hsm : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : (ℝ × ℝ) × ℝ => (q.1, f (q.1.1, q.2))) S :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk (hf.comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
      fun q hq => ⟨hq, mem_univ _⟩)
  exact ⟨S ∩ (fun q : (ℝ × ℝ) × ℝ => (q.1, f (q.1.1, q.2))) ⁻¹' W,
    hsm.continuousOn.isOpen_inter_preimage hS hW,
    contMDiffOn_iff_contDiffOn.1 (hΨ.comp (hsm.mono inter_subset_left) inter_subset_right),
    fun q h₁ h₂ => ⟨h₁, h₂⟩⟩

variable (hW : IsOpen W) (hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ Ψ W)
  (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f (Ioo (0 : ℝ) 1 ×ˢ univ))
  (hfW : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → (p, f p) ∈ W)

include hW hΨ hf hfW

/-- The velocity in the chart is continuous on the open strip. -/
theorem continuousOn_chartVelocity :
    ContinuousOn (chartVelocity Ψ f) (Ioo (0 : ℝ) 1 ×ˢ univ) := by
  obtain ⟨Ω, hΩ, hG, hmem⟩ := exists_contDiffOn_chart_along hW hΨ hf
  have hmaps : MapsTo (fun p : ℝ × ℝ => (p, p.2)) (Ioo (0 : ℝ) 1 ×ˢ univ) Ω :=
    fun p hp => hmem _ hp.1 (hfW p hp.1)
  refine ((((hG.continuousOn_fderiv_of_isOpen hΩ (by simp)).comp
    (continuous_id.prodMk continuous_snd).continuousOn hmaps).clm_apply
      (continuousOn_const (c := ((0 : ℝ × ℝ), (1 : ℝ))))).congr fun p hp => ?_)
  exact ((((hG.differentiableOn (by simp)).differentiableAt
    (hΩ.mem_nhds (hmaps hp))).hasFDerivAt).comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p).prodMk (hasDerivAt_id' p.2))).deriv

/-- A disc not constant in time on the open strip has a point where its velocity in the chart is
not zero. -/
theorem exists_chartVelocity_ne_zero {Φ : (ℝ × ℝ) × V → X} {O : Set ((ℝ × ℝ) × V)}
    (hO : IsOpen O) (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × V) 𝓘(ℝ, E) ∞ Φ O)
    (hright : ∀ q ∈ W, (q.1, Ψ q) ∈ O ∧ Φ (q.1, Ψ q) = q.2) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {t t' : ℝ} (hne : f (s, t) ≠ f (s, t')) :
    ∃ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 ∧ chartVelocity Ψ f p ≠ 0 := by
  by_contra! h
  obtain ⟨Ω, hΩ, hG, hmem⟩ := exists_contDiffOn_chart_along hW hΨ hf
  refine hne (IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun τ => f (s, τ))
    ((IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_) t t')
  have hp₀ : ((s, t₀), f (s, t₀)) ∈ W := hfW (s, t₀) hs
  have hcont : Continuous fun τ => f (s, τ) :=
    hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun τ => ⟨hs, mem_univ _⟩
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
    ((continuous_const.prodMk hcont).continuousAt.preimage_mem_nhds (x := t₀)
      (hW.mem_nhds hp₀))
  set φ : ℝ → V := fun τ => Ψ ((s, t₀), f (s, τ))
  have hzero : ∀ τ ∈ ball t₀ η, HasDerivAt φ 0 τ := by
    intro τ hτ
    -- the chart at `(s, τ)` followed by the chart at `(s, t₀)`
    set c : ℝ → V := fun x => Ψ ((s, τ), f (s, x))
    have hτW : ((s, τ), f (s, τ)) ∈ W := hfW (s, τ) hs
    obtain ⟨hO', hinv⟩ := hright _ hτW
    have hH : DifferentiableAt ℝ (fun v => Ψ ((s, t₀), Φ ((s, τ), v))) (c τ) := by
      rw [← mdifferentiableAt_iff_differentiableAt]
      have h₁ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun v => Φ ((s, τ), v)) (c τ) :=
        (hΦ.contMDiffAt (hO.mem_nhds hO')).comp (c τ)
          (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
      have h₂ : ((s, t₀), Φ ((s, τ), c τ)) ∈ W := by
        show ((s, t₀), Φ ((s, τ), Ψ ((s, τ), f (s, τ)))) ∈ W
        rw [hinv]
        exact hball hτ
      exact (((hΨ.contMDiffAt (hW.mem_nhds h₂)).comp (c τ)
        (contMDiffAt_const.prodMk h₁)).mdifferentiableAt (by simp))
    have hc : HasDerivAt c 0 τ := by
      have hd : HasDerivAt c _ τ := (((hG.differentiableOn (by simp)).differentiableAt
        (hΩ.mem_nhds (hmem ((s, τ), τ) hs hτW))).hasFDerivAt).comp_hasDerivAt τ
          ((hasDerivAt_const τ (s, τ)).prodMk (hasDerivAt_id' τ))
      have h0 : deriv c τ = 0 := h (s, τ) hs
      exact h0 ▸ hd.differentiableAt.hasDerivAt
    have hev : ∀ᶠ x in 𝓝 τ, φ x = Ψ ((s, t₀), Φ ((s, τ), c x)) := by
      filter_upwards [(continuous_const.prodMk hcont).continuousAt.preimage_mem_nhds
        (hW.mem_nhds hτW)] with x hx
      simp only [φ, c, (hright _ hx).2]
    have := hH.hasFDerivAt.comp_hasDerivAt τ hc
    rw [map_zero] at this
    exact this.congr_of_eventuallyEq hev
  filter_upwards [ball_mem_nhds t₀ hη] with τ hτ
  have heq : φ τ = φ t₀ := isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball t₀ η).isPreconnected
    (fun x hx => (hzero x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hzero x hx).hasFDerivAt.fderiv]
      exact ContinuousLinearMap.ext fun y => by simp)
    hτ (mem_ball_self hη)
  calc f (s, τ) = Φ ((s, t₀), φ τ) := (hright _ (hball hτ)).2.symm
    _ = Φ ((s, t₀), φ t₀) := by rw [heq]
    _ = f (s, t₀) := (hright _ hp₀).2

end Velocity

section Pairing

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Set ((ℝ × ℝ) × X)}
  {G : (ℝ × ℝ) × X → ℝ} {w : ℝ × ℝ → ℝ} {χ : X → ℝ} {B : Set (ℝ × ℝ)} {Z : Set X}

/-- A smooth weight of the point and a continuous cut-off of the value make a function that is
smooth on part of one chart a global function, differentiable in time with continuous derivative. -/
theorem continuous_cutoff_pairing (hW : IsOpen W)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ G W) (hw : ContDiff ℝ ∞ w)
    (hχ : Continuous χ) (hB : IsClosed B) (hZ : IsClosed Z) (hwB : ∀ p ∉ B, w p = 0)
    (hχZ : ∀ z ∉ Z, χ z = 0) (hsub : B ×ˢ Z ⊆ W) {z₀ : X}
    (hchart : Z ⊆ (extChartAt 𝓘(ℝ, E) z₀).source) :
    Continuous (fun q : (ℝ × ℝ) × X => χ q.2 * (w q.1 * G q)) ∧
      (∀ q : (ℝ × ℝ) × X, DifferentiableAt ℝ
        (fun t => χ q.2 * (w (q.1.1, t) * G ((q.1.1, t), q.2))) q.1.2) ∧
      Continuous fun q : (ℝ × ℝ) × X =>
        deriv (fun t => χ q.2 * (w (q.1.1, t) * G ((q.1.1, t), q.2))) q.1.2 := by
  set e := extChartAt 𝓘(ℝ, E) z₀
  set O : Set ((ℝ × ℝ) × X) := (univ ×ˢ e.source) ∩ W
  have hO : IsOpen O := (isOpen_univ.prod (isOpen_extChartAt_source z₀)).inter hW
  have hCO : B ×ˢ Z ⊆ O := fun q hq => ⟨⟨mem_univ _, hchart hq.2⟩, hsub hq⟩
  set D : Set ((ℝ × ℝ) × E) :=
    (univ ×ˢ e.target) ∩ (fun q : (ℝ × ℝ) × E => (q.1, e.symm q.2)) ⁻¹' W
  have hD : IsOpen D :=
    (continuous_fst.continuousOn.prodMk ((continuousOn_extChartAt_symm z₀).comp
      continuous_snd.continuousOn fun q hq => hq.2)).isOpen_inter_preimage
        (isOpen_univ.prod (isOpen_extChartAt_target z₀)) hW
  set g : (ℝ × ℝ) × E → ℝ := fun q => w q.1 * G (q.1, e.symm q.2)
  have hg : ContDiffOn ℝ ∞ g D := by
    refine (hw.comp contDiff_fst).contDiffOn.mul (contMDiffOn_iff_contDiffOn.1 ?_)
    refine hG.comp (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm z₀).comp contDiff_snd.contMDiff.contMDiffOn ?_)) ?_
    · exact fun q hq => hq.1.2
    · exact fun q hq => hq.2
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × X => (q.1, e q.2)) O D := fun q hq =>
    ⟨⟨mem_univ _, e.map_source hq.1.2⟩, by
      show (q.1, e.symm (e q.2)) ∈ W
      rw [e.left_inv hq.1.2]
      exact hq.2⟩
  -- the derivative in time on the chart
  have hderiv : ∀ q ∈ O, HasDerivAt (fun t => χ q.2 * (w (q.1.1, t) * G ((q.1.1, t), q.2)))
      (χ q.2 * fderiv ℝ g (q.1, e q.2) ((0, 1), 0)) q.1.2 := fun q hq => by
    have h := ((hg.differentiableOn (by simp)).differentiableAt
      (hD.mem_nhds (hmaps hq))).hasFDerivAt
    have h' := (HasFDerivAt.comp_hasDerivAt (l := g) q.1.2 h
      (((hasDerivAt_const q.1.2 q.1.1).prodMk (hasDerivAt_id' q.1.2)).prodMk
        (hasDerivAt_const q.1.2 (e q.2)))).const_mul (χ q.2)
    simpa only [Function.comp_def, g, e.left_inv hq.1.2] using h'
  -- off the support nothing happens
  have hzero : ∀ q ∉ B ×ˢ Z,
      (fun t => χ q.2 * (w (q.1.1, t) * G ((q.1.1, t), q.2))) =ᶠ[𝓝 q.1.2] fun _ => (0 : ℝ) := by
    intro q hq
    by_cases hqZ : q.2 ∈ Z
    · have hqB : q.1 ∉ B := fun h => hq ⟨h, hqZ⟩
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (x := q.1.2) (hB.isOpen_compl.mem_nhds hqB)] with t ht
      rw [hwB (q.1.1, t) ht, zero_mul, mul_zero]
    · exact Eventually.of_forall fun t => by simp [hχZ _ hqZ]
  have htsupp : ∀ H : (ℝ × ℝ) × X → ℝ, (∀ q ∉ B ×ˢ Z, H q = 0) → ContinuousOn H O →
      Continuous H := fun H h0 hH => continuous_of_tsupport fun q hq =>
    hH.continuousAt (hO.mem_nhds (hCO (closure_minimal
      (Function.support_subset_iff'.2 h0) (hB.prod hZ) hq)))
  refine ⟨htsupp _ (fun q hq => (hzero q hq).eq_of_nhds) ?_, fun q => ?_,
    htsupp _ (fun q hq => by rw [(hzero q hq).deriv_eq, deriv_const]) ?_⟩
  · exact (hχ.comp continuous_snd).continuousOn.mul
      ((hw.continuous.comp continuous_fst).continuousOn.mul
        (hG.continuousOn.mono inter_subset_right))
  · by_cases hq : q ∈ B ×ˢ Z
    · exact (hderiv q (hCO hq)).differentiableAt
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (hzero q hq)
  · refine ((hχ.comp continuous_snd).continuousOn.mul
      (((hg.continuousOn_fderiv_of_isOpen hD (by simp)).comp
        (continuous_fst.continuousOn.prodMk ((continuousOn_extChartAt z₀).comp
          continuous_snd.continuousOn fun q hq => hq.1.2)) hmaps).clm_apply
        (continuousOn_const (c := (((0 : ℝ), (1 : ℝ)), (0 : E)))))).congr
      fun q hq => (hderiv q hq).deriv

/-- The two iterated integrals of a continuous function over a rectangle agree. -/
theorem intervalIntegral_swap_of_continuous {H : ℝ × ℝ → ℝ} (hH : Continuous H) (a b c d : ℝ) :
    ∫ s in a..b, ∫ t in c..d, H (s, t) = ∫ t in c..d, ∫ s in a..b, H (s, t) :=
  intervalIntegral_intervalIntegral_swap
    ((hH.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

/-- The integral over the strip of a function supported in a box of times, slice by slice. -/
theorem setIntegral_strip_eq {H : ℝ × ℝ → ℝ} (hH : Continuous H) {a b : ℝ} (hab : a ≤ b)
    (hsupp : ∀ p : ℝ × ℝ, p.2 ∉ Icc a b → H p = 0) :
    ∫ p in strip, H p = ∫ t in a..b, ∫ s in (0 : ℝ)..1, H (s, t) := by
  rw [strip, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (s := Icc (0 : ℝ) 1 ×ˢ Icc a b) (measurableSet_Icc.prod MeasurableSet.univ)
    (prod_mono subset_rfl (subset_univ _))
    fun p hp => hsupp p fun h => hp.2 ⟨hp.1.1, h⟩]
  have hint : IntegrableOn H (Icc (0 : ℝ) 1 ×ˢ Icc a b) :=
    hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral_swap_of_continuous hH _ _ _ _

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Along a disc, the time derivative of a weighted cut-off coordinate is its derivative in time
at the fixed value plus the weighted velocity, where the cut-off is one. -/
theorem hasDerivAt_cutoff_along (hW : IsOpen W) {Ψ : (ℝ × ℝ) × X → V}
    (hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ Ψ W) {f : ℝ × ℝ → X}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f (Ioo (0 : ℝ) 1 ×ˢ univ))
    (hw : Differentiable ℝ w) (lam : V →L[ℝ] ℝ) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hst : ((s, t), f (s, t)) ∈ W) (hχ : ∀ᶠ τ in 𝓝 t, χ (f (s, τ)) = 1) :
    HasDerivAt (fun τ => χ (f (s, τ)) * (w (s, τ) * lam (Ψ ((s, τ), f (s, τ)))))
      (deriv (fun τ => χ (f (s, t)) * (w (s, τ) * lam (Ψ ((s, τ), f (s, t))))) t +
        w (s, t) * lam (chartVelocity Ψ f (s, t))) t := by
  obtain ⟨Ω, hΩ, hGs, hmem⟩ := exists_contDiffOn_chart_along hW hΨ hf
  have hG := ((hGs.differentiableOn (by simp)).differentiableAt
    (hΩ.mem_nhds (hmem ((s, t), t) hs hst))).hasFDerivAt
  set L := fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => Ψ (q.1, f (q.1.1, q.2))) ((s, t), t)
  have hline : HasDerivAt (fun τ : ℝ => (s, τ)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id' t)
  have hw' : HasDerivAt (fun τ => w (s, τ)) (fderiv ℝ w (s, t) ((0 : ℝ), 1)) t :=
    (hw _).hasFDerivAt.comp_hasDerivAt t hline
  have hfix : HasDerivAt (fun τ => w (s, τ) * lam (Ψ ((s, τ), f (s, t))))
      (fderiv ℝ w (s, t) ((0 : ℝ), 1) * lam (Ψ ((s, t), f (s, t))) +
        w (s, t) * lam (L ((0, 1), 0))) t :=
    hw'.mul (lam.hasFDerivAt.comp_hasDerivAt t
      (hG.comp_hasDerivAt (f := fun τ => ((s, τ), t)) t (hline.prodMk (hasDerivAt_const t t))))
  have hmove : chartVelocity Ψ f (s, t) = L (0, 1) :=
    (hG.comp_hasDerivAt t ((hasDerivAt_const t (s, t)).prodMk (hasDerivAt_id' t))).deriv
  have hall : HasDerivAt (fun τ => w (s, τ) * lam (Ψ ((s, τ), f (s, τ))))
      (fderiv ℝ w (s, t) ((0 : ℝ), 1) * lam (Ψ ((s, t), f (s, t))) +
        w (s, t) * lam (L ((0, 1), 1))) t :=
    hw'.mul (lam.hasFDerivAt.comp_hasDerivAt t
      (hG.comp_hasDerivAt (f := fun τ => ((s, τ), τ)) t (hline.prodMk (hasDerivAt_id' t))))
  simp only [hχ.self_of_nhds, one_mul]
  rw [hfix.deriv, hmove, add_assoc, ← mul_add, ← map_add, ← map_add,
    show (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) + ((0 : ℝ × ℝ), (1 : ℝ)) = ((0, 1), 1) by simp]
  exact hall.congr_of_eventuallyEq (hχ.mono fun τ hτ => by simp only [hτ, one_mul])

end Pairing

section TimePairing

variable {X : Type*} [TopologicalSpace X] {K K' : (ℝ × ℝ) × X → ℝ}

/-- The pairing at the time `t` of a function on strip points and values with a map of the
cross-section. -/
def timePairing (K : (ℝ × ℝ) × X → ℝ) (t : ℝ) (γ : C(I, X)) : ℝ :=
  ∫ s in (0 : ℝ)..1, K ((s, t), γ (projIcc 0 1 zero_le_one s))

theorem continuous_timePairing_integrand (hK : Continuous K) :
    Continuous fun z : (ℝ × C(I, X)) × ℝ =>
      K ((z.2, z.1.1), z.1.2 (projIcc 0 1 zero_le_one z.2)) :=
  hK.comp ((continuous_snd.prodMk (continuous_fst.comp continuous_fst)).prodMk
    ((continuous_snd.comp continuous_fst).eval
      ((continuous_projIcc (h := zero_le_one)).comp continuous_snd)))

theorem continuous_timePairing (hK : Continuous K) :
    Continuous fun q : ℝ × C(I, X) => timePairing K q.1 q.2 :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (q : ℝ × C(I, X)) s => K ((s, q.1), q.2 (projIcc 0 1 zero_le_one s)))
    (continuous_timePairing_integrand hK) 0 1

theorem hasDerivAt_timePairing (hK : Continuous K) (hK' : Continuous K')
    (hd : ∀ q : (ℝ × ℝ) × X, HasDerivAt (fun t => K ((q.1.1, t), q.2)) (K' q) q.1.2)
    (q : ℝ × C(I, X)) :
    HasDerivAt (fun t => timePairing K t q.2) (timePairing K' q.1 q.2) q.1 := by
  set pr : ℝ → I := projIcc 0 1 zero_le_one
  have hslice : ∀ K : (ℝ × ℝ) × X → ℝ, Continuous K →
      Continuous fun z : ℝ × ℝ => K ((z.2, z.1), q.2 (pr z.2)) := fun K hK => by
    exact (continuous_timePairing_integrand hK).comp
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd :
        Continuous fun z : ℝ × ℝ => ((z.1, q.2), z.2))
  have hs1 : ∀ K : (ℝ × ℝ) × X → ℝ, Continuous K → ∀ x,
      Continuous fun s => K ((s, x), q.2 (pr s)) := fun K hK x =>
    (hslice K hK).comp (continuous_const.prodMk continuous_id : Continuous fun s : ℝ => (x, s))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall q.1 1).prod (isCompact_Icc
    (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn (hslice K' hK').continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x s => K ((s, x), q.2 (pr s))) (F' := fun x s => K' ((s, x), q.2 (pr s)))
    (bound := fun _ => C) (ball_mem_nhds q.1 one_pos)
    (Eventually.of_forall fun x => (hs1 K hK x).aestronglyMeasurable)
    ((hs1 K hK _).intervalIntegrable _ _) (hs1 K' hK' _).aestronglyMeasurable
    (ae_of_all _ fun s hs x hx => hC (x, s) ⟨ball_subset_closedBall hx,
      Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hs)⟩)
    intervalIntegrable_const
    (ae_of_all _ fun s _ x _ => hd ((s, x), q.2 (pr s)))).2

/-- If along a piece the derivative in time of the pairing is the paired derivative plus a
function with positive integral, and the pairing vanishes at both ends of the window, the integral
of the paired derivative along the piece is not zero. -/
theorem integral_timePairing_ne_zero (hK' : Continuous K') {f₀ : C(ℝ, C(I, X))} {h : ℝ × ℝ → ℝ}
    (hh : Continuous h) {a b : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, HasDerivAt
      (fun τ => K ((s, τ), f₀ τ (projIcc 0 1 zero_le_one s)))
      (K' ((s, t), f₀ t (projIcc 0 1 zero_le_one s)) + h (s, t)) t)
    (hends : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, t = a ∨ t = b →
      K ((s, t), f₀ t (projIcc 0 1 zero_le_one s)) = 0)
    (hpos : 0 < ∫ t in a..b, ∫ s in (0 : ℝ)..1, h (s, t)) :
    ∫ t in a..b, timePairing K' t (f₀ t) ≠ 0 := by
  set G : ℝ × ℝ → ℝ := fun p => K' (p, f₀ p.2 (projIcc 0 1 zero_le_one p.1))
  have hG : Continuous G := hK'.comp (continuous_id.prodMk
    ((f₀.continuous.comp continuous_snd).eval
      ((continuous_projIcc (h := zero_le_one)).comp continuous_fst)))
  have hrow : ∀ s ∈ uIcc (0 : ℝ) 1, ∫ t in a..b, (G (s, t) + h (s, t)) = 0 := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd s hs t)
      (((hG.add hh).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _),
      hends s hs b (Or.inr rfl), hends s hs a (Or.inl rfl), sub_zero]
  have hzero : ∫ t in a..b, ∫ s in (0 : ℝ)..1, (G (s, t) + h (s, t)) = 0 := by
    rw [← intervalIntegral_swap_of_continuous (H := fun p => G p + h p) (hG.add hh),
      intervalIntegral.integral_congr hrow]
    simp
  have hsplit : ∀ t, ∫ s in (0 : ℝ)..1, (G (s, t) + h (s, t)) =
      timePairing K' t (f₀ t) + ∫ s in (0 : ℝ)..1, h (s, t) := fun t =>
    intervalIntegral.integral_add
      ((hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      ((hh.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  simp only [hsplit] at hzero
  have hi : Continuous fun t => timePairing K' t (f₀ t) :=
    (continuous_timePairing hK').comp (continuous_id.prodMk f₀.continuous)
  have hi' : Continuous fun t => ∫ s in (0 : ℝ)..1, h (s, t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s => h (s, t)) (hh.comp continuous_swap) 0 1
  rw [intervalIntegral.integral_add (hi.intervalIntegrable _ _) (hi'.intervalIntegrable _ _)]
    at hzero
  linarith

/-- The difference of the integrated pairings of two paths of cross-sections is the integral
over the strip of the difference of the values. -/
theorem integral_timePairing_sub (hK : Continuous K) {a b : ℝ} (hab : a ≤ b)
    (hsupp : ∀ (p : ℝ × ℝ) z, p.2 ∉ Icc a b → K (p, z) = 0) (γ γ' : C(ℝ, C(I, X))) :
    (∫ t in a..b, timePairing K t (γ t)) - ∫ t in a..b, timePairing K t (γ' t) =
      ∫ p in strip, (K (p, γ p.2 (projIcc 0 1 zero_le_one p.1)) -
        K (p, γ' p.2 (projIcc 0 1 zero_le_one p.1))) := by
  have hpair : ∀ c : C(ℝ, C(I, X)),
      Continuous fun p : ℝ × ℝ => K (p, c p.2 (projIcc 0 1 zero_le_one p.1)) := fun c =>
    hK.comp (continuous_id.prodMk ((c.continuous.comp continuous_snd).eval
      ((continuous_projIcc (h := zero_le_one)).comp continuous_fst)))
  have hsl : ∀ c : C(ℝ, C(I, X)), Continuous fun t => timePairing K t (c t) := fun c =>
    (continuous_timePairing hK).comp (continuous_id.prodMk c.continuous)
  rw [setIntegral_strip_eq
      (H := fun p => K (p, γ p.2 (projIcc 0 1 zero_le_one p.1)) -
        K (p, γ' p.2 (projIcc 0 1 zero_le_one p.1))) ((hpair γ).sub (hpair γ')) hab
      fun p hp => by rw [hsupp p _ hp, hsupp p _ hp, sub_zero],
    ← intervalIntegral.integral_sub ((hsl γ).intervalIntegrable _ _)
      ((hsl γ').intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact (intervalIntegral.integral_sub
    (((hpair γ).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    (((hpair γ').comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm

end TimePairing

variable {X : Type*} [MetricSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {A : Type*} [TopologicalSpace A] {W : Set ((ℝ × ℝ) × X)}
  {Ψ : (ℝ × ℝ) × X → V} {f : ℝ × ℝ → X} {p₀ : ℝ × ℝ} {U : A → I → ℝ → X}

/-- **The centre of a chart.**  At an interior point where the velocity of the disc in the chart
is not zero there are a weight in a compact window, positive on the velocity, and a function that
is a centre functional for the disc in either position and that near the disc is the weight on
the difference of the coordinates. -/
theorem exists_chartCentre (hW : IsOpen W)
    (hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ Ψ W)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f (Ioo (0 : ℝ) 1 ×ˢ univ))
    (hfc : Continuous fun q : ℝ × I => f (q.2, q.1))
    (hfW : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → (p, f p) ∈ W)
    (hp₀ : p₀.1 ∈ Ioo (0 : ℝ) 1) (hk : chartVelocity Ψ f p₀ ≠ 0)
    (hU : Continuous fun q : (A × ℝ) × I => U q.1.1 q.2 q.1.2) :
    ∃ (ψ : ℝ × ℝ → V →L[ℝ] ℝ) (R ε : ℝ) (Φc : A → ℝ → ℝ), 0 < ε ∧ Continuous ψ ∧
      (∀ p ∉ Ioo (0 : ℝ) 1 ×ˢ Icc (-R) R, ψ p = 0) ∧
      Integrable ψ (volume.restrict strip) ∧
      0 < ∫ p in strip, ψ p (chartVelocity Ψ f p) ∧
      (∀ f₂ : I → ℝ → X, IsCentre U (fun s t => f (s, t)) f₂ (fun a _ => a) Φc) ∧
      (∀ f₁ : I → ℝ → X, IsCentre U f₁ (fun s t => f (s, t)) (fun _ b => b) Φc) ∧
      ∀ (u : A) (r : ℝ) (g : ℝ × ℝ → X), (∀ (s : I) t, g (s, t) = U u s (t + r)) →
        (∀ (s : I) t, |t| ≤ R → dist (g (s, t)) (f (s, t)) < ε) →
          Φc u r = ∫ p in strip, ψ p (Ψ (p, g p) - Ψ (p, f p)) := by
  obtain ⟨lam, -, hlam⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.2 hk)
  set z₀ := f p₀
  set k : ℝ × ℝ → V := chartVelocity Ψ f
  have hS : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hp₀S : p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hp₀, mem_univ _⟩
  have hkc := continuousOn_chartVelocity hW hΨ hf hfW
  -- a box around the point and a ball around its image
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (((isOpen_univ (X := ℝ × ℝ)).prod
      (isOpen_extChartAt_source z₀ : IsOpen (extChartAt 𝓘(ℝ, E) z₀).source) |>.inter hW).mem_nhds
      (show (p₀, z₀) ∈ _ from ⟨⟨mem_univ _, mem_extChartAt_source z₀⟩, hfW p₀ hp₀⟩))
  rw [← closedBall_prod_same] at hρsub
  set r₁ := ρ / 2
  have hr₁ : 0 < r₁ := half_pos hρ
  obtain ⟨δ, hδ, hδsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem (hS.mem_nhds hp₀S) (closedBall_mem_nhds p₀ hρ))
      (inter_mem ((hf.continuousOn.continuousAt (hS.mem_nhds hp₀S)).preimage_mem_nhds
          (ball_mem_nhds z₀ (half_pos hr₁)))
        ((lam.continuous.continuousAt.comp
            (hkc.continuousAt (hS.mem_nhds hp₀S))).preimage_mem_nhds
          (Ioi_mem_nhds (show (0 : ℝ) < lam (k p₀) by
            rw [show lam (k p₀) = ‖k p₀‖ from hlam]; exact norm_pos_iff.2 hk)))))
  set B := closedBall p₀ δ
  let w : ContDiffBump p₀ := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hwB : ∀ p ∉ B, w p = 0 := fun p hp => w.zero_of_le_dist (le_of_lt (not_le.1 hp))
  set χ : X → ℝ := fun z => max 0 (min 1 (2 - dist z z₀ / r₁))
  have hχ : Continuous χ := by fun_prop
  have hχZ : ∀ z ∉ closedBall z₀ ρ, χ z = 0 := fun z hz => by
    refine max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 ((le_div_iff₀ hr₁).2 ?_)))
    linarith [not_le.1 (mem_closedBall.not.1 hz), show r₁ = ρ / 2 from rfl]
  have hχ1 : ∀ z, dist z z₀ ≤ r₁ → χ z = 1 := fun z hz => by
    have : 1 ≤ 2 - dist z z₀ / r₁ := by linarith [(div_le_one hr₁).2 hz]
    rw [show χ z = max 0 (min 1 (2 - dist z z₀ / r₁)) from rfl, min_eq_left this,
      max_eq_right zero_le_one]
  obtain ⟨hHc, hHd, hH'c⟩ := continuous_cutoff_pairing (G := fun q => lam (Ψ q)) (w := w) hW
    (lam.contDiff.contMDiff.comp_contMDiffOn hΨ) w.contDiff hχ isClosed_closedBall
    isClosed_closedBall hwB hχZ
    (fun q hq => (hρsub ⟨(hδsub hq.1).1.2, hq.2⟩).2) (z₀ := z₀)
    fun z hz => (hρsub (mk_mem_prod (mem_closedBall_self hρ.le) hz)).1.2
  set H : (ℝ × ℝ) × X → ℝ := fun q => χ q.2 * (w q.1 * lam (Ψ q))
  set H' : (ℝ × ℝ) × X → ℝ := fun q => deriv
    (fun t => χ q.2 * (w (q.1.1, t) * lam (Ψ ((q.1.1, t), q.2)))) q.1.2
  set a := p₀.2 - δ
  set b := p₀.2 + δ
  have hab : a ≤ b := by linarith
  have hBd : ∀ {p : ℝ × ℝ}, p ∈ B → |p.2 - p₀.2| ≤ δ := fun hp => by
    have := mem_closedBall.1 hp
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at this
    exact this.2
  have hwt : ∀ {p : ℝ × ℝ}, p.2 ∉ Icc a b → w p = 0 := fun {p} hp => hwB p fun hpB => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hBd hpB)
    exact hp ⟨by linarith [show a = p₀.2 - δ from rfl], by linarith [show b = p₀.2 + δ from rfl]⟩
  have hsuppH : ∀ (p : ℝ × ℝ) z, p.2 ∉ Icc a b → H (p, z) = 0 := fun p z hp => by
    simp [H, hwt hp]
  have hsupp : ∀ t ∉ Icc a b, ∀ γ, timePairing H t γ = 0 := fun t ht γ => by
    simp [timePairing, hsuppH (_, t) _ ht]
  set f₀ : C(ℝ, C(I, X)) := ContinuousMap.curry ⟨_, hfc⟩
  have hf₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, f₀ t (projIcc 0 1 zero_le_one s) = f (s, t) :=
    fun s hs t => by rw [projIcc_of_mem _ hs]; rfl
  have hB : ∀ {p : ℝ × ℝ}, p ∈ B → p.1 ∈ Ioo (0 : ℝ) 1 ∧ dist (f p) z₀ < r₁ / 2 ∧
      0 < lam (k p) := fun hp => ⟨(hδsub hp).1.1.1, (hδsub hp).2.1, (hδsub hp).2.2⟩
  -- the weighted velocity
  set q₀ : ℝ × ℝ → ℝ := fun p => w p * lam (k p)
  have hq₀c : Continuous q₀ := continuous_of_tsupport fun p hp => by
    have hpB : p ∈ B := w.tsupport_eq.subset (tsupport_mul_subset_left hp)
    exact w.continuous.continuousAt.mul (lam.continuous.continuousAt.comp
      (hkc.continuousAt (hS.mem_nhds ⟨(hB hpB).1, mem_univ _⟩)))
  have hq₀0 : ∀ p, 0 ≤ q₀ p := fun p => by
    by_cases hp : p ∈ B
    · exact mul_nonneg w.nonneg (hB hp).2.2.le
    · simp [q₀, hwB p hp]
  have hpos : 0 < ∫ t in a..b, ∫ s in (0 : ℝ)..1, q₀ (s, t) := by
    have hinner : Continuous fun t => ∫ s in (0 : ℝ)..1, q₀ (s, t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun t s => q₀ (s, t)) (hq₀c.comp continuous_swap) 0 1
    refine intervalIntegral.integral_pos (by linarith) hinner.continuousOn
      (fun t _ => intervalIntegral.integral_nonneg zero_le_one fun s _ => hq₀0 _)
      ⟨p₀.2, ⟨by linarith, by linarith⟩, ?_⟩
    exact intervalIntegral.integral_pos one_pos
      (hq₀c.comp (continuous_id.prodMk continuous_const)).continuousOn (fun s _ => hq₀0 _)
      ⟨p₀.1, Ioo_subset_Icc_self hp₀, mul_pos
        (w.pos_of_mem_ball (mem_ball_self hδ)) (hB (mem_closedBall_self hδ.le)).2.2⟩
  -- along the piece the derivative in time is the paired derivative plus the weighted velocity
  have hdiag : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, HasDerivAt
      (fun τ => H ((s, τ), f₀ τ (projIcc 0 1 zero_le_one s)))
      (H' ((s, t), f₀ t (projIcc 0 1 zero_le_one s)) + q₀ (s, t)) t := by
    intro s hs t
    simp only [hf₀ s hs]
    by_cases hp : (s, t) ∈ B
    · obtain ⟨hsI, hdist, -⟩ := hB hp
      refine hasDerivAt_cutoff_along hW hΨ hf ((w.contDiff (n := 1)).differentiable one_ne_zero)
        lam hsI (hfW (s, t) hsI) ?_
      have hc : Continuous fun τ => f (s, τ) :=
        hfc.comp (continuous_id.prodMk (continuous_const (y := (⟨s, hs⟩ : I))))
      filter_upwards [hc.continuousAt.preimage_mem_nhds
        (ball_mem_nhds (f (s, t)) (half_pos hr₁))] with τ hτ
      rw [mem_preimage, mem_ball] at hτ
      exact hχ1 _ ((dist_triangle _ (f (s, t)) _).trans (by linarith))
    · have hev : ∀ᶠ τ in 𝓝 t, w (s, τ) = 0 :=
        mem_of_superset ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (x := t) (isClosed_closedBall.isOpen_compl.mem_nhds hp)) fun τ hτ => hwB (s, τ) hτ
      have h1 : H' ((s, t), f (s, t)) = 0 := by
        show deriv _ t = 0
        rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
          (hev.mono fun τ hτ => by simp [hτ]), deriv_const]
      rw [h1, show q₀ (s, t) = 0 by simp [q₀, hwB _ hp], add_zero]
      exact (hasDerivAt_const t 0).congr_of_eventuallyEq (hev.mono fun τ hτ => by simp [H, hτ])
  have hne : ∫ t in a..b, timePairing H' t (f₀ t) ≠ 0 := by
    refine integral_timePairing_ne_zero hH'c hq₀c hdiag (fun s _ t ht => ?_) hpos
    have hdist : δ ≤ dist t p₀.2 := by
      rcases ht with rfl | rfl <;> simp [a, b, abs_of_pos hδ]
    simp [H, w.zero_of_le_dist (x := (s, t)) (hdist.trans (le_max_right _ _))]
  have hd := hasDerivAt_timePairing hHc hH'c fun q => (hHd q).hasDerivAt
  -- the centre
  refine ⟨fun p => w p • lam, |p₀.2| + δ, r₁ / 2,
    fun u r => (∫ t in a..b, timePairing H t (GLUA.sliceMap U hU (u, t + r))) -
      ∫ t in a..b, timePairing H t (f₀ t),
    half_pos hr₁, w.continuous.smul continuous_const, fun p hp => ?_, ?_, ?_, fun f₂ => ?_,
    fun f₁ => ?_, fun u r g hg hclose => ?_⟩
  · show w p • lam = 0
    rw [hwB p fun h => hp ⟨(hB h).1, abs_le.1 ?_⟩, zero_smul]
    linarith [hBd h, abs_sub_abs_le_abs_sub p.2 p₀.2]
  · exact ((w.continuous.smul continuous_const).integrable_of_hasCompactSupport
      (w.hasCompactSupport.smul_right)).restrict
  · rw [show (fun p => (w p • lam) (chartVelocity Ψ f p)) = q₀ from rfl,
      setIntegral_strip_eq hq₀c hab fun p hp => by simp [q₀, hwt hp]]
    exact hpos
  · exact GLUA.isCentre_fst hU hfc hab hsupp isOpen_univ (fun _ _ => mem_univ _) (fun q _ => hd q)
      (continuous_timePairing hHc) (continuous_timePairing hH'c).continuousOn hne
  · exact GLUA.isCentre_snd hU hfc hab hsupp isOpen_univ (fun _ _ => mem_univ _) (fun q _ => hd q)
      (continuous_timePairing hHc) (continuous_timePairing hH'c).continuousOn hne
  -- near the disc
  set γ : C(ℝ, C(I, X)) :=
    ⟨fun t => GLUA.sliceMap U hU (u, t + r), (GLUA.sliceMap U hU).continuous.comp
      (continuous_const.prodMk (continuous_id.add continuous_const))⟩
  show (∫ t in a..b, timePairing H t (γ t)) - ∫ t in a..b, timePairing H t (f₀ t) = _
  rw [integral_timePairing_sub hHc hab hsuppH]
  refine setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ) fun p hp => ?_
  have hγ : γ p.2 (projIcc 0 1 zero_le_one p.1) = g p := by
    rw [projIcc_of_mem _ hp.1]
    exact (hg ⟨p.1, hp.1⟩ p.2).symm
  simp only [hγ, hf₀ p.1 hp.1, Prod.mk.eta, smul_apply, smul_eq_mul, map_sub, H]
  by_cases hpB : p ∈ B
  · have hpR : |p.2| ≤ |p₀.2| + δ := by linarith [hBd hpB, abs_sub_abs_le_abs_sub p.2 p₀.2]
    have h1 := hclose ⟨p.1, hp.1⟩ p.2 hpR
    rw [Prod.mk.eta] at h1
    have h2 := (hB hpB).2.1
    rw [hχ1 (f p) (by linarith), hχ1 (g p) ((dist_triangle _ (f p) _).trans (by linarith))]
    ring
  · simp [hwB p hpB]

section Spliced

variable {S : Type*} [MeasurableSpace S] {μ : Measure (S × ℝ)} {p : ENNReal} [Fact (1 ≤ p)]
  {hμ : GLUA.IsTimeInvariant μ} {Wj : Submodule ℝ (Lp (V × V × V) p μ)} {K : ℝ}
  {hWj : GLUA.IsJetSpace Wj hμ K} {P₁ P₂ : GLUA.Piece hWj} {T R : ℝ}

/-- Moved back to the first piece, the spliced section is its zero on a window away from the
splice. -/
theorem ae_val_shift_splicedSection_left (hR : R ≤ T - 2) :
    ∀ᵐ q ∂μ, |q.2| ≤ R → hWj.jets.val (hWj.shift (-T) (GLUA.splicedSection P₁ P₂ T)) q =
      hWj.jets.val P₁.sol q := by
  filter_upwards [hWj.coeFn_jets (hWj.shift (-T) (GLUA.splicedSection P₁ P₂ T)),
    hWj.coeFn_jets P₁.sol,
    GLUA.coeFn_translation (hμ := hμ) (-T)
      (GLUA.splicedSection P₁ P₂ T : Lp (V × V × V) p μ),
    (hμ (-T)).quasiMeasurePreserving.ae (GLUA.coeFn_splicedSection P₁ P₂ T)]
    with q h₁ h₂ h₃ h₄ hq
  rw [h₁.1, h₂.1, hWj.coe_shift, h₃, h₄]
  have hq' := abs_le.1 hq
  simp only [GLUA.timeShift]
  rw [GLUA.cutField_apply, GLUA.cutField_apply, Prod.fst_add]
  have hl : GLUA.leftCutoff (q.2 + -T) = 1 := by
    rw [GLUA.leftCutoff, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  simp only [hl, GLUA.rightCutoff_eq_zero (show q.2 + -T ≤ 1 by linarith), one_smul, zero_smul,
    add_zero, neg_add_cancel_right]

/-- Moved back to the second piece, the spliced section is its zero on a window away from the
splice. -/
theorem ae_val_shift_splicedSection_right (hR : R ≤ T - 2) :
    ∀ᵐ q ∂μ, |q.2| ≤ R → hWj.jets.val (hWj.shift T (GLUA.splicedSection P₁ P₂ T)) q =
      hWj.jets.val P₂.sol q := by
  filter_upwards [hWj.coeFn_jets (hWj.shift T (GLUA.splicedSection P₁ P₂ T)),
    hWj.coeFn_jets P₂.sol,
    GLUA.coeFn_translation (hμ := hμ) T (GLUA.splicedSection P₁ P₂ T : Lp (V × V × V) p μ),
    (hμ T).quasiMeasurePreserving.ae (GLUA.coeFn_splicedSection P₁ P₂ T)]
    with q h₁ h₂ h₃ h₄ hq
  rw [h₁.1, h₂.1, hWj.coe_shift, h₃, h₄]
  have hq' := abs_le.1 hq
  simp only [GLUA.timeShift]
  rw [GLUA.cutField_apply, GLUA.cutField_apply, Prod.fst_add]
  have hr : GLUA.rightCutoff (q.2 + T) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp only [hr, GLUA.leftCutoff_eq_zero (show -1 ≤ q.2 + T by linarith), one_smul, zero_smul,
    zero_add, add_neg_cancel_right]

end Spliced

end FloerAnalysis.GLUB
