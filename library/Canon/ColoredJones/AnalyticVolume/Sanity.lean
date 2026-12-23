/-
Tests of the analytic volume.
-/
import Canon.ColoredJones.AnalyticVolume
import Canon.Knot.GeometricCurve.Sanity
import Canon.Lemmas.FurtherNotions.CuspShape
import Canon.Lemmas.FurtherNotions.FigureEightVolume
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The analytic volume near the complete structure

On a small sheet of a geometric component around the complete structure the form `v du` has one
primitive that vanishes there, so `Vol_a` and `CS_a` exist and are unique.  The difference
`Vol_a - 2 Re u Im v` of volumes has a strict local maximum at the complete structure.  For the
figure-eight knot it is the volume of two ideal tetrahedra less that of two regular ones.
-/

noncomputable section

open Filter Set Metric TopologicalRecursion
open scoped Topology Manifold ContDiff Real MatrixGroups

namespace ColoredJones.AnalyticVolumeSanity

open FurtherNotions.DeterminationPotential FurtherNotions.CuspShape

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {x ℓ : X → ℂ}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {c : X}

variable [RiemannSurface X]

/-- **Existence.** A geometric curve has an analytic volume near the complete structure if `u` is a
coordinate there and the shape of the cusp is in the upper half-plane. -/
theorem exists_isAnalyticVolume (h : Knot.IsGeometricCurve K x ℓ c) (hc : c ∈ logRegularSet x)
    (hτ : 0 < (dlog ℓ c / (dlog x c / 2)).im) :
    ∃ (D : Determination x ℓ) (V S : X → ℝ), 2 * π * Complex.I ∈ D.range ∧
      D.point (2 * π * Complex.I) = c ∧ D.IsAnalyticVolume K c V S := by
  have hℓ := longitude_eq h
  have hℓ0 : ℓ c ≠ 0 := by simp [hℓ]
  obtain ⟨D, W, -, hu, hpt, hv, hW, hd⟩ := exists_determination (u := 2 * π * Complex.I)
    (v := π * Complex.I) hc (analyticAt_longitude h hℓ0) hℓ0
    (by rw [Complex.exp_two_pi_mul_I, h.map_point]) (by rw [Complex.exp_pi_mul_I, hℓ]) univ_mem
  refine ⟨D, fun q => (-Complex.I * W q).re, fun q => (-Complex.I * W q).im, hu, hpt, h,
    hpt ▸ (D.point_mem _ hu).1, hv, hτ, by simp [hW], by simp [hW], fun p hp => ?_⟩
  refine (((hd p hp).div_const 2).congr_of_eventuallyEq (.of_forall fun z => ?_)).congr_deriv
    (by ring)
  have e := Complex.re_add_im (-Complex.I * W ((chartAt ℂ p).symm z))
  simp only [Function.comp_apply]
  linear_combination (Complex.I / 2) * e - (W ((chartAt ℂ p).symm z) / 2) * Complex.I_mul_I

variable {D : Determination x ℓ} {V S : X → ℝ}

/-- **Uniqueness.** The two functions are determined on the sheet. -/
theorem eqOn {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {V' S' : X → ℝ}
    (h : D.IsAnalyticVolume K c V S) (h' : D.IsAnalyticVolume K' c V' S') :
    EqOn V V' D.sheet ∧ EqOn S S' D.sheet := by
  set d : X → ℂ := fun q => (V q - V' q : ℝ) + Complex.I * (S q - S' q : ℝ)
  have hd : ∀ p ∈ D.sheet, HasDerivAt (d ∘ (chartAt ℂ p).symm) 0 (chartAt ℂ p p) := fun p hp => by
    have h1 := ((h.hasDerivAt p hp).sub (h'.hasDerivAt p hp)).const_mul (-2 * Complex.I)
    rw [sub_self, mul_zero] at h1
    refine h1.congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp only [d, Function.comp_apply, Pi.sub_apply]
    push_cast
    linear_combination (V ((chartAt ℂ p).symm z) - V' ((chartAt ℂ p).symm z) + Complex.I *
      (S ((chartAt ℂ p).symm z) - S' ((chartAt ℂ p).symm z)) : ℂ) * Complex.I_mul_I
  have hloc : ∀ p ∈ D.sheet, ∀ᶠ q in 𝓝[D.sheet] p, d p = d q := fun p hp => by
    set φ := chartAt ℂ p
    have hp' : φ.symm (φ p) = p := φ.left_inv (mem_chart_source ℂ p)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (φ.isOpen_inter_preimage_symm D.isOpen_sheet) (φ p)
      ⟨mem_chart_target ℂ p, by rwa [mem_preimage, hp']⟩
    have hz : ∀ z ∈ ball (φ p) r, HasDerivAt (d ∘ φ.symm) 0 z := fun z hz => by
      set q := φ.symm z
      have hqs : q ∈ φ.source := φ.map_target (hball hz).1
      have hφq : φ q = z := φ.right_inv (hball hz).1
      have h1 : HasDerivAt (d ∘ (chartAt ℂ q).symm) 0 ((chartAt ℂ q ∘ φ.symm) z) :=
        hd q (hball hz).2
      have h2 := analyticAt_chartAt_comp_symm (p := q) (q := p) (mem_chart_source ℂ q) hqs
      have h3 := h1.comp z (hφq ▸ h2.differentiableAt.hasDerivAt)
      rw [zero_mul] at h3
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [(φ.continuousAt_symm (hball hz).1).eventually
        ((chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q))] with w hw
      simp [(chartAt ℂ q).left_inv hw]
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [(φ.continuousAt (mem_chart_source ℂ p)).preimage_mem_nhds (ball_mem_nhds _ hr),
      φ.open_source.mem_nhds (mem_chart_source ℂ p)] with q hq hqs
    have h4 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (φ p) r).isPreconnected
      (fun z hz' => (hz z hz').differentiableAt.differentiableWithinAt)
      (fun z hz' => (hz z hz').deriv) (mem_ball_self hr) hq
    simpa [hp', φ.left_inv hqs] using h4
  have hc : ∀ p ∈ D.sheet, d p = 0 := fun p hp => by
    have h1 := D.isSimplyConnected_sheet.isPathConnected.isConnected.isPreconnected.induction₂
      (fun p q => d p = d q) hloc (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hp
      h.mem_sheet
    rw [h1]
    simp [d, h.volume_eq, h'.volume_eq, h.chernSimons_eq, h'.chernSimons_eq]
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · simpa [d, sub_eq_zero] using congrArg Complex.re (hc p hp)
  · simpa [d, sub_eq_zero] using congrArg Complex.im (hc p hp)

/-- **The integral of `v du`.** Along a path in the sheet from the complete structure the integral
`Φ = ∫ v du` is `(i/2) (Vol_a + i CS_a)`. -/
theorem integral_eq (h : D.IsAnalyticVolume K c V S) {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (h0 : γ 0 = c) (hs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D.sheet) :
    ∫ t in (0 : ℝ)..1, D.logL (γ t) * (deriv (x ∘ γ) t / (2 * x (γ t))) =
      Complex.I / 2 * (V (γ 1) + Complex.I * S (γ 1)) := by
  set T := γ ⁻¹' D.sheet
  have hT : IsOpen T := D.isOpen_sheet.preimage hγ.continuous
  have hγt : ∀ t, ContDiffAt ℝ 1 (chartAt ℂ (γ t) ∘ γ) t := fun t =>
    ((contMDiffAt_iff_target.1 (hγ t)).2).contDiffAt
  have hback : ∀ t, ∀ᶠ s in 𝓝 t, (chartAt ℂ (γ t)).symm (chartAt ℂ (γ t) (γ s)) = γ s := fun t => by
    filter_upwards [hγ.continuous.continuousAt.eventually
      ((chartAt ℂ (γ t)).open_source.mem_nhds (mem_chart_source ℂ (γ t)))] with s hs
    exact (chartAt ℂ (γ t)).left_inv hs
  have hx : ContDiffOn ℝ 1 (x ∘ γ) T := fun t ht => by
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : AnalyticAt ℂ (x ∘ (chartAt ℂ (γ t)).symm) (chartAt ℂ (γ t) (γ t)) :=
      (D.sheet_regular ht).1
    refine (ContDiffAt.comp t (h1.contDiffAt.restrict_scalars ℝ) (hγt t)).congr_of_eventuallyEq ?_
    filter_upwards [hback t] with s hs
    simp [hs]
  have hx0 : ∀ t ∈ T, x (γ t) ≠ 0 := fun t ht => (D.sheet_regular ht).2.1
  have hsub : uIcc (0 : ℝ) 1 ⊆ T := by rw [uIcc_of_le zero_le_one]; exact hs
  have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun s => Complex.I / 2 * (V (γ s) + Complex.I * S (γ s)))
      (D.logL (γ t) * (deriv (x ∘ γ) t / (2 * x (γ t)))) t := fun t ht => by
    have ht := hsub ht
    have h1 := (hγt t).differentiableAt one_ne_zero |>.hasDerivAt
    have h2 : HasDerivAt (x ∘ (chartAt ℂ (γ t)).symm)
        (deriv (x ∘ (chartAt ℂ (γ t)).symm) (chartAt ℂ (γ t) (γ t))) ((chartAt ℂ (γ t) ∘ γ) t) :=
      (D.sheet_regular ht).1.differentiableAt.hasDerivAt
    have h3 : deriv (x ∘ γ) t = deriv (x ∘ (chartAt ℂ (γ t)).symm) (chartAt ℂ (γ t) (γ t)) *
        deriv (chartAt ℂ (γ t) ∘ γ) t := by
      refine ((h2.comp t h1).congr_of_eventuallyEq ?_).deriv
      filter_upwards [hback t] with s hs
      simp [hs]
    have h4 := HasDerivAt.comp t
      (h.hasDerivAt (γ t) ht : HasDerivAt _ _ ((chartAt ℂ (γ t) ∘ γ) t)) h1
    have h5 : dlog x (γ t) =
        deriv (x ∘ (chartAt ℂ (γ t)).symm) (chartAt ℂ (γ t) (γ t)) / x (γ t) := by
      have : (x ∘ (chartAt ℂ (γ t)).symm) (chartAt ℂ (γ t) (γ t)) = x (γ t) := by simp
      rw [← this]
      rfl
    refine (h4.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hback t] with s hs
      simp [hs]
    · rw [h3, h5]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
  · simp [h0, h.volume_eq, h.chernSimons_eq]
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.mono ?_ hsub)
    exact (D.continuousOn_logL.comp hγ.continuous.continuousOn fun t ht => ht).mul
      ((hx.continuousOn_deriv_of_isOpen hT le_rfl).div (hx.continuousOn.const_mul _)
        fun t ht => mul_ne_zero two_ne_zero (hx0 t ht))

/-- At the complete structure `d (Vol_a + i CS_a) = 2π du`, as `v = iπ`. -/
theorem hasDerivAt_complete (h : D.IsAnalyticVolume K c V S) :
    HasDerivAt (fun z => (V ((chartAt ℂ c).symm z) + Complex.I * S ((chartAt ℂ c).symm z) : ℂ))
      (2 * π * (dlog x c / 2)) (chartAt ℂ c c) := by
  have h1 := (h.hasDerivAt c h.mem_sheet).const_mul (-2 * Complex.I)
  refine (h1.congr_of_eventuallyEq (.of_forall fun z => ?_)).congr_deriv ?_
  · linear_combination (V ((chartAt ℂ c).symm z) + Complex.I * S ((chartAt ℂ c).symm z) : ℂ) *
      Complex.I_mul_I
  · rw [h.logL_eq]
    linear_combination (-(π : ℂ) * dlog x c) * Complex.I_mul_I

/-- **The hyperbolic volume.** The volume of a deformed structure less that of the complete one is
`Vol_a - 2 Re u Im v`.  The complete structure is a critical point of this function. -/
theorem volume_critical (h : D.IsAnalyticVolume K c V S) :
    HasFDerivAt (𝕜 := ℝ) (fun z => V ((chartAt ℂ c).symm z) -
      Real.log ‖x ((chartAt ℂ c).symm z)‖ * (D.logL ((chartAt ℂ c).symm z)).im) 0
      (chartAt ℂ c c) := by
  have hℓ : ℓ c ≠ 0 := D.exp_logL c h.mem_sheet ▸ Complex.exp_ne_zero _
  have h1 := Complex.reCLM.hasFDerivAt.comp _
    ((hasDerivAt_complete h).hasFDerivAt.restrictScalars ℝ)
  have h2 := hasFDerivAt_log_mul_im D h.mem_sheet h.isGeometricCurve.map_point
    (analyticAt_longitude h.isGeometricCurve hℓ)
  refine ((h1.sub h2).congr_of_eventuallyEq (.of_forall fun z => ?_)).congr_fderiv ?_
  · simp
  · ext w
    simp [h.logL_eq]
    ring

/-- Near the complete structure `log x` is a coordinate.  In it `i (Vol_a + i CS_a)` is a primitive
of `v`. -/
theorem exists_coordinate (h : D.IsAnalyticVolume K c V S) :
    ∃ σ : ℂ → X, σ 0 = c ∧ (∀ᶠ q in 𝓝 c, σ (Complex.log (x q)) = q) ∧ ContinuousAt σ 0 ∧
      ∀ᶠ ζ in 𝓝 0, (x (σ ζ) = Complex.exp ζ ∧ σ ζ ∈ D.sheet) ∧
        HasDerivAt (fun ζ => Complex.I * (V (σ ζ) + Complex.I * S (σ ζ))) (D.logL (σ ζ)) ζ ∧
          HasDerivAt (D.logL ∘ σ) (dlog ℓ (σ ζ) / dlog x (σ ζ)) ζ := by
  obtain ⟨σ, hσ0, hσ, hinv, hζ⟩ := FurtherNotions.LogCoordinate.exists_coordinate
    (D.sheet_regular h.mem_sheet) h.isGeometricCurve.map_point
  refine ⟨σ, hσ0, hinv, hσ, ?_⟩
  filter_upwards [hζ, hσ.eventually (D.isOpen_sheet.mem_nhds (hσ0.symm ▸ h.mem_sheet))]
    with ζ ⟨h1, h2⟩ h3
  obtain ⟨-, h0, hd⟩ := D.sheet_regular h3
  have hne : dlog x (σ ζ) ≠ 0 := div_ne_zero hd (by simpa using h0)
  have hℓ : ℓ (σ ζ) ≠ 0 := D.exp_logL _ h3 ▸ Complex.exp_ne_zero _
  refine ⟨⟨h1, h3⟩, ?_, h2 _ _ (hasDerivAt_log D.isOpen_sheet D.continuousOn_logL D.exp_logL h3
    (analyticAt_longitude h.isGeometricCurve hℓ))⟩
  have h4 := h2 (fun q => Complex.I * (V q + Complex.I * S q)) (D.logL (σ ζ) * dlog x (σ ζ))
    ((((h.hasDerivAt _ h3).const_mul 2).congr_of_eventuallyEq (.of_forall fun z => by
      simp only [Function.comp_apply]
      ring)).congr_deriv (by ring))
  rwa [mul_div_cancel_right₀ _ hne] at h4

/-- **The largest volume.** Near the complete structure the volume `Vol_a - 2 Re u Im v` is less
than there. -/
theorem volume_lt (h : D.IsAnalyticVolume K c V S) :
    ∀ᶠ q in 𝓝[≠] c, V q - Real.log ‖x q‖ * (D.logL q).im < 0 := by
  have hs := D.isOpen_sheet.mem_nhds h.mem_sheet
  have h1 := FurtherNotions.LogCoordinate.eventually_im_sub_lt (L' := dlog ℓ)
    (W := fun q => Complex.I * (V q + Complex.I * S q)) (D.sheet_regular h.mem_sheet)
    h.isGeometricCurve.map_point (by
      filter_upwards [hs] with q hq
      exact (((h.hasDerivAt q hq).const_mul 2).congr_of_eventuallyEq (.of_forall fun z => by
        simp only [Function.comp_apply]
        ring)).congr_deriv (by ring)) (by
      filter_upwards [hs] with q hq
      exact hasDerivAt_log D.isOpen_sheet D.continuousOn_logL D.exp_logL hq
        (analyticAt_longitude h.isGeometricCurve (D.exp_logL q hq ▸ Complex.exp_ne_zero _)))
    (by simp [h.logL_eq]) (by
      have h2 := h.cuspShape_pos
      rw [div_div_eq_mul_div, mul_div_right_comm] at h2
      simpa using h2)
  simpa [h.volume_eq, h.chernSimons_eq] using h1

/-- **The shape of the cusp.** At the complete structure meridian and longitude act by translations
`z ↦ z + a` and `z ↦ z + b` with `Im (b / a) > 0`. -/
theorem exists_translations_im_pos (h : D.IsAnalyticVolume K c V S) :
    ∃ (y : K.complement) (μ l : FundamentalGroup K.complement y)
      (ρ : FundamentalGroup K.complement y →* SL(2, ℂ)) (a b : ℂ), Knot.IsPeripheralPair K μ l ∧
        FockGoncharov.IsDiscreteFaithful
          ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp ρ) ∧
        (ρ μ : Matrix (Fin 2) (Fin 2) ℂ) = -!![1, a; 0, 1] ∧
        (ρ l : Matrix (Fin 2) (Fin 2) ℂ) = -!![1, b; 0, 1] ∧ 0 < (b / a).im := by
  obtain ⟨y, μ, l, ρ, a, b, h1, h2, h3, h4, -, h5⟩ :=
    exists_translations h.isGeometricCurve (D.sheet_regular h.mem_sheet)
  exact ⟨y, μ, l, ρ, a, b, h1, h2, h3, h4, h5 ▸ h.cuspShape_pos⟩

/-- The analytic volume is not constant, although the volume is critical at `c`. -/
theorem not_isAnalyticVolume_const (a : ℝ) : ¬D.IsAnalyticVolume K c (fun _ => a) S := fun h => by
  have h1 := Complex.reCLM.hasFDerivAt.comp _
    ((hasDerivAt_complete h).hasFDerivAt.restrictScalars ℝ)
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun _ : ℂ => a) 0 (chartAt ℂ c c) := hasFDerivAt_const _ _
  have h3 := congrArg (fun f : ℂ →L[ℝ] ℝ => f (dlog x c)⁻¹)
    (h2.unique (h1.congr_of_eventuallyEq (.of_forall fun z => by simp)))
  obtain ⟨-, h0, hd⟩ := D.sheet_regular h.mem_sheet
  have hne : dlog x c ≠ 0 := div_ne_zero hd (by simpa using h0)
  have e : (dlog x c)⁻¹ * (2 * π * (dlog x c / 2)) = (π : ℂ) := by field_simp
  exact Real.pi_ne_zero (by simpa [e] using h3.symm)

open Published2.IdealTetrahedron (blochWigner) in
/-- **The volume of the figure-eight knot.** Near the complete structure the complement is glued
from two ideal tetrahedra, of shapes `z` and `w`, and `Vol_a - 2 Re u Im v` is their volume less
that of two regular ones. -/
theorem volume_figureEight (h : D.IsAnalyticVolume Knot.figureEight.toSphere c V S) :
    ∀ᶠ q in 𝓝 c, ∃ z w : ℂ, (0 < z.im ∧ 0 < w.im ∧ z * (1 - z) * (w * (1 - w)) = 1) ∧
      w * (1 - z) = x q ∧ -(z * (1 - z)) = ℓ q ∧ V q - Real.log ‖x q‖ * (D.logL q).im =
        blochWigner z + blochWigner w - 2 * blochWigner ((1 + √3 * Complex.I) / 2) := by
  obtain ⟨σ, hσ0, hinv, hσ, hζ⟩ := exists_coordinate h
  have hL := hζ.self_of_nhds.2.2
  rw [hσ0] at hL
  have h1 := FurtherNotions.FigureEightVolume.eventually_eq_log
    (Complex.analyticAt_iff_eventually_differentiableAt.2
      (hζ.mono fun ζ h => h.2.2.differentiableAt)) (by simp [hσ0, h.logL_eq]) hL (by
        have h2 := h.cuspShape_pos
        rw [div_div_eq_mul_div, mul_div_right_comm] at h2
        simpa using h2) (by
          filter_upwards [hζ, (hσ0 ▸ hσ.tendsto : Tendsto σ (𝓝 0) (𝓝 c)).eventually
            (FurtherNotions.FigureEightVolume.eventually_curve h.isGeometricCurve)] with ζ h1 h2
          rwa [h1.1.1, ← D.exp_logL _ h1.1.2] at h2)
  have h2 := FurtherNotions.FigureEightVolume.eventually_volume (hζ.mono fun ζ h => h.2.1) h1
  filter_upwards [hinv, (FurtherNotions.LogCoordinate.tendsto_log (D.sheet_regular h.mem_sheet)
    h.isGeometricCurve.map_point).eventually (hζ.and (h1.and (h2.and
      (FurtherNotions.FigureEightVolume.eventually_gluing.and
        FurtherNotions.FigureEightVolume.eventually_log))))] with q h3 ⟨h4, h5, h6, h7, h8⟩
  rw [h3] at h4
  refine ⟨_, _, ⟨h8.1.1, h8.1.2, h7.1⟩, h7.2.1.trans h4.1.1.symm, ?_, ?_⟩
  · rw [← D.exp_logL q h4.1.2, ← h3, ← Function.comp_apply (f := D.logL), h3, h5, Complex.exp_add,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_log, Complex.exp_log]
    · ring
    · exact right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one h7.1)
    · exact left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one h7.1)
  · simpa [h3, hσ0, h.volume_eq, h.chernSimons_eq, Complex.log_re,
      FurtherNotions.FigureEightVolume.regular, Knot.FigureEightSurface.sqrtNegThree] using h6

attribute [local instance] FurtherNotions.FigureEightComplete.riemannSurface

open FurtherTheory.FigureEightCurve FurtherNotions.FigureEightGeometricBranch

/-- **The figure-eight knot** has an analytic volume near its complete structure. -/
theorem exists_isAnalyticVolume_figureEight :
    ∃ (D : Determination meridianSq longitude) (V S : Surface → ℝ), 2 * π * Complex.I ∈ D.range ∧
      D.point (2 * π * Complex.I) = completeConj ∧
        D.IsAnalyticVolume Knot.figureEight.toSphere completeConj V S :=
  exists_isAnalyticVolume isGeometricCurve completeConj_mem_logRegularSet cuspShape_im_pos

/-- On this curve the point of the complete structure is unique: the complex conjugate point has no
analytic volume. -/
theorem eq_completeConj {D : Determination meridianSq longitude} {c : Surface} {V S : Surface → ℝ}
    (h : D.IsAnalyticVolume Knot.figureEight.toSphere c V S) : c = completeConj := by
  have hx : meridianSq c = 1 := h.isGeometricCurve.map_point
  have hfin : proj c ≠ OnePoint.infty := fun e => by
    rw [meridianSq, e] at hx
    exact zero_ne_one hx
  obtain ⟨⟨s, w⟩, hw, rfl⟩ := exists_point hfin
  obtain rfl : s = 1 := by rwa [meridianSq_point] at hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hw.trans sq_sqrtNegThree.symm) with rfl | rfl
  · have h1 := h.cuspShape_pos
    rw [cuspShape] at h1
    simp [Knot.FigureEightSurface.sqrtNegThree] at h1
    linarith [Real.sqrt_nonneg 3]
  · rfl

/-- On the curve of the figure-eight knot the analytic volume is unique on each sheet. -/
theorem eqOn_figureEight {D : Determination meridianSq longitude} {V V' S S' : Surface → ℝ}
    (h : D.IsAnalyticVolume Knot.figureEight.toSphere completeConj V S)
    (h' : D.IsAnalyticVolume Knot.figureEight.toSphere completeConj V' S') : EqOn V V' D.sheet :=
  (eqOn h h').1

/-- For the figure-eight knot the volume is critical at the complete structure. -/
theorem volume_critical_figureEight {D : Determination meridianSq longitude} {V S : Surface → ℝ}
    (h : D.IsAnalyticVolume Knot.figureEight.toSphere completeConj V S) :
    HasFDerivAt (𝕜 := ℝ) (fun z => V ((chartAt ℂ completeConj).symm z) -
      Real.log ‖meridianSq ((chartAt ℂ completeConj).symm z)‖ *
        (D.logL ((chartAt ℂ completeConj).symm z)).im) 0 (chartAt ℂ completeConj completeConj) :=
  volume_critical h

/-- For the figure-eight knot the volume is largest at the complete structure. -/
theorem volume_lt_figureEight {D : Determination meridianSq longitude} {c : Surface}
    {V S : Surface → ℝ} (h : D.IsAnalyticVolume Knot.figureEight.toSphere c V S) :
    ∀ᶠ q in 𝓝[≠] c, V q - Real.log ‖meridianSq q‖ * (D.logL q).im < 0 :=
  volume_lt h

/-- The great circle has none: it has no geometric component. -/
theorem not_isAnalyticVolume_greatCircle {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {x ℓ : X → ℂ} (D : Determination x ℓ) (c : X) (V S : X → ℝ) :
    ¬D.IsAnalyticVolume Knot.SphereTube.greatCircle c V S := fun h =>
  Knot.GeometricCurveSanity.not_isGeometricCurve_greatCircle x ℓ c h.isGeometricCurve

end ColoredJones.AnalyticVolumeSanity

end
