/-
Operators on punctured surfaces are bounded below far out by the constant of the cylinders.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.CylinderBound
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolution
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareEnds

/-!
# The constant of the ends of a punctured surface

On functions with support far out the operator `f ↦ df(X) + i df(i X) + T f` of a punctured surface
is bounded below, with the same constant as the operators of the cylinders at the punctures.

## Main result

* `EmbeddedContact.exists_mul_norm_jetSmul_le`: the bound.
-/

universe u

open Complex FarFloer.Taubes MeasureTheory Set Manifold
open FurtherProofs.InstantonKnot
open scoped ContDiff Topology

noncomputable section

namespace EmbeddedContact

/-- Maps of the plane with the norm of the maximum. -/
private theorem norm_sq_add_norm_sq_le (A : ℝ × ℝ →L[ℝ] ℂ) :
    ‖A (1, 0)‖ ^ 2 + ‖A (0, 1)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h1 (x : ℝ) (hx : |x| = 1) : ‖A (1, 0) + x • A (0, 1)‖ ≤ ‖A‖ := by
    have h2 := A.le_opNorm (1, x)
    have h3 : ‖((1 : ℝ), x)‖ = 1 := by simp [Prod.norm_mk, hx]
    have h4 : ((1 : ℝ), x) = (1, 0) + x • (0, 1) := by simp
    rwa [h3, mul_one, h4, map_add, map_smul] at h2
  have h2 := h1 1 (by simp)
  have h3 := h1 (-1) (by simp)
  have h4 := parallelogram_law_with_norm ℝ (A (1, 0)) (A (0, 1))
  rw [one_smul] at h2
  rw [neg_one_smul, ← sub_eq_add_neg] at h3
  nlinarith [norm_nonneg (A (1, 0) + A (0, 1)), norm_nonneg (A (1, 0) - A (0, 1))]

/-- Integrals over the cylinder. -/
private theorem setLIntegral_endStrip {G : ℝ × ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ q, 0 ≤ G q)
    {s : ℤˣ} {R R' : ℝ} (hR : ∀ x t, (s : ℤ) * x ≤ R → G (x, t) = 0)
    (hR' : ∀ x t, R' ≤ |x| → G (x, t) = 0) :
    ∫⁻ ζ in endStrip s R, ENNReal.ofReal (G (ζ.re, ζ.im)) =
      ENNReal.ofReal (∫ x, ∫ t in (0 : ℝ)..1, G (x, t)) := by
  have h1 : ∫⁻ ζ in endStrip s R, ENNReal.ofReal (G (ζ.re, ζ.im)) =
      ∫⁻ ζ : ℂ, (Ico (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (G (ζ.re, t))) ζ.im := by
    rw [← lintegral_indicator (measurableSet_endStrip R)]
    refine lintegral_congr fun ζ => ?_
    by_cases h2 : ζ.im ∈ Ico (0 : ℝ) 1
    · rw [indicator_of_mem h2]
      by_cases h3 : R < (s : ℤ) * ζ.re
      · exact indicator_of_mem (show ζ ∈ endStrip s R from ⟨h3, h2⟩) _
      · rw [hR _ _ (not_lt.1 h3), ENNReal.ofReal_zero]
        exact indicator_of_notMem (fun h => h3 h.1) _
    · rw [indicator_of_notMem h2]
      exact indicator_of_notMem (fun h => h2 h.2) _
  have h2 : Measurable fun q : ℝ × ℝ =>
      (Ico (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (G (q.1, t))) q.2 := by
    exact (hG.measurable.ennreal_ofReal).indicator (measurable_snd measurableSet_Ico)
  rw [h1]
  refine (volume_preserving_equiv_real_prod.lintegral_comp h2).trans ?_
  rw [Measure.volume_eq_prod, lintegral_prod _ h2.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal (integrable_circle_integral hG hR')
      (ae_of_all _ fun x => intervalIntegral.integral_nonneg zero_le_one fun t _ => hG0 _)]
  refine lintegral_congr fun x => ?_
  have h3 : Continuous fun t => G (x, t) := by fun_prop
  dsimp only
  rw [lintegral_indicator measurableSet_Ico, intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_set Ico_ae_eq_Ioc,
    ofReal_integral_eq_lintegral_ofReal (h3.integrableOn_Icc.mono_set Ico_subset_Icc_self)
      (ae_of_all _ fun t => hG0 _)]

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {p : v.Domain}

/-- Unit coordinates preserve the size of derivatives. -/
private theorem norm_sq_apply_deriv {Ψ : ℂ → v.Domain} {b : ℂ → ℂ} {Ω : Set ℂ} {ζ : ℂ}
    (h : IsCoordinate v X Ψ b Ω) (hζ : ζ ∈ Ω) (hb : ‖b ζ‖ = 1) (L : ℂ →L[ℝ] ℂ) :
    let dΨ : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ ζ
    ‖L (dΨ 1)‖ ^ 2 + ‖L (dΨ I)‖ ^ 2 = ‖L (X (Ψ ζ))‖ ^ 2 + ‖L (I * X (Ψ ζ))‖ ^ 2 := by
  intro dΨ
  have h1 (a b : ℂ) : 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) =
      ‖a + I * b‖ ^ 2 + ‖starRingEnd ℂ a + I * starRingEnd ℂ b‖ ^ 2 := by
    have h1 := parallelogram_law_with_norm ℝ a (I * b)
    have h2 : starRingEnd ℂ a + I * starRingEnd ℂ b = starRingEnd ℂ (a - I * b) := by simp
    rw [h2, norm_conj]
    rw [norm_mul, norm_I, one_mul] at h1
    linarith
  have h2 (L : ℂ →L[ℝ] ℂ) : ‖L (dΨ 1) + I * L (dΨ I)‖ =
      ‖L (X (Ψ ζ)) + I * L (I * X (Ψ ζ))‖ :=
    (congrArg (‖·‖) (h.apply_deriv hζ L)).trans (by rw [norm_mul, hb, one_mul])
  have h3 := h2 (conjCLE.toContinuousLinearMap.comp L)
  have h4 := h1 (L (dΨ 1)) (L (dΨ I))
  have h5 := h1 (L (X (Ψ ζ))) (L (I * X (Ψ ζ)))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply] at h3
  rw [h2, h3] at h4
  linarith

variable [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)
  {T : v.Domain → ℂ →L[ℝ] ℂ}

/-- The bound on one end. -/
private theorem exists_setLIntegral_le (hp : p ∈ v.punctures) {A : ℝ → ℂ →L[ℝ] ℂ} {c : ℝ}
    (hA : HasCylinderBound A c) (hAc : Continuous A) (hper : Function.Periodic A 1)
    (hTA : ∀ᶠ z in 𝓝[≠] p,
      endTurn v p (σ p) (l p) z • T z = A (endCoordinate v p (σ p) z).im) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ f : v.Domain → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior →
      (∀ᶠ z in 𝓝[≠] p, f z = 0) →
      (∀ ζ : ℂ, R < σ p * ζ.re → σ p * ζ.re < R + 1 → f (endMap v p (σ p) ζ) = 0) →
      ENNReal.ofReal (c ^ 2) *
        ∫⁻ z in {z : surface v | (z : v.Domain) ∈ endMap v p (σ p) '' endStrip (σ p) R},
          ENNReal.ofReal (‖(fieldJet X f z).1‖ ^ 2 + (‖(fieldJet X f z).2.1‖ ^ 2 +
            ‖(fieldJet X f z).2.2‖ ^ 2)) ∂(surfaceMetric hX).volume ≤
      ∫⁻ z in {z : surface v | (z : v.Domain) ∈ endMap v p (σ p) '' endStrip (σ p) R},
        ENNReal.ofReal (‖surfaceOperator v X T f z‖ ^ 2) ∂(surfaceMetric hX).volume := by
  obtain ⟨R₁, hR₁, -⟩ := exists_isCoordinate_end hX hp (.of_forall fun _ => trivial)
  obtain ⟨R₂, hR₂⟩ := exists_endField hX hp
  obtain ⟨R₃, hR₃⟩ := exists_endMap (σ p) hTA
  obtain ⟨R₄, hR₄⟩ := exists_setLIntegral_endStrip hX hp
  refine ⟨max (max R₁ R₂) (max R₃ R₄), fun R hR f hf hfp hfR => ?_⟩
  obtain ⟨⟨hR1, hR2⟩, hR3, hR4⟩ : (R₁ ≤ R ∧ R₂ ≤ R) ∧ R₃ ≤ R ∧ R₄ ≤ R := by
    simpa [max_le_iff] using hR
  obtain ⟨W, hW, hWc, hW1, hW0, -⟩ := hR₂ R hR2 f hf hfp hfR
  let F (q : ℝ × ℝ) : ℂ := W q.1 q.2
  have hF : ContDiff ℝ ∞ F := hW.smooth
  have hdF : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  obtain ⟨R', hR'⟩ : ∃ R', ∀ x t, R' ≤ |x| → F (x, t) = 0 := by
    obtain ⟨r, hr⟩ := hWc.isCompact.isBounded.subset_closedBall 0
    refine ⟨r + 1, fun x t hx => congrFun (image_eq_zero_of_notMem_tsupport fun h => ?_) t⟩
    have h1 := hr h
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
    linarith
  let G₁ (q : ℝ × ℝ) : ℝ := ‖F q‖ ^ 2 + ‖fderiv ℝ F q‖ ^ 2
  let G₂ (q : ℝ × ℝ) : ℝ :=
    ‖fderiv ℝ F q (1, 0) + I * fderiv ℝ F q (0, 1) + A q.2 (F q)‖ ^ 2
  have h1 : c ^ 2 * ∫ x, ∫ t in (0 : ℝ)..1, G₁ (x, t) ≤ ∫ x, ∫ t in (0 : ℝ)..1, G₂ (x, t) :=
    hA F hF hW.periodic ⟨R', hR'⟩
  -- the integrals over the end
  have h2 {q : ℝ × ℝ} (hq : F =ᶠ[𝓝 q] 0) : G₁ q = 0 ∧ G₂ q = 0 := by
    have h3 : fderiv ℝ F q = 0 := by
      rw [hq.fderiv_eq]
      simp
    simp [G₁, G₂, h3, hq.self_of_nhds]
  have h3 (x t : ℝ) (hx : (σ p : ℤ) * x ≤ R) : G₁ (x, t) = 0 ∧ G₂ (x, t) = 0 := h2 <| by
    have h4 : Continuous fun q : ℝ × ℝ => ((σ p : ℤ) : ℝ) * q.1 := by fun_prop
    filter_upwards [h4.continuousAt.eventually_lt_const (hx.trans_lt (lt_add_one R))] with q hq
    exact congrFun (hW0 q.1 hq) q.2
  have h4 (x t : ℝ) (hx : R' + 1 ≤ |x|) : G₁ (x, t) = 0 ∧ G₂ (x, t) = 0 := h2 <| by
    have h4 : Continuous fun q : ℝ × ℝ => |q.1| := by fun_prop
    filter_upwards [h4.continuousAt.eventually_const_lt
      (show R' < |(x, t).1| by linarith [show |(x, t).1| = |x| from rfl])] with q hq
    exact hR' q.1 q.2 hq.le
  have h5 := setLIntegral_endStrip (G := G₁) (by fun_prop) (fun q => by positivity)
    (fun x t hx => (h3 x t hx).1) fun x t hx => (h4 x t hx).1
  have h6 := setLIntegral_endStrip (G := G₂) (by fun_prop) (fun q => by positivity)
    (fun x t hx => (h3 x t hx).2) fun x t hx => (h4 x t hx).2
  -- the derivatives in the coordinate
  have h7 (ζ : ℂ) (hζ : R < σ p * ζ.re) :
      ‖(fieldJet X f (endMap v p (σ p) ζ)).1‖ ^ 2 +
        (‖(fieldJet X f (endMap v p (σ p) ζ)).2.1‖ ^ 2 +
          ‖(fieldJet X f (endMap v p (σ p) ζ)).2.2‖ ^ 2) ≤ G₁ (ζ.re, ζ.im) ∧
      ‖surfaceOperator v X T f (endMap v p (σ p) ζ)‖ ^ 2 = G₂ (ζ.re, ζ.im) := by
    have hζ₁ : R₁ < σ p * ζ.re := hR1.trans_lt hζ
    obtain ⟨L, hL, h8⟩ := surfaceOperator_of_mem (X := X) (T := T) (f := f) (hR₁.mem_interior hζ₁)
    let dΨ : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (endMap v p (σ p)) ζ
    have h9 : HasFDerivAt (f ∘ endMap v p (σ p)) (L.comp dΨ) ζ := by
      have h9 := (mdifferentiableAt_of_contMDiffOn hf (hR₁.mem_interior hζ₁)).hasMFDerivAt.comp ζ
        ((hR₁.contMDiffOn.contMDiffAt (hR₁.isOpen.mem_nhds hζ₁)).mdifferentiableAt
          (by simp)).hasMFDerivAt
      rw [hL]
      exact h9.hasFDerivAt
    have h10 : HasFDerivAt F ((L.comp dΨ).comp
        (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) (ζ.re, ζ.im) := by
      have h11 : equivRealProdCLM.symm (ζ.re, ζ.im) = ζ := equivRealProdCLM.symm_apply_apply ζ
      rw [← h11] at h9
      refine (h9.comp (ζ.re, ζ.im)
        equivRealProdCLM.symm.hasFDerivAt).congr_of_eventuallyEq ?_
      have h12 : Continuous fun q : ℝ × ℝ => ((σ p : ℤ) : ℝ) * q.1 := by fun_prop
      filter_upwards [h12.continuousAt.eventually_const_lt hζ] with q hq
      exact hW1 (equivRealProdCLM.symm q) (by simpa using hq)
    have h11 (w : ℝ × ℝ) : fderiv ℝ F (ζ.re, ζ.im) w = L (dΨ (equivRealProdCLM.symm w)) := by
      rw [h10.fderiv]
      rfl
    have h12 : fderiv ℝ F (ζ.re, ζ.im) (1, 0) = L (dΨ 1) := by
      rw [h11]
      congr 2
    have h13 : fderiv ℝ F (ζ.re, ζ.im) (0, 1) = L (dΨ I) := by
      rw [h11]
      congr 2
    have hb := norm_exp_turn (l p) ζ.im
    have h14 := norm_sq_apply_deriv hR₁ hζ₁ hb L
    have h15 : F (ζ.re, ζ.im) = f (endMap v p (σ p) ζ) := hW1 ζ hζ
    constructor
    · have h16 := norm_sq_add_norm_sq_le (fderiv ℝ F (ζ.re, ζ.im))
      rw [h12, h13, h14] at h16
      refine le_trans (le_of_eq ?_) (add_le_add_right h16 _)
      rw [h15, hL]
      rfl
    · obtain ⟨h16, -, h17⟩ := hR₃ ζ (hR3.trans_lt hζ)
      obtain ⟨n, hn⟩ := exists_endCoordinate_endMap h16
      rw [endTurn_endMap _ h16, hn] at h17
      have h18 : A (ζ - n * I).im = A ζ.im := by
        simpa using hper.sub_int_mul_eq n
      rw [h18] at h17
      simp only [G₂]
      rw [h12, h13, h15, ← h17, h8, hR₁.apply_deriv hζ₁ L, smul_apply, smul_eq_mul, ← mul_add,
        norm_mul, hb, one_mul]
  rw [hR₄ R hR4 fun z => ENNReal.ofReal (‖(fieldJet X f z).1‖ ^ 2 + (‖(fieldJet X f z).2.1‖ ^ 2 +
            ‖(fieldJet X f z).2.2‖ ^ 2)), hR₄ R hR4 fun z =>
              ENNReal.ofReal (‖surfaceOperator v X T f z‖ ^ 2)]
  calc
    _ ≤ ENNReal.ofReal (c ^ 2) * ∫⁻ ζ in endStrip (σ p) R, ENNReal.ofReal (G₁ (ζ.re, ζ.im)) :=
      mul_le_mul_right (setLIntegral_mono' (measurableSet_endStrip R) fun ζ hζ =>
        ENNReal.ofReal_le_ofReal (h7 ζ hζ.1).1) _
    _ = ENNReal.ofReal (c ^ 2 * ∫ x, ∫ t in (0 : ℝ)..1, G₁ (x, t)) := by
      rw [h5, ENNReal.ofReal_mul (sq_nonneg c)]
    _ ≤ ∫⁻ ζ in endStrip (σ p) R, ENNReal.ofReal (G₂ (ζ.re, ζ.im)) :=
      (ENNReal.ofReal_le_ofReal h1).trans_eq h6.symm
    _ = _ := setLIntegral_congr_fun (measurableSet_endStrip R) fun ζ hζ =>
      congrArg ENNReal.ofReal (h7 ζ hζ.1).2.symm

/-- The square of the norm of a square integrable function. -/
theorem ofReal_norm_sq {Z W : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup W] {f : Lp W 2 μ} {g : Z → W} (h : f =ᵐ[μ] g) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2) ∂μ := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := μ) (p := 2) two_ne_zero
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae h]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simpa using h1

/-- The norm of a smooth function of class `L²_1`. -/
private theorem ofReal_norm_sobolev_sq {f : v.Domain → ℂ} {K : SobolevField hX}
    (hK : (MetricBundle.trivial (surfaceMetric hX) ℂ).IsJet K.1 fun z => f z) :
    ENNReal.ofReal (‖K‖ ^ 2) = ∫⁻ z : surface v, ENNReal.ofReal (‖(fieldJet X f z).1‖ ^ 2 +
      (‖(fieldJet X f z).2.1‖ ^ 2 + ‖(fieldJet X f z).2.2‖ ^ 2)) ∂(surfaceMetric hX).volume := by
  have h1 : ‖K‖ ^ 2 = ‖K.1.fst‖ ^ 2 + ‖K.1.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  have h2 : Measurable fun z : surface v => ENNReal.ofReal (‖f z‖ ^ 2) :=
    ((MetricBundle.isSmooth_trivial.1 hK.isSmooth).continuous.norm.pow 2).measurable.ennreal_ofReal
  rw [h1, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ofReal_norm_sq hK.fst_ae_eq,
    ofReal_norm_sq hK.snd_ae_eq, ← lintegral_add_left h2]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z :=
    (contMDiffAt_subtype_iff.1 (MetricBundle.isSmooth_trivial.1 hK.isSmooth z)).mdifferentiableAt
      (by simp)
  have h4 (i : Fin 2) : (MetricBundle.trivial (surfaceMetric hX) ℂ).gradient
      (fun z : surface v => f z) z i =
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (![1, I] i * X z) :=
    (MetricBundle.deriv_trivial i _ z).trans (frameDeriv_surfaceFrame h3 i)
  rw [h4, h4]
  simp [fieldJet]

/-- The bound for smooth functions with compact support. -/
private theorem exists_mul_norm_le [CompactSpace v.Domain] {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    {c : ℝ} (hc : 0 ≤ c) (hA : ∀ p ∈ v.punctures, HasCylinderBound (A p) c)
    (hT : IsSurfacePotential v σ l T A) (hTA : ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p,
      endTurn v p (σ p) (l p) z • T z = A p (endCoordinate v p (σ p) z).im)
    {N : v.Domain → ℝ} (hN : IsHeight v σ (fun p => (σ p : ℤ)) N) :
    ∃ R, ∀ (K : SobolevField hX) (f : v.Domain → ℂ), f ∈ surfaceTests v →
      (MetricBundle.trivial (surfaceMetric hX) ℂ).IsJet K.1 (fun z => f z) →
      (∀ z ∈ v.interior, N z ≤ R → f z = 0) → c * ‖K‖ ≤ ‖surfaceMap hX (hT.memLp hX) K‖ := by
  have h1 (p : v.Domain) (hp : p ∈ v.punctures) := exists_setLIntegral_le hX hp (hA p hp)
    (hT.isSymmetricLoop p hp).contDiff.continuous (hT.isSymmetricLoop p hp).periodic (hTA p hp)
  choose! R₀ hR₀ using h1
  obtain ⟨U, hU, hUd⟩ := v.punctures.finite_toSet.t2_separation
  have h2 (p : v.Domain) (hp : p ∈ v.punctures) : ∃ R ≥ R₀ p, ∀ ζ : ℂ, R < σ p * ζ.re →
      N (endMap v p (σ p) ζ) = σ p * ζ.re ∧ endMap v p (σ p) ζ ∈ U p := by
    obtain ⟨R, hR⟩ := exists_endMap (σ p) ((hN.eventually_eq p hp).and
      (nhdsWithin_le_nhds ((hU p).2.mem_nhds (hU p).1)))
    refine ⟨max (R₀ p) R, le_max_left _ _, fun ζ hζ => ?_⟩
    obtain ⟨h3, -, h4, h5⟩ := hR ζ ((le_max_right _ _).trans_lt hζ)
    obtain ⟨n, hn⟩ := exists_endCoordinate_endMap h3
    refine ⟨?_, h5⟩
    rw [h4, hn]
    simp
  choose! R hR hR' using h2
  obtain ⟨R₁, hR₁⟩ := hN.exists_forall_lt (P := fun z =>
    ∃ p : v.punctures, z ∈ endMap v p (σ p) '' endStrip (σ p) (R p))
    fun p hp => (eventually_mem_endStrip p (σ p) (R p)).mono fun z hz => ⟨⟨p, hp⟩, hz⟩
  obtain ⟨R₂, hR₂⟩ := (v.punctures.image fun p => R p + 1).exists_le
  refine ⟨max (R₁ + 1) R₂, fun K f hf hK hf0 => ?_⟩
  let e (z : v.Domain) : ENNReal := ENNReal.ofReal (‖(fieldJet X f z).1‖ ^ 2 +
    (‖(fieldJet X f z).2.1‖ ^ 2 + ‖(fieldJet X f z).2.2‖ ^ 2))
  let o (z : v.Domain) : ENNReal := ENNReal.ofReal (‖surfaceOperator v X T f z‖ ^ 2)
  let E (p : v.punctures) : Set (surface v) :=
    {z | (z : v.Domain) ∈ endMap v p (σ p) '' endStrip (σ p) (R p)}
  have h3 (z : surface v) (hz : z ∉ ⋃ p, E p) : e z = 0 := by
    have h4 : N z < R₁ + 1 := by
      by_contra h4
      exact hz (mem_iUnion.2 (hR₁ z z.2 (by linarith)))
    have h5 : f =ᶠ[𝓝 (z : v.Domain)] fun _ => 0 := by
      filter_upwards [isOpen_punctured.mem_nhds z.2, (hN.contMDiffOn.continuousOn.continuousAt
        (isOpen_punctured.mem_nhds z.2)).eventually_lt_const h4] with y hy hy'
      exact hf0 y hy (hy'.le.trans (le_max_left _ _))
    have h6 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (z : v.Domain) : ℂ →L[ℝ] ℂ) = 0 :=
      h5.mfderiv_eq.trans mfderiv_const
    have h7 : fieldJet X f z = 0 := Prod.ext h5.self_of_nhds
      (Prod.ext (DFunLike.congr_fun h6 _) (DFunLike.congr_fun h6 _))
    simp [e, h7]
  have hE (p : v.punctures) : MeasurableSet {z : surface v | (z : v.Domain) ∈ U p} :=
    ((hU p).2.preimage continuous_subtype_val).measurableSet
  have h4 : ENNReal.ofReal ((c * ‖K‖) ^ 2) ≤
      ENNReal.ofReal (‖surfaceMap hX (hT.memLp hX) K‖ ^ 2) := by
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg c), ofReal_norm_sobolev_sq hX hK,
      ofReal_norm_sq (surfaceMap_ae_eq hX (hT.memLp hX) hK)]
    calc
      ENNReal.ofReal (c ^ 2) * ∫⁻ z : surface v, e z ∂(surfaceMetric hX).volume =
          ENNReal.ofReal (c ^ 2) * ∫⁻ z in ⋃ p, E p, e z ∂(surfaceMetric hX).volume := by
        rw [setLIntegral_eq_of_support_subset fun z hz => by_contra fun h => hz (h3 z h)]
      _ ≤ ENNReal.ofReal (c ^ 2) * ∑ p, ∫⁻ z in E p, e z ∂(surfaceMetric hX).volume :=
        mul_le_mul_right ((lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)) _
      _ ≤ ∑ p : v.punctures, ∫⁻ z in {z : surface v | (z : v.Domain) ∈ U p}, o z
          ∂(surfaceMetric hX).volume := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => (hR₀ p p.2 (R p) (hR p p.2) f hf.1
          ((hf.2 p p.2).filter_mono nhdsWithin_le_nhds) fun ζ hζ hζ' => ?_).trans
            (lintegral_mono_set ?_)
        · by_contra h4
          obtain ⟨h5, h6⟩ := hR' p p.2 ζ hζ
          have h7 := hR₂ _ (Finset.mem_image_of_mem _ p.2)
          have h8 : endMap v p (σ p) ζ ∈ v.interior := fun h => h4 (hf.2 _ h).self_of_nhds
          refine h4 (hf0 _ h8 ?_)
          rw [h5]
          exact (hζ'.le.trans h7).trans (le_max_right _ _)
        · rintro z ⟨ζ, hζ, hz⟩
          rw [mem_ofPred, ← hz]
          exact (hR' p p.2 ζ hζ.1).2
      _ = ∫⁻ z in ⋃ p : v.punctures, {z : surface v | (z : v.Domain) ∈ U p}, o z
          ∂(surfaceMetric hX).volume := by
        rw [lintegral_iUnion hE fun p q hpq => ?_, tsum_fintype]
        exact (hUd p.2 q.2 (Subtype.coe_injective.ne hpq)).preimage _
      _ ≤ ∫⁻ z : surface v, o z ∂(surfaceMetric hX).volume := setLIntegral_le_lintegral _ _
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h4)

/-- **The operator is bounded below far out** by the constant of the cylinders. -/
theorem exists_mul_norm_jetSmul_le [CompactSpace v.Domain] {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    {c : ℝ} (hc : 0 ≤ c) (hA : ∀ p ∈ v.punctures, HasCylinderBound (A p) c)
    (hT : IsSurfacePotential v σ l T A) (hTA : ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p,
      endTurn v p (σ p) (l p) z • T z = A p (endCoordinate v p (σ p) z).im)
    {N : v.Domain → ℝ} (hN : IsHeight v σ (fun p => (σ p : ℤ)) N) :
    ∃ R, ∀ {φ : surface v → ℝ} (hφ : IsBoundedCutoff (surfaceMetric hX).frame φ),
      (∀ z : surface v, N z ≤ R → φ z = 0) → ∀ J,
        c * ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).jetSmul hφ J‖ ≤
          ‖surfaceMap hX (hT.memLp hX)
            ((MetricBundle.trivial (surfaceMetric hX) ℂ).jetSmul hφ J)‖ := by
  obtain ⟨R, hR⟩ := exists_mul_norm_le hX hc hA hT hTA hN
  refine ⟨R, fun {φ} hφ hφ0 J => ?_⟩
  refine MetricBundle.jets_induction (P := fun K =>
    c * ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).jetSmul hφ K‖ ≤
      ‖surfaceMap hX (hT.memLp hX) ((MetricBundle.trivial (surfaceMetric hX) ℂ).jetSmul hφ K)‖)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun K u hu hK => ?_) J
  have hK := hK.smulJet hφ
  obtain ⟨f, hf, hfu⟩ := exists_mem_surfaceTests (MetricBundle.isSmooth_trivial.1 hK.isSmooth)
    hu.smul_left
  rw [← funext hfu] at hK
  refine hR _ f hf hK fun z hz hzR => ?_
  rw [hfu ⟨z, hz⟩]
  simp [hφ0 ⟨z, hz⟩ hzR]

end EmbeddedContact
