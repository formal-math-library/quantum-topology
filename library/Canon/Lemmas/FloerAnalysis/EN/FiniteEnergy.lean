/-
The energy of a disc that is smooth up to the boundary and converges exponentially at the ends.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.FloerAnalysis.EN.Conformal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Finite energy

A map of the closed disc that is smooth up to the boundary away from `±i` and converges
exponentially with its first derivative at the two ends of the strip has finite energy: on the
strip its density is bounded by a multiple of `exp (-δ |t|)`.

## Main results

* `FloerAnalysis.EN.energy_ball_ne_top`: the energy is finite.
-/

open MeasureTheory Set Filter Bundle Complex
open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer (stripMap diskExtension)

noncomputable section

namespace FloerAnalysis

namespace EN

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : M => TangentSpace 𝓘(ℝ, E) x}

/-- The squared length of a tangent vector is continuous on the tangent bundle. -/
theorem continuous_sq_length :
    Continuous fun p : TangentBundle 𝓘(ℝ, E) M => G.inner p.proj p.2 p.2 := by
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
  exact Continuous.inner_bundle (F := E) (E := fun x : M => TangentSpace 𝓘(ℝ, E) x)
    (b := fun p : TangentBundle 𝓘(ℝ, E) M => p.proj) (v := fun p => p.2) (w := fun p => p.2)
    continuous_id continuous_id

/-- Near a point the squared length of a vector is bounded by a multiple of the squared norm of
its coordinates in the chart there. -/
theorem exists_sq_length_le [FiniteDimensional ℝ E] (x : M) :
    ∃ r > 0, ∃ K : ℝ, 0 ≤ K ∧ Metric.closedBall (extChartAt 𝓘(ℝ, E) x x) r ⊆
      (extChartAt 𝓘(ℝ, E) x).target ∧
      ∀ z ∈ Metric.closedBall (extChartAt 𝓘(ℝ, E) x x) r, ∀ a : E,
        G.inner ((extChartAt 𝓘(ℝ, E) x).symm z)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm z a)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm z a) ≤ K * ‖a‖ ^ 2 := by
  set e := extChartAt 𝓘(ℝ, E) x
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds (mem_extChartAt_target x))
  have hO : IsOpen e.target := isOpen_extChartAt_target x
  have hs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e.symm e.target :=
    (contMDiffOn_extChartAt_symm (n := ∞) x).of_le (by simp)
  have hcont : ContinuousOn (fun p : E × E => G.inner (e.symm p.1)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm p.1 p.2) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm p.1 p.2))
      (e.target ×ˢ univ) := by
    have h := (continuous_sq_length (G := G)).comp_continuousOn
      ((hs.continuousOn_tangentMapWithin le_rfl hO.uniqueMDiffOn).comp
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.continuousOn
        (s := (e.target ×ˢ univ : Set (E × E))) fun p hp => hp.1)
    refine h.congr fun p hp => ?_
    simp only [Function.comp_apply]
    rw [tangentMapWithin_eq_tangentMap (hO.uniqueMDiffWithinAt hp.1)
      ((hs.contMDiffAt (hO.mem_nhds hp.1)).mdifferentiableAt one_ne_zero)]
    rfl
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (e x) r).prod
    (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn
      (hcont.mono (prod_mono hball (subset_univ _)))
  refine ⟨r, hr, max K 0, le_max_right _ _, hball, fun z hz a => ?_⟩
  have hhom : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E),
      (∀ b ∈ Metric.sphere (0 : E) 1, B (L b) (L b) ≤ max K 0) →
        B (L a) (L a) ≤ max K 0 * ‖a‖ ^ 2 := fun B L h => by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have hb := h (‖a‖⁻¹ • a) (by simp [norm_smul, ha])
    simp only [map_smul, smul_apply, smul_eq_mul] at hb
    rw [← mul_assoc, ← mul_inv, inv_mul_eq_div, div_le_iff₀ (by positivity), ← sq] at hb
    exact hb
  exact hhom (G.inner (e.symm z)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z) fun b hb =>
    ((le_abs_self _).trans (hK (z, b) ⟨hz, hb⟩)).trans (le_max_left _ _)

/-- Exponential convergence bounds the squared lengths of the derivatives exponentially. -/
theorem exists_sq_length_le_exp [FiniteDimensional ℝ E] {f : ℝ × ℝ → M} {x : M}
    (hf : ConvergesExponentially 𝓘(ℝ, E) f x) :
    ∃ δ > 0, ∃ R C : ℝ, 0 ≤ R ∧ 0 ≤ C ∧ ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p ∧
      ∀ a : ℝ × ℝ, G.inner (f p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p a)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p a) ≤ C * Real.exp (-δ * p.2) * ‖a‖ ^ 2 := by
  obtain ⟨δ, hδ, R, hmaps, hg, hbd⟩ := hf
  obtain ⟨r, hr, K, hK, hball, hKb⟩ := exists_sq_length_le (G := G) x
  set e := extChartAt 𝓘(ℝ, E) x
  set g : ℝ × ℝ → E := fun p => e (f p)
  obtain ⟨C₀, hC₀⟩ := hbd 0
  obtain ⟨C₁, hC₁⟩ := hbd 1
  have hlim : Tendsto (fun t : ℝ => C₀ * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C₀
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hlim.eventually (eventually_lt_nhds hr))
  refine ⟨δ, hδ, max (max R R₀) 0, K * C₁ ^ 2, le_max_right _ _, by positivity, fun p hp => ?_⟩
  have hpt : R < p.2 ∧ R₀ < p.2 ∧ 0 < p.2 := by simpa [and_assoc] using hp.2
  have hph : halfStrip R ∈ 𝓝 p := mem_of_superset
    ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds (⟨hp.1, hpt.1⟩ : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R))
    (prod_mono Ioo_subset_Icc_self Ioi_subset_Ici_self)
  have hd : HasFDerivAt g (fderiv ℝ g p) p :=
    ((hg.contDiffAt hph).differentiableAt (by simp)).hasFDerivAt
  have hpm : p ∈ halfStrip R := mem_of_mem_nhds hph
  have hgb : g p ∈ Metric.closedBall (e x) r := by
    have h0 := hC₀ p hpm
    rw [norm_iteratedFDerivWithin_zero] at h0
    exact mem_closedBall_iff_norm.2 (h0.trans (hR₀ _ hpt.2.1.le).le)
  have hd1 : ‖fderiv ℝ g p‖ ≤ C₁ * Real.exp (-δ * p.2) := by
    have h1 := hC₁ p hpm
    rwa [norm_iteratedFDerivWithin_one _ (uniqueDiffWithinAt_of_mem_nhds hph),
      fderivWithin_sub_const, fderivWithin_of_mem_nhds hph] at h1
  have heq : f =ᶠ[𝓝 p] e.symm ∘ g := by
    filter_upwards [hph] with q hq using (e.left_inv (hmaps hq)).symm
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (g p) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (hball hgb))).mdifferentiableAt (by simp)
  have hder := ((hsymm.hasMFDerivAt.comp p hd.hasMFDerivAt).congr_of_eventuallyEq heq)
  refine ⟨hder.mdifferentiableAt, fun a => ?_⟩
  have hfp : f p = e.symm (g p) := heq.self_of_nhds
  rw [hder.mfderiv, hfp]
  refine (hKb _ hgb (fderiv ℝ g p a)).trans ?_
  have hexp : Real.exp (-δ * p.2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hpt.2.2])
  calc K * ‖fderiv ℝ g p a‖ ^ 2 ≤ K * (C₁ * Real.exp (-δ * p.2) * ‖a‖) ^ 2 := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    _ = K * C₁ ^ 2 * (Real.exp (-δ * p.2) * Real.exp (-δ * p.2)) * ‖a‖ ^ 2 := by ring
    _ ≤ K * C₁ ^ 2 * (Real.exp (-δ * p.2) * 1) * ‖a‖ ^ 2 := by gcongr
    _ = K * C₁ ^ 2 * Real.exp (-δ * p.2) * ‖a‖ ^ 2 := by rw [mul_one]

/-- A function of the strip that is bounded by a multiple of `exp (-δ |t|)` has finite integral. -/
theorem setLIntegral_strip_lt_top {δ C : ℝ} (hδ : 0 < δ) {q : ℂ → ℝ}
    (h : ∀ w ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1, q w ≤ C * Real.exp (-δ * |w.im|)) :
    ∫⁻ w in Complex.re ⁻¹' Ioo (0 : ℝ) 1, ENNReal.ofReal (q w) < ⊤ := by
  have hline : Integrable fun t : ℝ => C * Real.exp (-δ * |t|) := by
    refine Integrable.const_mul ?_ C
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine (IntegrableOn.congr_fun (integrableOn_exp_mul_Iic hδ 0) (fun t ht => ?_)
      measurableSet_Iic).union (IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hδ) 0)
        (fun t ht => ?_) measurableSet_Ioi)
    · simp [abs_of_nonpos (mem_Iic.1 ht)]
    · simp [abs_of_pos (mem_Ioi.1 ht)]
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (0 : ℝ) 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hprod : Integrable (fun p : ℝ × ℝ => 1 * (C * Real.exp (-δ * |p.2|)))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := hone.mul_prod hline
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) =
      Complex.re ⁻¹' Ioo (0 : ℝ) 1 := by
    ext w
    simp
  calc ∫⁻ w in Complex.re ⁻¹' Ioo (0 : ℝ) 1, ENNReal.ofReal (q w)
      ≤ ∫⁻ w in Complex.re ⁻¹' Ioo (0 : ℝ) 1, ENNReal.ofReal (C * Real.exp (-δ * |w.im|)) :=
        setLIntegral_mono' (isOpen_Ioo.preimage continuous_re).measurableSet
          fun w hw => ENNReal.ofReal_le_ofReal (h w hw)
    _ = ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          ENNReal.ofReal (C * Real.exp (-δ * |p.2|)) := by
        rw [← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
          Complex.measurableEquivRealProd.measurableEmbedding, hpre]
        simp
    _ < ⊤ := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        simp only [one_mul] at hprod
        exact (lintegral_mono fun p => Real.ofReal_le_enorm _).trans_lt hprod.2

variable {u : C(Metric.closedBall (0 : ℂ) 1, M)} {x y : M}

/-- **Finite energy.**  A map of the closed disc that is smooth up to the boundary away from `±i`
and converges exponentially at the two ends of the strip has finite energy on the open disc. -/
theorem energy_ball_ne_top [FiniteDimensional ℝ E] (hu : IsSmoothUpToBoundary 𝓘(ℝ, E) u)
    (he : HasExponentialEnds 𝓘(ℝ, E) u x y) :
    energy G (Metric.ball 0 1) (diskExtension u) ≠ ⊤ := by
  obtain ⟨δ, hδ, R, C, hR, hC, hbot⟩ := exists_sq_length_le_exp (G := G) he.1
  obtain ⟨δ', hδ', R', C', hR', hC', htop⟩ := exists_sq_length_le_exp (G := G) he.2
  set S : Set ℂ := Complex.re ⁻¹' Icc (0 : ℝ) 1
  set F : ℂ → M := diskExtension u ∘ stripMap
  have hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ F S := by
    refine hu.comp (fun w hw => ?_) fun w hw => ⟨StripDisc.stripMap_mem_closedBall hw, ?_⟩
    · exact (StripDisc.contDiffAt_stripMap (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero
        hw.1 hw.2)).contDiffWithinAt.contMDiffWithinAt
    · simp [stripMap_ne_I hw, HeegaardFloer.stripMap_ne_neg_I
        (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hw.1 hw.2)]
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_convex
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm)
    ⟨(1 / 2 : ℂ), mem_interior.2 ⟨Complex.re ⁻¹' Ioo (0 : ℝ) 1, preimage_mono Ioo_subset_Icc_self,
      isOpen_Ioo.preimage continuous_re, by norm_num⟩⟩
  set q : ℂ → ℂ → ℝ := fun ξ w => G.inner (F w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w ξ)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w ξ) with hq
  set qW : ℂ → ℂ → ℝ := fun ξ w => G.inner (F w) (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F S w ξ)
    (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F S w ξ)
  have hqW : ∀ ξ, ContinuousOn (qW ξ) S := fun ξ =>
    (continuous_sq_length (G := G)).comp_continuousOn
      ((hF.continuousOn_tangentMapWithin (by simp) hS.uniqueMDiffOn).comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
          (continuous_id.prodMk (continuous_const (y := ξ)))).continuousOn fun w hw => hw)
  set ρ := min δ δ' with hρ
  set T := max R R' + 1 with hT
  have hρ0 : 0 < ρ := lt_min hδ hδ'
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).reProdIm
    (isCompact_Icc (a := -T) (b := T))).exists_bound_of_continuousOn
    (((hqW 1).add (hqW I)).mono fun w hw => hw.1)
  -- the two ends
  have hend : ∀ (f : ℝ × ℝ → M) (L : ℂ →L[ℝ] ℝ × ℝ) (R C δ : ℝ),
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p ∧
        ∀ a : ℝ × ℝ, G.inner (f p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p a)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p a) ≤ C * Real.exp (-δ * p.2) * ‖a‖ ^ 2) →
      F = f ∘ L → ‖L 1‖ = 1 → ‖L I‖ = 1 → ∀ w, L w ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R →
      q 1 w + q I w ≤ 2 * C * Real.exp (-δ * (L w).2) := by
    intro f L R C δ h hFf h1 hI w hw
    obtain ⟨hd, hle⟩ := h _ hw
    have hm := (hd.hasMFDerivAt.comp w L.hasFDerivAt.hasMFDerivAt).mfderiv
    have e : ∀ ξ : ℂ, ‖L ξ‖ = 1 → q ξ w ≤ C * Real.exp (-δ * (L w).2) := fun ξ hξ => by
      simp only [hq]
      rw [hFf, hm]
      exact (hle (L ξ)).trans_eq (by rw [hξ]; ring)
    linarith [e 1 h1, e I hI]
  have hFs : F = stripForm u ∘ Complex.equivRealProdCLM := funext fun w => by
    simp only [F, Function.comp_apply, StripDisc.stripForm_eq]
    rw [Complex.equivRealProdCLM.symm_apply_apply]
  have hFb : F = (fun p => stripForm u (p.1, -p.2)) ∘
      (Complex.reCLM.prod (-Complex.imCLM)) := funext fun w => by
    simp only [F, Function.comp_apply, ContinuousLinearMap.prod_apply, neg_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, neg_neg, StripDisc.stripForm_eq]
    exact congrArg (fun z => diskExtension u (stripMap z))
      (Complex.equivRealProdCLM.symm_apply_apply w).symm
  have hexp : ∀ {δ : ℝ}, ρ ≤ δ → ∀ {t : ℝ}, 0 ≤ t → Real.exp (-δ * t) ≤ Real.exp (-ρ * t) :=
    fun hle _ ht => Real.exp_le_exp.2 (by nlinarith)
  have key : ∀ w ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1,
      q 1 w + q I w ≤ max (max (2 * C) (2 * C')) (B * Real.exp (ρ * T)) *
        Real.exp (-ρ * |w.im|) := by
    intro w hw
    rcases le_or_gt (|w.im|) T with him | him
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
      have hwS : w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-T) T := ⟨Ioo_subset_Icc_self hw, abs_le.1 him⟩
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB w hwS)
      have hqq : ∀ ξ, q ξ w = qW ξ w := fun ξ => by
        simp only [hq, qW]
        rw [mfderivWithin_of_mem_nhds (mem_of_superset
          ((isOpen_Ioo.preimage continuous_re).mem_nhds hw) (preimage_mono Ioo_subset_Icc_self))]
      rw [hqq, hqq, mul_assoc, ← Real.exp_add]
      exact ((le_abs_self _).trans (hB w hwS)).trans
        (le_mul_of_one_le_right hB0 (Real.one_le_exp (by nlinarith)))
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      rcases le_or_gt 0 w.im with h0 | h0
      · rw [abs_of_nonneg h0] at him ⊢
        refine (hend _ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) R' C' δ' htop hFs
          (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) w
          ⟨by simpa using hw, by simpa using (by linarith [le_max_right R R'] : R' < w.im)⟩).trans ?_
        exact mul_le_mul (le_max_right _ _) (by simpa using hexp (min_le_right _ _) h0)
          (Real.exp_pos _).le (by positivity)
      · rw [abs_of_neg h0] at him ⊢
        refine (hend _ (Complex.reCLM.prod (-Complex.imCLM)) R C δ hbot hFb
          (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) w
          ⟨by simpa using hw, by simpa using (by linarith [le_max_left R R'] : R < -w.im)⟩).trans ?_
        exact mul_le_mul (le_max_left _ _) (by simpa using hexp (min_le_left _ _) (neg_nonneg.2 h0.le))
          (Real.exp_pos _).le (by positivity)
  rw [energy_ball_eq_strip ((hu.mono fun z hz => ⟨Metric.ball_subset_closedBall hz, by
    have hn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => by simp [h] at hn, fun h => by simp [h] at hn⟩⟩).mdifferentiableOn (by simp))]
  exact ENNReal.mul_ne_top (by simp) (setLIntegral_strip_lt_top hρ0 key).ne

end EN

end FloerAnalysis
