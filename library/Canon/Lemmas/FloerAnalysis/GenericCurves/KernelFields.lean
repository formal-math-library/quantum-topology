/-
Smooth fields near the kernel of the linearised equation of a disc.
-/
import Canon.Lemmas.FloerAnalysis.CR.ModelDensity
import Canon.Lemmas.FloerAnalysis.GenericCurves.AdjointSolutions
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointCutoff
import Canon.Lemmas.FloerAnalysis.NICE.RegularCriterion

/-!
# Fields near the kernel

The elements of the kernel of the linearised equation of a disc are near smooth fields with compact
support that are tangent to the tori and vanish near finitely many given points. The values of these
fields are small in mean square.

## Main result

* `FloerAnalysis.GenericCurves.exists_kernelField`
-/

open Filter Set MeasureTheory HeegaardFloer Metric Topology
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- Norms on sets of moderate size. -/
private theorem eLpNorm_two_le {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {f : α → F} {p : ℝ≥0∞} (hp : 2 ≤ p) (hf : AEStronglyMeasurable f μ) {T : ℝ}
    (hT : 1 ≤ T) (h : μ univ ≤ ENNReal.ofReal (4 * T)) {c : ℝ} (hc : 0 ≤ c)
    (hfc : eLpNorm f p μ ≤ ENNReal.ofReal c) : eLpNorm f 2 μ ≤ ENNReal.ofReal (c * (2 * √T)) := by
  have h1 : μ univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) ≤ ENNReal.ofReal (2 * √T) := by
    have h2 : (0 : ℝ) ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal := by
      rcases eq_or_ne p ⊤ with rfl | hp'
      · simp
      · exact sub_nonneg.2 (one_div_le_one_div_of_le (by simp) (ENNReal.toReal_mono hp' hp))
    refine (ENNReal.rpow_le_rpow h h2).trans ((ENNReal.rpow_le_rpow_of_exponent_le
      (ENNReal.one_le_ofReal.2 (by linarith)) (z := 1 / 2) ?_).trans_eq ?_)
    · simp
    · rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_mul zero_le_four, show √(4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf).trans ((mul_le_mul' hfc h1).trans_eq ?_)
  rw [ENNReal.ofReal_mul hc]

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The operator at a field that is multiplied with a function. -/
private theorem apply_smul {χ : ℝ × ℝ → ℝ} {f : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ}
    (hχ : DifferentiableAt ℝ χ q) (hf : DifferentiableAt ℝ f q) :
    fderiv ℝ (fun q => χ q • f q) q (1, 0) + A q (fderiv ℝ (fun q => χ q • f q) q (0, 1)) +
        B q (χ q • f q) =
      χ q • (fderiv ℝ f q (1, 0) + A q (fderiv ℝ f q (0, 1)) + B q (f q)) +
        (fderiv ℝ χ q (1, 0) • f q + fderiv ℝ χ q (0, 1) • A q (f q)) := by
  rw [fderiv_fun_smul hχ hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    smul_add]
  abel

/-- The area of a part of the strip. -/
private theorem volume_le {E : Set (ℝ × ℝ)} {R : ℝ} (h : ∀ q ∈ E, q ∈ strip ∧ |q.2| ≤ R) :
    volume E ≤ ENNReal.ofReal (2 * R) := by
  refine (measure_mono fun q hq => ⟨(h q hq).1.1, abs_le.1 (h q hq).2⟩ :
    volume E ≤ volume (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R)).trans_eq ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, one_mul]
  congr 1
  ring

/-- Elements of the kernel are near smooth fields with compact support. -/
private theorem exists_near (hp : 2 < p) (hp' : p ≠ ⊤) (hA : ContinuousOn A strip)
    (hB : ContinuousOn B strip) {C : ℝ} (hC : ∀ q ∈ strip, ‖A q‖ ≤ C ∧ ‖B q‖ ≤ C)
    {ζ : TR.StripSections d p} (hζ : TR.linOperator A B ζ = 0) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKs : K ⊆ strip) {s : ℝ} (hs : 0 < s) :
    ∃ η : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ t : ℝ, η (0, t) ∈ realVectors d ∧ η (1, t) ∈ realVectors d) ∧
      eLpNorm (fun q => fderiv ℝ η q (1, 0) + A q (fderiv ℝ η q (0, 1)) + B q (η q)) 2
        (volume.restrict strip) ≤ ENNReal.ofReal s ∧
      eLpNorm (fun q => η q - CR.rep ζ q) 2 (volume.restrict K) ≤ ENNReal.ofReal s := by
  obtain ⟨a, ha, hlim⟩ := CR.exists_jets_tendsto hp' ζ
  obtain ⟨M, hM⟩ := exists_time_cutoff
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, ∀ q ∈ K, |q.2| ≤ T₀ := by
    obtain ⟨T₀, h⟩ := hK.exists_bound_of_continuousOn continuousOn_snd
    exact ⟨T₀, h⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0) (by simp [strip])).1
  obtain ⟨T, hT1, hTT, hT⟩ : ∃ T : ℝ, 1 ≤ T ∧ T₀ ≤ T ∧ |M| * C / T * ‖ζ‖ * (2 * √T) ≤ s / 2 := by
    refine ⟨max (max 1 T₀) ((4 * |M| * C * ‖ζ‖ / s) ^ 2), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), ?_⟩
    generalize hT : max (max 1 T₀) ((4 * |M| * C * ‖ζ‖ / s) ^ 2) = T
    have h1 : 1 ≤ T := hT ▸ (le_max_left _ _).trans (le_max_left _ _)
    have h2 : 4 * |M| * C * ‖ζ‖ / s ≤ √T := Real.le_sqrt_of_sq_le (hT ▸ le_max_right _ _)
    have h3 : 0 < √T := Real.sqrt_pos.2 (by linarith)
    rw [div_le_iff₀ hs] at h2
    have h4 : |M| * C / T * ‖ζ‖ * (2 * √T) = 2 * |M| * C * ‖ζ‖ / √T := by
      nth_rw 1 [← Real.mul_self_sqrt (by linarith : 0 ≤ T)]
      field_simp
    rw [h4, div_le_iff₀ h3]
    linarith
  have hT0 : 0 < T := one_pos.trans_le hT1
  have hTs : 0 < √T := Real.sqrt_pos.2 hT0
  set N := 1 + 2 * C + |M| * C with hN
  have hN0 : 1 ≤ N := by
    rw [hN]
    nlinarith [abs_nonneg M]
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, N * δ * (2 * √T) ≤ s / 2 :=
    ⟨s / 2 / (N * (2 * √T)), by positivity, le_of_eq (by field_simp)⟩
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 hlim (ENNReal.ofReal δ) (by simpa)).exists
  obtain ⟨haS, hac, har⟩ := ha n
  obtain ⟨χ, hχ, hχ1, hχ0, hχb, hχd⟩ := hM T hT0
  generalize a n = f at hn haS hac har
  clear hlim ha a
  have hfd : Differentiable ℝ f := haS.differentiable (by simp)
  have hχ' : ContDiff ℝ ∞ fun q : ℝ × ℝ => χ q.2 := hχ.comp contDiff_snd
  have hχq (q : ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ => χ q.2) q (1, 0) = 0 ∧
      fderiv ℝ (fun q : ℝ × ℝ => χ q.2) q (0, 1) = deriv χ q.2 := by
    have h1 := ((hχ.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).fderiv
    rw [show (fun q : ℝ × ℝ => χ q.2) = χ ∘ Prod.snd from rfl, h1]
    simp
  have hc : HasCompactSupport fun q => χ q.2 • f q := hac.mono fun q hq h => hq (by simp [h])
  -- the jets
  set μ := volume.restrict (strip : Set (ℝ × ℝ))
  set g : ℝ × ℝ → (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) :=
    (fun x => (f x, fderiv ℝ f x (1, 0), fderiv ℝ f x (0, 1))) - ⇑(CR.jet ζ)
  have hgm : AEStronglyMeasurable g μ := by
    have h1 := haS.continuous_fderiv (by simp)
    exact (haS.continuous.prodMk ((h1.clm_apply continuous_const).prodMk
      (h1.clm_apply continuous_const))).aestronglyMeasurable.sub (Lp.aestronglyMeasurable _)
  have hst : ∀ᵐ q ∂μ, q ∈ strip := ae_restrict_mem CR.measurableSet_strip
  have hf : ∀ᵐ q ∂μ, ‖fderiv ℝ f q (1, 0) + A q (fderiv ℝ f q (0, 1)) + B q (f q)‖ ≤
      (1 + 2 * C) * ‖g q‖ ∧ ‖f q‖ ≤ ‖g q‖ + ‖CR.jet ζ q‖ ∧ ‖f q - CR.rep ζ q‖ ≤ ‖g q‖ := by
    have h1 := TR.linOperator_ae_eq hA hB ⟨C, hC⟩ ζ
    rw [hζ] at h1
    filter_upwards [h1, Lp.coeFn_zero (Fin d → ℂ) p μ, CR.rep_ae_eq ζ, hst] with q h1 h2 h3 h4
    have h5 : ‖f q - (CR.jet ζ q).1‖ ≤ ‖g q‖ := norm_fst_le (g q)
    have h6 : ‖fderiv ℝ f q (1, 0) - (CR.jet ζ q).2.1‖ ≤ ‖g q‖ :=
      (norm_fst_le (g q).2).trans (norm_snd_le (g q))
    have h7 : ‖fderiv ℝ f q (0, 1) - (CR.jet ζ q).2.2‖ ≤ ‖g q‖ :=
      (norm_snd_le (g q).2).trans (norm_snd_le (g q))
    replace h1 := h2.symm.trans h1
    refine ⟨?_, ?_, h3 ▸ h5⟩
    · have h9 : fderiv ℝ f q (1, 0) + A q (fderiv ℝ f q (0, 1)) + B q (f q) =
          (fderiv ℝ f q (1, 0) - (CR.jet ζ q).2.1) +
            A q (fderiv ℝ f q (0, 1) - (CR.jet ζ q).2.2) + B q (f q - (CR.jet ζ q).1) := by
        rw [map_sub, map_sub, ← sub_eq_zero]
        refine Eq.trans ?_ h1.symm
        abel
      rw [h9]
      refine norm_add₃_le.trans ?_
      linarith [(A q).le_of_opNorm_le_of_le (hC q h4).1 h7,
        (B q).le_of_opNorm_le_of_le (hC q h4).2 h5]
    · linarith [norm_le_insert' (f q) (CR.jet ζ q).1, norm_fst_le (CR.jet ζ q)]
  refine ⟨fun q => χ q.2 • f q, hχ'.smul haS, hc, fun t => ?_, ?_, ?_⟩
  · exact ⟨fun k => by simp [(har t k).1], fun k => by simp [(har t k).2]⟩
  · -- the equation
    set S : Set (ℝ × ℝ) := {q | |q.2| ≤ 2 * T}
    have hS : MeasurableSet S := (isClosed_le continuous_snd.abs continuous_const).measurableSet
    have hSμ : μ.restrict S univ ≤ ENNReal.ofReal (4 * T) := by
      rw [Measure.restrict_apply_univ, Measure.restrict_apply hS]
      exact (volume_le fun q hq => ⟨hq.2, hq.1⟩).trans_eq (congrArg _ (by ring))
    obtain ⟨u, hu⟩ : ∃ u : ℝ × ℝ → ℝ, u = (N • fun q => ‖g q‖) +
      (|M| * C / T) • fun q => ‖CR.jet ζ q‖ := ⟨_, rfl⟩
    have hjm : AEStronglyMeasurable (⇑(CR.jet ζ)) μ := Lp.aestronglyMeasurable _
    have hum : AEStronglyMeasurable u μ := hu ▸ (hgm.norm.const_smul N).add (hjm.norm.const_smul _)
    have hu1 : eLpNorm u p (μ.restrict S) ≤ ENNReal.ofReal (N * δ + |M| * C / T * ‖ζ‖) := by
      refine (eLpNorm_mono_measure u Measure.restrict_le_self).trans ?_
      rw [hu, ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (eLpNorm_add_le (hgm.norm.const_smul N) (hjm.norm.const_smul _) Fact.out).trans
        (add_le_add ?_ ?_)
      · rw [eLpNorm_const_smul, eLpNorm_norm, ENNReal.ofReal_mul (by positivity),
          Real.enorm_of_nonneg (by positivity)]
        exact mul_le_mul' le_rfl hn
      · rw [eLpNorm_const_smul, eLpNorm_norm, ENNReal.ofReal_mul (by positivity),
          Real.enorm_of_nonneg (by positivity), Submodule.coe_norm, ofReal_norm, Lp.enorm_def]
        rfl
    have h1 : eLpNorm (fun q => fderiv ℝ (fun q => χ q.2 • f q) q (1, 0) +
        A q (fderiv ℝ (fun q => χ q.2 • f q) q (0, 1)) + B q (χ q.2 • f q)) 2 μ ≤
          eLpNorm (S.indicator u) 2 μ := by
      refine eLpNorm_mono_ae ?_
      filter_upwards [hf, hst] with q h1 h2
      rw [apply_smul (hχ'.differentiable (by simp) q) (hfd q), (hχq q).1, (hχq q).2, zero_smul,
        zero_add]
      by_cases hq : q ∈ S
      · have h3 : ‖A q (f q)‖ ≤ C * (‖g q‖ + ‖CR.jet ζ q‖) :=
          (A q).le_of_opNorm_le_of_le (hC q h2).1 h1.2.1
        have h4 : |deriv χ q.2| ≤ |M| / T :=
          (hχd _).trans (div_le_div_of_nonneg_right (le_abs_self M) hT0.le)
        have h5 : |M| * C / T * ‖g q‖ ≤ |M| * C * ‖g q‖ :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) hT1) (norm_nonneg _)
        have h6 : |M| / T * (C * (‖g q‖ + ‖CR.jet ζ q‖)) =
            |M| * C / T * ‖g q‖ + |M| * C / T * ‖CR.jet ζ q‖ := by ring
        rw [indicator_of_mem hq, hu, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, Real.norm_of_nonneg (by positivity)]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [mul_le_of_le_one_left (norm_nonneg _) (hχb q.2) |>.trans h1.1,
          mul_le_mul h4 h3 (norm_nonneg _) (by positivity)]
      · have h3 : χ =ᶠ[𝓝 q.2] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
            (show 2 * T < |q.2| from not_le.1 hq)] with t ht using hχ0 t (le_of_lt ht)
        rw [h3.deriv_eq, h3.eq_of_nhds]
        simp
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS] at h1
    refine h1.trans ((eLpNorm_two_le hp.le hum.restrict hT1 hSμ (by positivity) hu1).trans
      (ENNReal.ofReal_le_ofReal ?_))
    linarith
  · -- the distance
    have hKμ : volume.restrict K ≤ μ := Measure.restrict_mono hKs le_rfl
    have h1 : eLpNorm (fun q => χ q.2 • f q - CR.rep ζ q) 2 (volume.restrict K) ≤
        eLpNorm g 2 (volume.restrict K) := by
      refine eLpNorm_mono_ae ?_
      filter_upwards [hf.filter_mono (ae_mono hKμ), ae_restrict_mem hK.measurableSet] with q h1 h2
      rw [hχ1 _ ((hT₀ q h2).trans hTT), one_smul]
      exact h1.2.2
    refine h1.trans ((eLpNorm_two_le hp.le (hgm.mono_measure hKμ) hT1 ?_ hδ.le
      ((eLpNorm_mono_measure g hKμ).trans hn)).trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [Measure.restrict_apply_univ]
      exact (volume_le fun q hq => ⟨hKs hq, (hT₀ q hq).trans hTT⟩).trans
        (ENNReal.ofReal_le_ofReal (by linarith))
    · nlinarith [mul_le_mul_of_nonneg_right hN0 (mul_pos hδ hTs).le]

/-- The norm of a sum. -/
private theorem eLpNorm_le_add {α F G H : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedAddCommGroup H] {μ : Measure α} {f : α → F} {g : α → G}
    {h : α → H} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) {a b c : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hh : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ + c * ‖g x‖)
    (hfa : eLpNorm f 2 μ ≤ ENNReal.ofReal a) (hgb : eLpNorm g 2 μ ≤ ENNReal.ofReal b) (hb : 0 ≤ b) :
    eLpNorm h 2 μ ≤ ENNReal.ofReal (a + c * b) := by
  have h1 : eLpNorm h 2 μ ≤ eLpNorm ((fun x => ‖f x‖) + c • fun x => ‖g x‖) 2 μ :=
    eLpNorm_mono_ae_real hh
  refine h1.trans ((eLpNorm_add_le hf.norm (hg.norm.const_smul c) one_le_two).trans ?_)
  rw [eLpNorm_norm, eLpNorm_const_smul, eLpNorm_norm, Real.enorm_of_nonneg hc,
    ENNReal.ofReal_add ha (by positivity), ENNReal.ofReal_mul hc]
  exact add_le_add hfa (mul_le_mul' le_rfl hgb)

/-- The fields near the kernel can vanish near finitely many points. -/
private theorem exists_near_of_finite (hp : 2 < p) (hp' : p ≠ ⊤) (hA : ContinuousOn A strip)
    (hB : ContinuousOn B strip) {C : ℝ} (hC : ∀ q ∈ strip, ‖A q‖ ≤ C ∧ ‖B q‖ ≤ C)
    {ζ : TR.StripSections d p} (hζ : TR.linOperator A B ζ = 0) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKs : K ⊆ strip) {Z : Set (ℝ × ℝ)} (hZ : Z.Finite) {s : ℝ} (hs : 0 < s) :
    ∃ η : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ t : ℝ, η (0, t) ∈ realVectors d ∧ η (1, t) ∈ realVectors d) ∧
      (∀ q ∈ Z, ∀ᶠ q' in 𝓝 q, η q' = 0) ∧
      eLpNorm (fun q => fderiv ℝ η q (1, 0) + A q (fderiv ℝ η q (0, 1)) + B q (η q)) 2
        (volume.restrict strip) ≤ ENNReal.ofReal s ∧
      eLpNorm (fun q => η q - CR.rep ζ q) 2 (volume.restrict K) ≤ ENNReal.ofReal s := by
  obtain ⟨η, hη, hηc, hηr, h1, h2⟩ := exists_near hp hp' hA hB hC hζ hK hKs (half_pos hs)
  obtain ⟨m, hm⟩ := hη.continuous.bounded_above_of_compact_support hηc
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0) (by simp [strip])).1
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, (1 + C) * (m + 1) * δ ≤ s / 2 :=
    ⟨s / 2 / ((1 + C) * (m + 1)), by positivity, le_of_eq (by field_simp)⟩
  obtain ⟨β, hβ, hβ1, hβZ, h3, h4⟩ := exists_contDiff_eLpNorm_le hZ hδ
  have hβ' : ContDiff ℝ ∞ fun q => 1 - β q := contDiff_const.sub hβ
  have hβd (q) : fderiv ℝ (fun q => 1 - β q) q = -fderiv ℝ β q := fderiv_const_sub 1
  have hβb (q) : ‖1 - β q‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.2 (hβ1 q).2)]
    linarith [(hβ1 q).1]
  refine ⟨fun q => (1 - β q) • η q, hβ'.smul hη, hηc.mono fun q hq h => hq (by simp [h]),
    fun t => ?_, fun q hq => ?_, ?_, ?_⟩
  · exact ⟨fun k => by simp [(hηr t).1 k], fun k => by simp [(hηr t).2 k]⟩
  · filter_upwards [hβZ q hq] with q' h
    simp [h]
  · have h5 := hη.continuous_fderiv (by simp)
    have h6 : ContinuousOn (fun q => fderiv ℝ η q (1, 0) + A q (fderiv ℝ η q (0, 1)) + B q (η q))
        strip := (((h5.clm_apply continuous_const).continuousOn).add
      (hA.clm_apply (h5.clm_apply continuous_const).continuousOn)).add
        (hB.clm_apply hη.continuous.continuousOn)
    refine (eLpNorm_le_add (h6.aestronglyMeasurable CR.measurableSet_strip)
      (hβ.continuous_fderiv (by simp)).aestronglyMeasurable (c := (1 + C) * (m + 1)) (by positivity)
      (half_pos hs).le ?_ h1 ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h4)
      hδ.le).trans (ENNReal.ofReal_le_ofReal (by linarith))
    filter_upwards [ae_restrict_mem CR.measurableSet_strip] with q hq
    rw [apply_smul (hβ'.differentiable (by simp) q) (hη.differentiable (by simp) q), hβd]
    have h7 (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) (w : Fin d → ℂ) :
        ‖(-fderiv ℝ β q) v • w‖ ≤ ‖fderiv ℝ β q‖ * ‖w‖ := by
      rw [norm_smul, neg_apply, norm_neg]
      exact mul_le_mul_of_nonneg_right ((fderiv ℝ β q).unit_le_opNorm v hv) (norm_nonneg w)
    have h8 := h7 (1, 0) (by simp [Prod.norm_def]) (η q)
    have h9 := h7 (0, 1) (by simp [Prod.norm_def]) (A q (η q))
    have h10 : ‖A q (η q)‖ ≤ C * m := (A q).le_of_opNorm_le_of_le (hC q hq).1 (hm q)
    have h11 := norm_nonneg (fderiv ℝ β q)
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans ?_))
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hβb q)
    · nlinarith [mul_le_mul_of_nonneg_left (hm q) h11, mul_le_mul_of_nonneg_left h10 h11,
        mul_nonneg h11 hC0]
  · refine (eLpNorm_le_add (f := fun q => η q - CR.rep ζ q) (g := β) ?_
      hβ.continuous.aestronglyMeasurable (c := m) hm0 (half_pos hs).le (.of_forall fun q => ?_) h2
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h3) hδ.le).trans
        (ENNReal.ofReal_le_ofReal ?_)
    · exact (hη.continuous.continuousOn.sub ((CR.continuousOn_rep ζ).mono hKs)).aestronglyMeasurable
        hK.measurableSet
    · have h5 : (1 - β q) • η q - CR.rep ζ q = (η q - CR.rep ζ q) - β q • η q := by module
      rw [h5]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hm q) (norm_nonneg _)
    · nlinarith [mul_nonneg hC0 (mul_pos (by linarith : 0 < m + 1) hδ).le]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {u : C(closedBall (0 : ℂ) 1, X)}
  {ξ : TR.StripSections d p}

/-- **Fields near the kernel.** At a disc that is smooth up to the edges with exponential ends, the
elements of the kernel of the linearised equation are near smooth fields with compact support that
vanish near finitely many points. -/
theorem exists_kernelField (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : TR.IsSectionOf Φ ρ ξ u)
    {ζ : TR.StripSections d p} (hζ : TR.linearisation Φ J ξ ζ = 0) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKs : K ⊆ strip) {Z : Set (ℝ × ℝ)} (hZ : Z.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ t : ℝ, η (0, t) ∈ realVectors d ∧ η (1, t) ∈ realVectors d) ∧
      (∀ q ∈ Z, ∀ᶠ q' in 𝓝 q, η q' = 0) ∧
      ∫ q in strip, ‖linearExpr Φ J (CR.rep ξ) η q‖ ^ 2 ≤ ε ∧
      ∫ q in K, ‖η q - CR.rep ζ q‖ ^ 2 ≤ ε := by
  obtain ⟨r, hrρ, hr⟩ := hξ.1
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  have hb := (Transverse.exists_bounds_section h hsm hends hξ).1
  have hfr : ∀ q ∈ strip, ‖CR.rep ξ q‖ ≤ r := fun q _ => hr q
  -- the coefficients
  have hA := Transverse.hasUniformDerivBounds_comp_section (R := R + 1) hr0 hrρ
    (Transverse.contDiffOn_chartPotential h hJ).1
    (fun s hs t ht v hv =>
      (hab.static_pos s hs t ht ((0 : EuclideanSpace ℝ (Fin 0)), v) ⟨mem_univ _, hv⟩).1)
    (fun s hs t ht v hv =>
      (hab.static_neg s hs t ht ((0 : EuclideanSpace ℝ (Fin 0)), v) ⟨mem_univ _, hv⟩).1) hb hfr
  have hB := Transverse.hasUniformDerivBounds_chartPotential h hJ hab hr0 hrρ hb hfr
  have hL := Transverse.linearisation_eq_linOperator hp hp' hJ h hab hsm hends hξ
  obtain ⟨C, hC⟩ : ∃ C, ∀ q ∈ strip, ‖GLUB.chartA Φ J (q, CR.rep ξ q)‖ ≤ C ∧
      ‖Transverse.chartPotential Φ J (CR.rep ξ) q‖ ≤ C := by
    obtain ⟨a, ha⟩ := hA.2 0 le_top
    obtain ⟨b, hb⟩ := hB.2 0 le_top
    exact ⟨max a b, fun q hq => ⟨le_max_of_le_left (by simpa using ha () q hq),
      le_max_of_le_right (by simpa using hb () q hq)⟩⟩
  obtain ⟨η, hη, hηc, hηr, hηZ, h1, h2⟩ := exists_near_of_finite hp hp' (hA.1 ()).continuousOn
    (hB.1 ()).continuousOn hC ((DFunLike.congr_fun hL ζ).symm.trans hζ) hK hKs hZ
      (Real.sqrt_pos.2 hε)
  refine ⟨η, hη, hηc, hηr, hηZ, ?_, ?_⟩
  · have h3 := hη.continuous_fderiv (by simp)
    have h4 : MemLp (fun q => fderiv ℝ η q (1, 0) +
        GLUB.chartA Φ J (q, CR.rep ξ q) (fderiv ℝ η q (0, 1)) +
          Transverse.chartPotential Φ J (CR.rep ξ) q (η q)) 2 (volume.restrict strip) :=
      ⟨((((h3.clm_apply continuous_const).continuousOn).add ((hA.1 ()).continuousOn.clm_apply
        (h3.clm_apply continuous_const).continuousOn)).add ((hB.1 ()).continuousOn.clm_apply
          hη.continuous.continuousOn)).aestronglyMeasurable CR.measurableSet_strip,
        h1.trans_lt ENNReal.ofReal_lt_top⟩
    rw [← restrict_openStrip] at h1 h4 ⊢
    refine le_of_eq_of_le ((setIntegral_congr_fun isOpen_openStrip.measurableSet fun q hq =>
      ?_).trans (integral_norm_sq_eq h4)) ?_
    · have hd : fderivWithin ℝ (CR.rep ξ) strip q = fderiv ℝ (CR.rep ξ) q :=
        fderivWithin_of_mem_nhds (mem_of_superset (isOpen_openStrip.mem_nhds hq)
          Transverse.openStrip_subset_strip)
      simp only [linearExpr, Transverse.chartPotential, hd, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, add_assoc]
    · exact (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal
        (Real.sqrt_nonneg ε) h1) 2).trans_eq (Real.sq_sqrt hε.le)
  · have h3 : MemLp (fun q => η q - CR.rep ζ q) 2 (volume.restrict K) :=
      ⟨(hη.continuous.continuousOn.sub ((CR.continuousOn_rep ζ).mono hKs)).aestronglyMeasurable
        hK.measurableSet, h2.trans_lt ENNReal.ofReal_lt_top⟩
    rw [integral_norm_sq_eq h3]
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal
      (Real.sqrt_nonneg ε) h2) 2).trans_eq (Real.sq_sqrt hε.le)

end FloerAnalysis.GenericCurves
