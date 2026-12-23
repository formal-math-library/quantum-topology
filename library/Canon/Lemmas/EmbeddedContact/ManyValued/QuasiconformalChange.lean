/-
Quasiconformal changes of the variable in many-valued holomorphic functions.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.BeltramiCoefficient
import Canon.Lemmas.EmbeddedContact.ManyValued.WeakTransfer
import Canon.Lemmas.MeasurableRiemannMapping.AreaFormula
import Canon.Lemmas.MeasurableRiemannMapping.HoelderContinuity

/-!
# Quasiconformal changes of the variable

Many-valued functions stay so after a quasiconformal change of the variable.

## Main results

* `EmbeddedContact.IsManyValued.exists_quasiconformal`: the change.
-/

open Complex MeasureTheory Metric Set Filter Topology
open MeasurableRiemann StableMappingClass.Moduli
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {N : ℕ} {K r r₁ k : ℝ} {D : Set ℂ} {g : ℂ → ℝ} {a c : ℂ → ℂ → ℂ →L[ℝ] ℂ}
  {y : ℂ → Fin N → ℂ} {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ} {μ p : ℂ → ℂ} {F : ℂ ≃ₜ ℂ}

/-- The almost complex structure after the change. -/
private theorem IsFibred.quasiconformal (h : IsFibred K g a c) (h₁ : k < 1) (hμ : Measurable μ)
    (hμk : ∀ w, ‖μ w‖ ≤ k) (hp : Measurable p) (hp0 : ∀ w, p w ≠ 0) {χ : ℂ → ℂ}
    (hχ : Measurable χ) : IsFibred ((1 + k) / (1 - k) * K)
      (fun x => g (χ x) * ((1 - k) * ‖p (χ x)‖)⁻¹)
      (fun x z => (beltramiMap (μ (χ x)) (p (χ x))).comp
        ((a (χ x) z).comp (beltramiInverse (μ (χ x)) (p (χ x)))))
      fun x z => (c (χ x) z).comp (beltramiInverse (μ (χ x)) (p (χ x))) := by
  have hk : 0 ≤ (1 + k) / (1 - k) :=
    div_nonneg (by linarith [(norm_nonneg _).trans (hμk 0)]) (by linarith)
  have hQ : ∀ v, Measurable fun x => beltramiInverse (μ (χ x)) (p (χ x)) v := fun v => by
    simp only [beltramiInverse_apply]
    have h1 := hμ.comp hχ
    have h2 := hp.comp hχ
    simp only [Function.comp_def] at h1 h2
    fun_prop
  have hnorm : ∀ x (L : ℂ →L[ℝ] ℂ), ‖(beltramiMap (μ (χ x)) (p (χ x))).comp
      (L.comp (beltramiInverse (μ (χ x)) (p (χ x))))‖ ≤ (1 + k) / (1 - k) * ‖L‖ := fun x L => by
    have h1 := norm_beltramiMap_le (p := p (χ x)) (hμk (χ x))
    have h2 := norm_beltramiInverse_le (hμk (χ x)) h₁ (hp0 (χ x))
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul h1
      ((L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg L))) (norm_nonneg _)
        ((norm_nonneg _).trans h1)).trans_eq ?_)
    have h3 := norm_ne_zero_iff.2 (hp0 (χ x))
    have h4 : 1 - k ≠ 0 := by linarith
    field_simp
  have hPQ := fun x => beltramiMap_beltramiInverse (hμk (χ x)) h₁ (hp0 (χ x))
  have hQP := fun x => beltramiInverse_beltramiMap (hμk (χ x)) h₁ (hp0 (χ x))
  refine ⟨fun z v => ?_, fun z v => ?_, fun x z v => ?_, fun x z v hv => ?_, fun x z => ?_,
    fun x z w => ?_, fun x z w => ?_⟩
  · have h3 := measurable_linear_apply (A := fun x => a (χ x) z)
      (fun v => (h.measurable_left z v).comp hχ) (hQ v)
    simp only [ContinuousLinearMap.comp_apply, beltramiMap_apply]
    exact ((hp.comp hχ).mul h3).add
      (((hμ.comp hχ).mul (hp.comp hχ)).mul (continuous_conj.measurable.comp h3))
  · exact measurable_linear_apply (A := fun x => c (χ x) z)
      (fun v => (h.measurable_right z v).comp hχ) (hQ v)
  · simp only [ContinuousLinearMap.comp_apply]
    rw [hQP, h.apply_apply, map_neg, hPQ]
  · simp only [ContinuousLinearMap.comp_apply]
    set u := beltramiInverse (μ (χ x)) (p (χ x)) v
    have hu : beltramiMap (μ (χ x)) (p (χ x)) u = v := hPQ x v
    have hu0 : u ≠ 0 := fun h0 => hv (by rw [← hu, h0, map_zero])
    rw [← hu, im_beltramiMap]
    have h1 : ‖μ (χ x)‖ ^ 2 < 1 := by nlinarith [hμk (χ x), norm_nonneg (μ (χ x))]
    exact mul_pos (mul_pos (by linarith) (pow_pos (norm_pos_iff.2 (hp0 _)) 2)) (h.pos _ _ _ hu0)
  · exact (hnorm _ _).trans (mul_le_mul_of_nonneg_left (h.norm_le _ _) hk)
  · rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp, mul_assoc]
    exact (hnorm _ _).trans (mul_le_mul_of_nonneg_left (h.norm_sub_le _ _ _) hk)
  · rw [← ContinuousLinearMap.sub_comp, mul_right_comm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (h.norm_sub_le_mul _ _ _)
      (norm_beltramiInverse_le (hμk _) h₁ (hp0 _)) (norm_nonneg _)
        ((norm_nonneg _).trans (h.norm_sub_le_mul _ _ _)))

/-- The energy after the change. -/
private theorem exists_lintegral_quasiconformal_le (hK : 0 ≤ K) (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hμ : Measurable μ) (hμk : ∀ w, ‖μ w‖ ≤ k) (hp : Measurable p) (hp0 : ∀ w, p w ≠ 0)
    (hF0 : F 0 = 0) (hF1 : F 1 = 1) (hF : HasWeakWirtinger F p fun w => μ w * p w)
    (hg : Measurable g) (hmaps : MapsTo F.symm (ball 0 r₁) (ball 0 r)) {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ x s, 0 < s →
      ∫⁻ w in ball 0 r ∩ ball x s, ENNReal.ofReal (g w ^ 2) ≤ ENNReal.ofReal (K * s ^ δ)) :
    ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧ ∀ x s, 0 < s → ∫⁻ w in ball 0 r₁ ∩ ball x s,
      ENNReal.ofReal ((g (F.symm w) * ((1 - k) * ‖p (F.symm w)‖)⁻¹) ^ 2) ≤
        ENNReal.ofReal (C * s ^ β) := by
  have hqc : IsNormalisedQC k F :=
    ⟨hF0, hF1, μ, p, hμ.aestronglyMeasurable, .of_forall hμk, hF⟩
  obtain ⟨H, α, hH, hα, hHF⟩ := IsNormalisedQC.exists_forall_norm_sub_le_rpow h₀ h₁ r₁
  have hk : 0 < 1 - k := by linarith
  refine ⟨((1 - k) ^ 2)⁻¹ * (K * ((H + 1) * 2 ^ α) ^ δ), α * δ, by positivity, by positivity,
    fun x s hs => ?_⟩
  have hB : MeasurableSet (ball 0 r₁ ∩ ball x s) := measurableSet_ball.inter measurableSet_ball
  have hB' : MeasurableSet (F ⁻¹' (ball 0 r₁ ∩ ball x s)) := F.continuous.measurable hB
  have hpre : F.symm ⁻¹' (F ⁻¹' (ball 0 r₁ ∩ ball x s)) = ball 0 r₁ ∩ ball x s := by
    rw [← preimage_comp]
    simp
  rcases (ball 0 r₁ ∩ ball x s).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀, hx₀s⟩
  · simp [h0]
  have hsub : F ⁻¹' (ball 0 r₁ ∩ ball x s) ⊆
      ball 0 r ∩ ball (F.symm x₀) ((H + 1) * 2 ^ α * s ^ α) := fun w hw => by
    have h1 : F.symm (F w) ∈ ball 0 r := hmaps hw.1
    rw [F.symm_apply_apply] at h1
    have h2 := hHF F.symm (hqc.symm h₀ h₁) (F w) x₀ (mem_ball_zero_iff.1 hw.1).le
      (mem_ball_zero_iff.1 hx₀).le
    have h3 : ‖F w - x₀‖ ≤ 2 * s := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right (F w) x₀ x, mem_ball.1 hw.2, mem_ball.1 hx₀s]
    have h4 : ‖F w - x₀‖ ^ α ≤ 2 ^ α * s ^ α := by
      rw [← Real.mul_rpow zero_le_two hs.le]
      exact Real.rpow_le_rpow (norm_nonneg _) h3 hα.le
    have h5 : 0 < (2 : ℝ) ^ α * s ^ α := by positivity
    rw [F.symm_apply_apply] at h2
    refine ⟨h1, ?_⟩
    rw [mem_ball, dist_eq_norm]
    nlinarith
  calc _ = ∫⁻ w in F ⁻¹' (ball 0 r₁ ∩ ball x s), ENNReal.ofReal ((g w * ((1 - k) * ‖p w‖)⁻¹) ^ 2)
        ∂(volume.map F.symm) := by
        rw [setLIntegral_map hB' (by fun_prop) F.symm.continuous.measurable, hpre]
    _ = ∫⁻ w in F ⁻¹' (ball 0 r₁ ∩ ball x s), ENNReal.ofReal (‖p w‖ ^ 2 - ‖μ w * p w‖ ^ 2) *
          ENNReal.ofReal ((g w * ((1 - k) * ‖p w‖)⁻¹) ^ 2) := by
        rw [IsNormalisedQC.map_symm_eq_withDensity h₀ h₁ hμ.aestronglyMeasurable (.of_forall hμk)
          hF0 hF1 hF,
          setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) hB']
        rfl
    _ ≤ ∫⁻ w in F ⁻¹' (ball 0 r₁ ∩ ball x s), ENNReal.ofReal ((1 - k) ^ 2)⁻¹ *
          ENNReal.ofReal (g w ^ 2) := by
        refine lintegral_mono fun w => ?_
        have h1 := norm_ne_zero_iff.2 (hp0 w)
        rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
          (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_)
        field_simp
    _ ≤ ENNReal.ofReal ((1 - k) ^ 2)⁻¹ *
          ENNReal.ofReal (K * ((H + 1) * 2 ^ α * s ^ α) ^ δ) := by
        rw [lintegral_const_mul _ (by fun_prop)]
        gcongr
        exact (lintegral_mono_set hsub).trans (he _ _ (by positivity))
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hs.le]
        ring_nf

/-- The weak equation after the change. -/
private theorem IsManyValued.integral_quasiconformal_eq_zero
    (h : IsManyValued K (ball 0 r) g a c y y') (hr : 0 < r) (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hμ : Measurable μ) (hμk : ∀ w, ‖μ w‖ ≤ k) (hp : Measurable p) (hp0 : ∀ w, p w ≠ 0)
    (hF0 : F 0 = 0) (hF1 : F 1 = 1) (hF : HasWeakWirtinger F p fun w => μ w * p w)
    (hmaps : MapsTo F.symm (ball 0 r₁) (ball 0 r)) {f : ℂ × ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ ball 0 r₁ ×ˢ univ) (v : ℂ) :
    ∫ x in ball 0 r₁, ∑ i, fderiv ℝ f (x, y (F.symm x) i) (v, y' (F.symm x) i
      (beltramiInverse (μ (F.symm x)) (p (F.symm x)) v)) = 0 := by
  set A := Prod.fst '' tsupport f
  have hA : IsCompact A := hc.isCompact.image continuous_fst
  have hAr : F.symm '' A ⊆ ball 0 r := by
    rintro - ⟨-, ⟨q, hq, rfl⟩, rfl⟩
    exact hmaps (hs hq).1
  obtain ⟨ρ, hρ, hAρ⟩ := exists_pos_lt_subset_ball hr (hA.image F.symm.continuous).isClosed hAr
  set θ : ContDiffBump (0 : ℂ) := ⟨ρ, (ρ + r) / 2, hρ.1, by linarith [hρ.2]⟩
  have hθr : tsupport θ ⊆ ball 0 r := by
    rw [θ.tsupport_eq]
    exact closedBall_subset_ball (by simp only [θ]; linarith [hρ.2])
  have hθ1 : ∀ w ∈ ball (0 : ℂ) ρ, θ w = 1 := fun w hw =>
    θ.one_of_mem_closedBall (ball_subset_closedBall hw)
  have hAw : ∀ w, F w ∈ A → w ∈ ball 0 ρ := fun w hw => hAρ ⟨F w, hw, F.symm_apply_apply w⟩
  have h1 := h.integral_weak_comp_eq_zero measurableSet_ball F.continuous hF
    (P := fun w => beltramiMap (μ w) (p w)) (fun w v => beltramiMap_apply v) hf hc θ.contDiff
    θ.hasCompactSupport hθr (fun w hw z hz => ?_) v
  · set H : ℂ → ℂ := fun w => ∑ i, fderiv ℝ f (F w, y w i)
      (v, y' w i (beltramiInverse (μ w) (p w) v))
    have hH : ∀ w, F w ∉ A → ∀ z, fderiv ℝ f (F w, z) = 0 := fun w hw z =>
      fderiv_of_notMem_tsupport ℝ fun h => hw ⟨_, h, rfl⟩
    calc _ = ∫ x, H (F.symm x) := by
          simp only [H, F.apply_symm_apply]
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [fderiv_of_notMem_tsupport ℝ fun h => hx (hs h).1, zero_apply]
      _ = ∫ w, H w ∂(volume.map F.symm) :=
          (F.symm.measurableEmbedding.integral_map H).symm
      _ = ∫ w, (ENNReal.ofReal (‖p w‖ ^ 2 - ‖μ w * p w‖ ^ 2)).toReal • H w := by
          rw [IsNormalisedQC.map_symm_eq_withDensity h₀ h₁ hμ.aestronglyMeasurable (.of_forall hμk)
            hF0 hF1 hF, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
              (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      _ = _ := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 r) fun w hw => ?_]
          · refine setIntegral_congr_fun measurableSet_ball fun w _ => ?_
            by_cases hw : F w ∈ A
            · simp only [H, hθ1 w (hAw w hw), ofReal_one, one_mul,
                ENNReal.toReal_ofReal (IsNormalisedQC.jacobian_nonneg h₁ (hμk w)), Finset.smul_sum,
                adjugate_beltramiMap (hμk w) h₁ (hp0 w), ← real_smul, map_smul,
                beltramiMap_beltramiInverse (hμk w) h₁ (hp0 w), ← Prod.smul_mk]
              rw [norm_mul]
              ring_nf
            · simp [H, hH w hw]
          · have h2 : F w ∉ A := fun h => hw (ball_subset_ball hρ.2.le (hAw w h))
            simp [H, hH w h2]
      _ = 0 := h1
  · have h2 : fderiv ℝ θ =ᶠ[𝓝 w] 0 := by
      filter_upwards [isOpen_ball.mem_nhds (hAw w ⟨_, hz, rfl⟩)] with x hx
      have h3 : θ =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [isOpen_ball.mem_nhds hx] with z hz using hθ1 z hz
      rw [h3.fderiv_eq]
      simp
    exact notMem_tsupport_iff_eventuallyEq.2 h2 hw

/-- **Quasiconformal changes** of the variable. -/
theorem IsManyValued.exists_quasiconformal (h : IsManyValued K (ball 0 r) g a c y y') (hr : 0 < r)
    (h₀ : 0 ≤ k) (h₁ : k < 1) (hμ : Measurable μ) (hμk : ∀ w, ‖μ w‖ ≤ k) (hp : Measurable p)
    (hp0 : ∀ w, p w ≠ 0) (hF0 : F 0 = 0) (hF1 : F 1 = 1)
    (hF : HasWeakWirtinger F p fun w => μ w * p w)
    (hmaps : MapsTo F.symm (ball 0 r₁) (ball 0 r)) :
    ∃ (K₁ : ℝ) (g₁ : ℂ → ℝ) (c₁ : ℂ → ℂ → ℂ →L[ℝ] ℂ) (y₁' : ℂ → Fin N → ℂ →L[ℝ] ℂ),
      IsManyValued K₁ (ball 0 r₁) g₁ (fun x z => (beltramiMap (μ (F.symm x)) (p (F.symm x))).comp
        ((a (F.symm x) z).comp (beltramiInverse (μ (F.symm x)) (p (F.symm x))))) c₁
          (fun x => y (F.symm x)) y₁' := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.isFibred.norm_le 0 0)
  have hk : 0 ≤ (1 + k) / (1 - k) * K := mul_nonneg (div_nonneg (by linarith) (by linarith)) hK
  have hqc : IsNormalisedQC k F :=
    ⟨hF0, hF1, μ, p, hμ.aestronglyMeasurable, .of_forall hμk, hF⟩
  have hq := hqc.quasiMeasurePreserving_symm h₀ h₁
  obtain ⟨δ, hδ, he⟩ := h.exists_integral_le
  obtain ⟨C, β, hC, hβ, hCβ⟩ := exists_lintegral_quasiconformal_le hK h₀ h₁ hμ hμk hp hp0 hF0 hF1 hF
    h.measurable_bound hmaps hδ he
  refine ⟨(1 + k) / (1 - k) * K + C, fun x => g (F.symm x) * ((1 - k) * ‖p (F.symm x)‖)⁻¹,
    fun x z => (c (F.symm x) z).comp (beltramiInverse (μ (F.symm x)) (p (F.symm x))),
    fun x i => (y' (F.symm x) i).comp (beltramiInverse (μ (F.symm x)) (p (F.symm x))),
    (h.isFibred.quasiconformal h₁ hμ hμk hp hp0 F.symm.continuous.measurable).mono
      (le_add_of_nonneg_right hC),
    fun φ hφ => (h.continuousOn φ hφ).comp F.symm.continuous.continuousOn hmaps, fun φ hφ => ?_,
    fun f hf hc hs v => h.integral_quasiconformal_eq_zero hr h₀ h₁ hμ hμk hp hp0 hF0 hF1 hF hmaps hf
      hc hs v, ?_, ?_, ?_, β, hβ, fun x s hs => (hCβ x s hs).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hk) (by positivity)))⟩
  · have h1 : ∀ φ : ℂ → (ℂ →L[ℝ] ℂ) → ℂ, (Continuous fun p : ℂ × (ℂ →L[ℝ] ℂ) => φ p.1 p.2) →
        AEStronglyMeasurable (fun x => ∑ i, φ (y (F.symm x) i) (y' (F.symm x) i))
          (volume.restrict (ball 0 r₁)) := fun φ hφ =>
      (h.measurable φ hφ).comp_quasiMeasurePreserving (hq.restrict hmaps)
    have h2 : AEStronglyMeasurable (fun x => beltramiInverse (μ (F.symm x)) (p (F.symm x)))
        (volume.restrict (ball 0 r₁)) := by
      have m1 := hμ.comp F.symm.continuous.measurable
      have m2 := hp.comp F.symm.continuous.measurable
      simp only [Function.comp_def] at m1 m2
      have m3 : Measurable fun x => (1 - μ (F.symm x) * conj (μ (F.symm x)))⁻¹ := by fun_prop
      have m4 : Measurable fun x => μ (F.symm x) * conj (p (F.symm x))⁻¹ := by fun_prop
      exact (m3.stronglyMeasurable.smul ((m2.inv.stronglyMeasurable.smul_const _).sub
        (m4.stronglyMeasurable.smul_const _))).aestronglyMeasurable
    have h3 : Continuous fun q : (ℂ →L[ℝ] ℂ) × ℂ × (ℂ →L[ℝ] ℂ) => (q.2.1, q.2.2.comp q.1) := by
      fun_prop
    exact aestronglyMeasurable_sum h1 h2 (H := fun Q z L => φ z (L.comp Q)) (hφ.comp h3)
  · filter_upwards [hq.ae h.apply_eq] with x hx hxr i v
    simp only [ContinuousLinearMap.comp_apply]
    rw [beltramiInverse_beltramiMap (hμk _) h₁ (hp0 _)]
    exact hx (hmaps hxr) i _
  · filter_upwards [hq.ae h.norm_le] with x hx hxr i
    have h1 := hx (hmaps hxr) i
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h1
      (norm_beltramiInverse_le (hμk _) h₁ (hp0 _)) (norm_nonneg _) ((norm_nonneg _).trans h1))
  · have h1 := h.measurable_bound
    have h2 := F.symm.continuous.measurable
    fun_prop

end EmbeddedContact
