/-
The a priori estimate of the Cauchy-Riemann operator on windows of the strip.
-/
import Canon.Lemmas.FloerAnalysis.LP.StripEstimate

/-!
# The a priori estimate on windows of the strip

## Main results

* `FloerAnalysis.LP.strip_estimate_window`: the partial derivatives on `[0, 1] × [T, T + 1]` are
  bounded by the perturbed Cauchy-Riemann operator and the map on `[0, 1] × [T - 1, T + 2]`, with
  a constant that does not depend on `T`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace FloerAnalysis.LP

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [CompleteSpace V]

/-- The norm on a set of a function that vanishes off a smaller one is the norm on that one. -/
theorem eLpNorm_restrict_of_eq_zero {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] {f : α → E} {U S : Set α} {q : ℝ≥0∞} (hU : MeasurableSet U)
    (hS : MeasurableSet S) (hUS : U ⊆ S) (hf : ∀ x ∈ S, x ∉ U → f x = 0) :
    eLpNorm f q (μ.restrict S) = eLpNorm f q (μ.restrict U) := by
  have h : f =ᵐ[μ.restrict S] U.indicator f := by
    filter_upwards [ae_restrict_mem hS] with x hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hf x hx h]
  rw [eLpNorm_congr_ae h, eLpNorm_indicator_eq_eLpNorm_restrict hU,
    Measure.restrict_restrict hU, inter_eq_left.2 hUS]

/-- A cutoff that is `1` on `[0, 1]` and `0` off `[-1/2, 3/2]`, with bounded derivative. -/
theorem exists_window_cutoff :
    ∃ (ρ : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ ρ ∧ (∀ t ∈ Icc (0 : ℝ) 1, ρ t = 1) ∧
      (∀ t ∉ Icc (-(1 / 2) : ℝ) (3 / 2), ρ t = 0) ∧ ∀ t, |ρ t| ≤ c ∧ |deriv ρ t| ≤ c := by
  set ρ : ℝ → ℝ :=
    fun t => Real.smoothTransition (2 * t + 1) * Real.smoothTransition (3 - 2 * t) with hρdef
  have hρ : ContDiff ℝ ∞ ρ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hzero : ∀ t ∉ Icc (-(1 / 2) : ℝ) (3 / 2), ρ t = 0 := fun t ht => by
    rcases not_and_or.1 ht with h | h
    · simp [hρdef, Real.smoothTransition.zero_of_nonpos
        (show 2 * t + 1 ≤ 0 by linarith [not_le.1 h])]
    · simp [hρdef, Real.smoothTransition.zero_of_nonpos
        (show 3 - 2 * t ≤ 0 by linarith [not_le.1 h])]
  have hsupp : HasCompactSupport (deriv ρ) :=
    (HasCompactSupport.intro (isCompact_Icc (a := (-(1 / 2) : ℝ)) (b := 3 / 2)) hzero).deriv
  obtain ⟨c, hc⟩ :=
    ((hρ.of_le (by simp)).continuous_deriv le_rfl).bounded_above_of_compact_support hsupp
  refine ⟨ρ, max c 1, hρ, fun t ht => ?_, hzero, fun t => ⟨?_, ?_⟩⟩
  · simp [hρdef, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * t + 1 by linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 2 * t by linarith [ht.2])]
  · refine le_trans ?_ (le_max_right c 1)
    rw [hρdef, abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _))]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · exact (hc t).trans (le_max_left c 1)

/-- **The a priori estimate on a window of the strip**, for `∂/∂s + J ∂/∂t + A` with `J` within
`ε` of `i` and `A` bounded by `a` on the window. -/
theorem strip_estimate_window {R : Set V} (hR₀ : (0 : V) ∈ R)
    (hR : ∀ (r : ℝ), ∀ v ∈ R, r • v ∈ R) {q : ℝ≥0∞} (hq : 1 ≤ q) {C : ℝ≥0}
    (hhalf : ∀ v v₁ v₂ : ℝ × ℝ → V, ContinuousOn v (Ici 0 ×ˢ univ) →
      MemLp v q (volume.restrict (Ici 0 ×ˢ univ)) → MemLp v₁ q (volume.restrict (Ici 0 ×ˢ univ)) →
      MemLp v₂ q (volume.restrict (Ici 0 ×ˢ univ)) →
      HasWeakPartial (Ici 0 ×ˢ univ) (1, 0) v v₁ → HasWeakPartial (Ici 0 ×ˢ univ) (0, 1) v v₂ →
      (∀ t, v (0, t) ∈ R) →
      eLpNorm (fun x => (v₁ x, v₂ x)) q (volume.restrict (Ici 0 ×ˢ univ)) ≤
        C * eLpNorm (fun x => v₁ x + Complex.I • v₂ x) q (volume.restrict (Ici 0 ×ˢ univ)))
    {N M : Fin 2 → ℝ → V →L[ℝ] V} {b : ℝ} (hN : ∀ j, ContDiff ℝ ∞ (N j))
    (hcomm : ∀ j t v, N j t (Complex.I • v) = Complex.I • N j t v)
    (hMN : ∀ j t v, M j t (N j t v) = v)
    (hb : ∀ j t, ‖N j t‖ ≤ b ∧ ‖deriv (N j) t‖ ≤ b ∧ ‖M j t‖ ≤ b) {a : ℝ} (ha : 0 ≤ a) :
    ∃ ε > 0, ∃ K : ℝ≥0, ∀ (T : ℝ) (J A : ℝ × ℝ → V →L[ℝ] V) (u us ut : ℝ × ℝ → V),
      ContinuousOn J (Icc 0 1 ×ˢ Icc (T - 1) (T + 2)) →
      ContinuousOn A (Icc 0 1 ×ˢ Icc (T - 1) (T + 2)) →
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (T - 1) (T + 2), ∀ v,
        ‖J p v - Complex.I • v‖ ≤ ε * ‖v‖) →
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (T - 1) (T + 2), ‖A p‖ ≤ a) →
      ContinuousOn u (Icc 0 1 ×ˢ Icc (T - 1) (T + 2)) →
      MemLp us q (volume.restrict (Icc 0 1 ×ˢ Icc (T - 1) (T + 2))) →
      MemLp ut q (volume.restrict (Icc 0 1 ×ˢ Icc (T - 1) (T + 2))) →
      HasWeakPartial (Icc 0 1 ×ˢ Icc (T - 1) (T + 2)) (1, 0) u us →
      HasWeakPartial (Icc 0 1 ×ˢ Icc (T - 1) (T + 2)) (0, 1) u ut →
      (∀ t ∈ Icc (T - 1) (T + 2), N 0 t (u (0, t)) ∈ R ∧ N 1 t (u (1, t)) ∈ R) →
      eLpNorm (fun p => (us p, ut p)) q (volume.restrict (Icc 0 1 ×ˢ Icc T (T + 1))) ≤
        K * (eLpNorm (fun p => us p + J p (ut p) + A p (u p)) q
            (volume.restrict (Icc 0 1 ×ˢ Icc (T - 1) (T + 2))) +
          eLpNorm u q (volume.restrict (Icc 0 1 ×ˢ Icc (T - 1) (T + 2)))) := by
  obtain ⟨ε, hε, K, hK⟩ := strip_estimate_perturbed hq hhalf hN hcomm hMN hb ha
  obtain ⟨ρ, c, hρ, hρ1, hρ0, hc⟩ := exists_window_cutoff
  refine ⟨ε, hε, K * (‖c‖₊ + ‖c * (1 + ε)‖₊ + ‖c‖₊),
    fun T J A u us ut hJ hA hJε hAa hu hmus hmut hus hut hubc => ?_⟩
  set U : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (T - 1) (T + 2)
  set S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ univ with hS
  have hUc : IsCompact U := isCompact_Icc.prod isCompact_Icc
  have hmU : MeasurableSet U := measurableSet_Icc.prod measurableSet_Icc
  have hmS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hUS : U ⊆ S := prod_mono subset_rfl (subset_univ _)
  have hmu : MemLp u q (volume.restrict U) := by
    obtain ⟨B, hB⟩ := hUc.exists_bound_of_continuousOn hu
    have : Fact (volume U < ⊤) := ⟨hUc.measure_lt_top⟩
    exact MemLp.of_bound (hu.aestronglyMeasurable hmU) B
      ((ae_restrict_mem hmU).mono fun p hp => hB p hp)
  set σ : ℝ × ℝ → ℝ := fun p => ρ (p.2 - T) with hσdef
  have hσ : ContDiff ℝ ∞ σ := hρ.comp (contDiff_snd.sub contDiff_const)
  have hσd : ∀ (p : ℝ × ℝ) (e : ℝ × ℝ), fderiv ℝ σ p e = deriv ρ (p.2 - T) * e.2 := fun p e => by
    have h : HasFDerivAt σ (deriv ρ (p.2 - T) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      ((hρ.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt p
        ((hasFDerivAt_snd (p := p)).sub_const T)
    simp [h.fderiv]
  set Z : Set (ℝ × ℝ) := univ ×ˢ Icc (T - 1 / 2) (T + 3 / 2)
  have hσZ : ∀ p ∉ Z, σ p = 0 := fun p hp => hρ0 _ fun h =>
    hp ⟨mem_univ _, by linarith [h.1], by linarith [h.2]⟩
  have hσU : ∀ p ∈ S, p ∉ U → σ p = 0 ∧ deriv ρ (p.2 - T) = 0 := fun p hp hpU => by
    have h : p.2 < T - 1 ∨ T + 2 < p.2 := by
      by_contra h
      push Not at h
      exact hpU ⟨hp.1, h⟩
    refine ⟨hσZ p fun hZ => by rcases h with h | h <;> linarith [hZ.2.1, hZ.2.2],
      (Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const _ _)⟩
    filter_upwards [(isClosed_Icc (a := (-(1 / 2) : ℝ)) (b := 3 / 2)).isOpen_compl.mem_nhds
      (x := p.2 - T) fun hI => by rcases h with h | h <;> linarith [hI.1, hI.2]] with y hy
      using hρ0 y hy
  have hKU : Z ∩ interior S ⊆ interior U := fun p hp => by
    simp only [U, Z, hS, interior_prod_eq, interior_Icc, interior_univ, mem_inter_iff, mem_prod,
      mem_Ioo, mem_Icc, mem_univ, true_and, and_true] at hp ⊢
    exact ⟨hp.2, by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hZc : IsClosed Z := isClosed_univ.prod isClosed_Icc
  set v : ℝ × ℝ → V := fun p => σ p • u p
  set vs : ℝ × ℝ → V := fun p => σ p • us p
  set vt : ℝ × ℝ → V := fun p => σ p • ut p + deriv ρ (p.2 - T) • u p
  have hvs : HasWeakPartial S (1, 0) v vs :=
    (hasWeakPartial_smul hmS hUS hZc hKU hσ hσZ (hmu.locallyIntegrable hq) hus).congr .rfl
      (.of_eq (funext fun p => by simp [vs, hσd]))
  have hvt : HasWeakPartial S (0, 1) v vt :=
    (hasWeakPartial_smul hmS hUS hZc hKU hσ hσZ (hmu.locallyIntegrable hq) hut).congr .rfl
      (.of_eq (funext fun p => by simp [vt, hσd]))
  have hzv : ∀ p ∈ S, p ∉ U → v p = 0 ∧ vs p = 0 ∧ vt p = 0 := fun p hp hpU => by
    simp [v, vs, vt, (hσU p hp hpU).1, (hσU p hp hpU).2]
  have hmem : ∀ {f : ℝ × ℝ → V}, (∀ p ∈ S, p ∉ U → f p = 0) →
      MemLp f q (volume.restrict U) → MemLp f q (volume.restrict S) := by
    intro f hf h
    refine ((memLp_indicator_iff_restrict hmU (f := f)).2 ?_).ae_eq ?_
    · rwa [Measure.restrict_restrict hmU, inter_eq_left.2 hUS]
    · filter_upwards [ae_restrict_mem hmS] with x hx
      by_cases h' : x ∈ U
      · rw [indicator_of_mem h']
      · rw [indicator_of_notMem h', hf x hx h']
  have hsm : ∀ {r : ℝ × ℝ → ℝ} {f : ℝ × ℝ → V}, Continuous r → (∀ p, |r p| ≤ c) →
      MemLp f q (volume.restrict U) → MemLp (fun p => r p • f p) q (volume.restrict U) :=
    fun hr hrc hf => hf.of_le_mul (c := c) (hr.aestronglyMeasurable.smul hf.1)
      (.of_forall fun p => by rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hrc p)
  have hρ'c : Continuous fun p : ℝ × ℝ => deriv ρ (p.2 - T) :=
    ((hρ.of_le (by simp)).continuous_deriv le_rfl).comp (continuous_snd.sub continuous_const)
  have hmv := hmem (fun p hp h => (hzv p hp h).1) (hsm hσ.continuous (fun p => (hc _).1) hmu)
  have hmvs := hmem (fun p hp h => (hzv p hp h).2.1) (hsm hσ.continuous (fun p => (hc _).1) hmus)
  have hmvt := hmem (fun p hp h => (hzv p hp h).2.2)
    ((hsm hσ.continuous (fun p => (hc _).1) hmut).add (hsm hρ'c (fun p => (hc _).2) hmu))
  have hvc : ContinuousOn v S := by
    refine ContinuousOn.mono (s := U ∪ (S ∩
      {p | p.2 ≤ T - 1 ∨ T + 2 ≤ p.2})) ?_ fun p hp => ?_
    · refine ContinuousOn.union_of_isClosed (hσ.continuous.continuousOn.smul hu)
        ((continuousOn_const (c := (0 : V))).congr ?_) hUc.isClosed
        ((isClosed_Icc.prod isClosed_univ).inter
          ((isClosed_le continuous_snd continuous_const).union
            (isClosed_le continuous_const continuous_snd)))
      rintro p ⟨-, hp⟩
      have : σ p = 0 := hσZ p fun hZ => by
        rcases hp with h | h <;> linarith [hZ.2.1, hZ.2.2]
      simp [v, this]
    · by_cases h : p ∈ U
      · exact .inl h
      · refine .inr ⟨hp, ?_⟩
        by_contra hn
        simp only [mem_ofPred_eq, not_or, not_le] at hn
        exact h ⟨hp.1, hn.1.le, hn.2.le⟩
  set π : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, max (T - 1) (min (T + 2) p.2))
  have hπc : Continuous π := by fun_prop
  have hπS : MapsTo π S U := fun p hp =>
    ⟨hp.1, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hπU : ∀ p ∈ U, π p = p := fun p hp => by
    simp [π, min_eq_right hp.2.2, max_eq_right hp.2.1]
  have hbd : ∀ t, N 0 t (v (0, t)) ∈ R ∧ N 1 t (v (1, t)) ∈ R := fun t => by
    simp only [v, map_smul]
    by_cases ht : t ∈ Icc (T - 1) (T + 2)
    · exact ⟨hR _ _ (hubc t ht).1, hR _ _ (hubc t ht).2⟩
    · have h0 := hσU (0, t) ⟨by simp, mem_univ _⟩ fun h => ht h.2
      have h1 := hσU (1, t) ⟨by simp, mem_univ _⟩ fun h => ht h.2
      simp [h0.1, h1.1, hR₀]
  have hmain := hK (J ∘ π) (A ∘ π) (hJ.comp hπc.continuousOn hπS) (hA.comp hπc.continuousOn hπS)
    (fun p hp => hJε _ (hπS hp)) (fun p hp => hAa _ (hπS hp)) v vs vt hvc hmv hmvs hmvt hvs hvt
    hbd
  have hJut : AEStronglyMeasurable (fun p => us p + J p (ut p) + A p (u p)) (volume.restrict U) :=
    (hmus.1.add (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hJ.aestronglyMeasurable hmU).prodMk hmut.1))).add
      ((hA.clm_apply hu).aestronglyMeasurable hmU)
  rw [eLpNorm_restrict_of_eq_zero hmU hmS hUS
      (f := fun p => vs p + (J ∘ π) p (vt p) + (A ∘ π) p (v p))
      fun p hp h => by simp [hzv p hp h],
    eLpNorm_restrict_of_eq_zero hmU hmS hUS (f := v) fun p hp h => (hzv p hp h).1] at hmain
  have hop : eLpNorm (fun p => vs p + (J ∘ π) p (vt p) + (A ∘ π) p (v p)) q (volume.restrict U) ≤
      ‖c‖ₑ * eLpNorm (fun p => us p + J p (ut p) + A p (u p)) q (volume.restrict U) +
        ‖c * (1 + ε)‖ₑ * eLpNorm u q (volume.restrict U) := by
    refine eLpNorm_le_add_of_norm_le hq hJut hmu.1 ?_
    filter_upwards [ae_restrict_mem hmU] with p hp
    have e : vs p + (J ∘ π) p (vt p) + (A ∘ π) p (v p) =
        σ p • (us p + J p (ut p) + A p (u p)) + deriv ρ (p.2 - T) • J p (u p) := by
      simp only [vs, vt, v, Function.comp_apply, hπU p hp, map_add, map_smul, smul_add]
      abel
    have hJn : ‖J p (u p)‖ ≤ (1 + ε) * ‖u p‖ := by
      calc ‖J p (u p)‖ = ‖(J p (u p) - Complex.I • u p) + Complex.I • u p‖ := by
            rw [sub_add_cancel]
        _ ≤ ε * ‖u p‖ + ‖u p‖ := (norm_add_le _ _).trans
            (add_le_add (hJε p hp _) (by rw [norm_smul, Complex.norm_I, one_mul]))
        _ = _ := by ring
    rw [e, mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
    · gcongr
      exact (hc _).1
    · exact mul_le_mul (hc _).2 hJn (norm_nonneg _) ((abs_nonneg _).trans (hc 0).1)
  have hv : eLpNorm v q (volume.restrict U) ≤ ‖c‖ₑ * eLpNorm u q (volume.restrict U) := by
    refine (eLpNorm_le_add_of_norm_le (c₁ := c) (c₂ := 0) (f := v) hq hmu.1 hmu.1
      (.of_forall fun p => ?_)).trans (by simp)
    simp only [v, norm_smul, Real.norm_eq_abs, zero_mul, add_zero]
    gcongr
    exact (hc _).1
  calc eLpNorm (fun p => (us p, ut p)) q (volume.restrict (Icc 0 1 ×ˢ Icc T (T + 1)))
      = eLpNorm (fun p => (vs p, vt p)) q (volume.restrict (Icc 0 1 ×ˢ Icc T (T + 1))) := by
        refine eLpNorm_congr_ae ?_
        have hint : ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc T (T + 1))),
            p.2 ∈ Ioo T (T + 1) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          refine (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioo)).2
            (.of_forall fun _ => ?_)
          rw [← restrict_Ioo_eq_restrict_Icc]
          exact ae_restrict_mem measurableSet_Ioo
        filter_upwards [hint] with p hp
        have h1 : σ p = 1 := hρ1 _ ⟨by linarith [hp.1], by linarith [hp.2]⟩
        have h0 : deriv ρ (p.2 - T) = 0 := by
          have hI : Ioo (0 : ℝ) 1 ∈ nhds (p.2 - T) :=
            Ioo_mem_nhds (by linarith [hp.1]) (by linarith [hp.2])
          refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_).trans (deriv_const _ _)
          filter_upwards [hI] with y hy using hρ1 y ⟨hy.1.le, hy.2.le⟩
        simp [vs, vt, h1, h0]
    _ ≤ eLpNorm (fun p => (vs p, vt p)) q (volume.restrict S) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono (prod_mono subset_rfl (subset_univ _)) le_rfl)
    _ ≤ _ := by
        refine hmain.trans ((mul_le_mul_right (add_le_add hop hv) _).trans ?_)
        generalize eLpNorm (fun p => us p + J p (ut p) + A p (u p)) q (volume.restrict U) = X
        generalize eLpNorm u q (volume.restrict U) = Y
        simp only [enorm_eq_nnnorm, ENNReal.coe_add, ENNReal.coe_mul]
        calc _ ≤ (K : ℝ≥0∞) * ((‖c‖₊ : ℝ≥0∞) * (X + Y) +
              (‖c * (1 + ε)‖₊ : ℝ≥0∞) * (X + Y) + (‖c‖₊ : ℝ≥0∞) * (X + Y)) := by
              gcongr <;> simp
          _ = _ := by ring

end FloerAnalysis.LP
