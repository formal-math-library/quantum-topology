/-
One step of the proof that thick holomorphic curves are flat.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.FlatForm
import Canon.Lemmas.EmbeddedContact.ThickCurve.Monotone

/-!
# One step of flatness for thick curves

A thick curve near a simple holomorphic disc is flat at all scales larger than a given one. Then it
is flatter at the given scale. The curve, extended by zero, is a closed form over a disc; its mass
is bounded by monotonicity, and so are the errors in its positivity.

## Main results

* `EmbeddedContact.IsThickCurve.isNearlyPositive`: a thick curve is nearly positive.
* `EmbeddedContact.exists_isFlatForm`: thick curves in a cone.
* `EmbeddedContact.exists_flat_step`: one step of flatness.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Real

noncomputable section

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K ε r δ : ℝ} {Z : Set (ℂ × ℂ)}
  {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}

/-- A thick curve is integrable. -/
theorem IsThickCurve.integrableOn (hτ : IsThickCurve J K ε (ball 0 r) Z τ) :
    IntegrableOn τ (ball 0 r) :=
  .of_bound measure_ball_lt_top
    (hτ.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_ball) (K / ε ^ 2)
    ((ae_restrict_iff' measurableSet_ball).2 (.of_forall fun p hp => hτ.norm_le p hp))

/-- **The mass** in balls about the origin. -/
theorem exists_setIntegral_ball_le {K : ℝ} (hK : 0 ≤ K) : ∃ r M C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ M ∧
    0 < C ∧ ∀ {J ε Z τ}, 0 < ε → IsNearlyStandard J K (ball 0 r) →
      IsThickCurve J K ε (ball 0 r) Z τ → ∫ p in ball 0 r, ‖τ p‖ ≤ K → ∀ {s}, C * ε ≤ s →
        s ≤ r / 4 → ∫ p in ball 0 s, ‖τ p‖ ≤ M * s ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_integral_norm_le K
  have hr : 0 < min 1 C⁻¹ := by positivity
  refine ⟨min 1 C⁻¹, C * K / (min 1 C⁻¹ / 4) ^ 2, C, hr, min_le_left _ _, by positivity, hC,
    fun {J ε Z τ} hε hJ hτ hK s hs hsr => ?_⟩
  have hs0 : 0 < s := (mul_pos hC hε).trans_le hs
  have h1 := h J ε _ Z τ hε hJ hτ 0 s (min 1 C⁻¹ / 4) hs hsr
    (by linarith [min_le_right 1 C⁻¹]) (closedBall_subset_ball (by linarith))
  rw [div_le_iff₀ (by positivity)] at h1
  refine h1.trans ?_
  gcongr
  exact (setIntegral_mono_set hτ.integrableOn.norm (.of_forall fun _ => norm_nonneg _)
    (ball_subset_ball (by linarith)).eventuallyLE).trans hK

/-- A thick curve is nearly positive for the standard structure near points where `J` is this
structure. -/
theorem IsThickCurve.isNearlyPositive (hJ : IsNearlyStandard J K (ball 0 r)) {q : ℂ × ℂ}
    (hq : q ∈ ball 0 r) (hJq : ∀ x, J q x = I • x) (hτ : IsThickCurve J K ε (ball 0 r) Z τ)
    {p : ℂ × ℂ} (hp : p ∈ ball 0 r) :
    IsNearlyPositive (τ p) (K / ε + 3 * K * ‖p - q‖ * ‖τ p‖) := by
  have hD (x : ℂ × ℂ) : ‖J p x - I • x‖ ≤ K * ‖p - q‖ * ‖x‖ := by
    have h1 := (J p - J q).le_of_opNorm_le (hJ.norm_sub_le p q hp hq) x
    rwa [sub_apply, hJq] at h1
  have hI (x : ℂ × ℂ) : ‖I • x‖ = ‖x‖ := by rw [norm_smul, norm_I, one_mul]
  have hT := norm_nonneg (τ p)
  constructor
  · intro x y
    have h1 : (τ p) ![I • x, I • y] - (τ p) ![x, y] = ((τ p) ![J p x, J p y] - (τ p) ![x, y]) -
        (τ p) ![J p x - I • x, J p y] - (τ p) ![I • x, J p y - I • y] := by
      simp only [← twoForm_apply, map_sub, LinearMap.sub_apply]
      ring
    have h2 := abs_twoForm_le (τ p) (J p x - I • x) (J p y)
    have h3 := abs_twoForm_le (τ p) (I • x) (J p y - I • y)
    have h4 : ‖J p y‖ ≤ 2 * ‖y‖ := by
      have := norm_le_norm_sub_add (J p y) (I • y)
      have := hJ.norm_sub_smul_le p hp y
      rw [hI] at *
      linarith [norm_nonneg y]
    rw [h1]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (hτ.abs_sub_le p hp x y) _))
      _).trans ?_
    have h5 : ‖τ p‖ * ‖J p x - I • x‖ * ‖J p y‖ ≤ ‖τ p‖ * (K * ‖p - q‖ * ‖x‖) * (2 * ‖y‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hD x) hT) h4 (norm_nonneg _)
        (mul_nonneg hT ((norm_nonneg _).trans (hD x)))
    have h6 : ‖τ p‖ * ‖I • x‖ * ‖J p y - I • y‖ ≤ ‖τ p‖ * ‖x‖ * (K * ‖p - q‖ * ‖y‖) := by
      have := hD y
      rw [hI]
      gcongr
    linarith
  · intro x
    have h1 : (τ p) ![x, I • x] = (τ p) ![x, J p x] - (τ p) ![x, J p x - I • x] := by
      simp only [← twoForm_apply, map_sub]
      ring
    have h2 := (le_abs_self _).trans (abs_twoForm_le (τ p) x (J p x - I • x))
    have h3 : ‖τ p‖ * ‖x‖ * ‖J p x - I • x‖ ≤ ‖τ p‖ * ‖x‖ * (K * ‖p - q‖ * ‖x‖) := by
      have := hD x
      gcongr
    have h4 := hτ.neg_le p hp x
    have h5 : 0 ≤ ‖τ p‖ * ‖x‖ * (K * ‖p - q‖ * ‖x‖) :=
      mul_nonneg (by positivity) ((norm_nonneg _).trans (hD x))
    rw [h1]
    linarith

/-- A thick curve near a horizontal disc, extended by zero. -/
theorem IsThickCurve.isStripForm (hτ : IsThickCurve J K ε (ball 0 r) Z τ)
    (hδ : ∀ p ∈ Z ∩ ball 0 r, ‖p.2‖ ≤ δ) (hr : δ < r) :
    IsStripForm ((ball 0 r).indicator τ) r δ := by
  have h0 {p : ℂ × ℂ} (hp : δ < ‖p.2‖) : (ball 0 r).indicator τ p = 0 := by
    by_cases h1 : p ∈ ball 0 r
    · rw [indicator_of_mem h1]
      exact hτ.eq_zero p h1 fun h2 => (hδ p ⟨h2, h1⟩).not_gt hp
    · exact indicator_of_notMem h1 _
  have h1 {p : ℂ × ℂ} (hp : p ∈ ball 0 r) : (ball 0 r).indicator τ =ᶠ[𝓝 p] τ := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq using indicator_of_mem hq _
  have h2 {p : ℂ × ℂ} (hp : p.1 ∈ ball 0 r) (hp' : p ∉ ball 0 r) :
      (ball 0 r).indicator τ =ᶠ[𝓝 p] 0 := by
    have h3 : δ < ‖p.2‖ := by
      refine hr.trans_le (not_lt.1 fun h => hp' ?_)
      rw [mem_ball_zero_iff] at hp ⊢
      exact max_lt hp h
    filter_upwards [continuous_snd.norm.continuousAt.eventually (lt_mem_nhds h3)] with q hq
      using h0 hq
  refine ⟨fun p hp => ContDiffAt.contDiffWithinAt ?_, fun {p} hp => ?_, h0⟩
  · by_cases h3 : p ∈ ball 0 r
    · exact (hτ.contDiffOn.contDiffAt (isOpen_ball.mem_nhds h3)).congr_of_eventuallyEq (h1 h3)
    · exact contDiffAt_const.congr_of_eventuallyEq (h2 hp.1 h3)
  · by_cases h3 : p ∈ ball 0 r
    · rw [(h1 h3).extDeriv_eq, hτ.extDeriv_eq_zero p h3]
    · rw [(h2 hp h3).extDeriv_eq]
      simpa using extDeriv_smul (x := p) (0 : ℝ) τ

/-- Integrals over strips. -/
theorem setIntegral_strip_le {f : ℂ × ℂ → ℝ} (h0 : ∀ p, 0 ≤ f p) {s b : ℝ}
    (hf : IntegrableOn f (ball 0 b)) (h : ∀ p : ℂ × ℂ, ‖p.1‖ < s → b ≤ ‖p‖ → f p = 0) :
    ∫ p in ball 0 s ×ˢ univ, f p ≤ ∫ p in ball 0 b, f p := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_ball.prod .univ)
    (inter_subset_left (t := ball 0 b)) fun p hp => h p (mem_ball_zero_iff.1 hp.1.1)
      (not_lt.1 fun h' => hp.2 ⟨hp.1, mem_ball_zero_iff.2 h'⟩)]
  exact setIntegral_mono_set hf (.of_forall h0) inter_subset_right.eventuallyLE

/-- **The error** of a thick curve. -/
theorem exists_thickError {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) : ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
    ∀ {J ε r Z τ} {s₀ : ℝ}, 0 < ε → r ≤ 1 → IsNearlyStandard J K (ball 0 r) →
      (∀ x, J 0 x = I • x) → IsThickCurve J K ε (ball 0 r) Z τ →
      (∀ s, s₀ ≤ s → s ≤ r / 4 → ∫ p in ball 0 s, ‖τ p‖ ≤ M * s ^ 2) →
        ∃ e : ℂ × ℂ → ℝ, Integrable e ∧ (∀ p, 0 ≤ e p) ∧
          (∀ p, IsNearlyPositive ((ball 0 r).indicator τ p) (e p)) ∧
          (∀ p, (ball 0 r).indicator τ p = 0 → e p = 0) ∧
          ∀ s, s₀ ≤ s → C * ε ≤ s → s ≤ r / 8 → ∫ p in ball 0 s, e p ≤ B * s ^ 3 := by
  obtain ⟨C, hv⟩ := exists_volume_le K
  refine ⟨4 * K * |C| * M + 3 * K * M, 1 + |C|, by positivity, by positivity,
    fun {J ε r Z τ s₀} hε hr hJ hJ0 hτ hmass => ?_⟩
  set T := (ball 0 r).indicator τ with hT
  have hTi : Integrable T :=
    IntegrableOn.integrable_indicator (f := τ) hτ.integrableOn measurableSet_ball
  have hTr {p : ℂ × ℂ} (hp : T p ≠ 0) : p ∈ ball 0 r := by
    by_contra h
    exact hp (indicator_of_notMem h _)
  have hO : MeasurableSet {p | T p ≠ 0} := by
    have h1 : {p | T p ≠ 0} = ball 0 r ∩ τ ⁻¹' {0}ᶜ := by
      ext p
      refine ⟨fun h => ⟨hTr h, fun h' => h ?_⟩, fun h h' => h.2 ?_⟩
      · rw [hT, indicator_of_mem (hTr h)]
        exact h'
      · rwa [hT, indicator_of_mem h.1] at h'
    rw [h1]
    exact (hτ.contDiffOn.continuousOn.isOpen_inter_preimage isOpen_ball
      isOpen_compl_singleton).measurableSet
  have hvol : volume {p | T p ≠ 0} < ⊤ := (measure_mono fun p hp => hTr hp).trans_lt
    (measure_ball_lt_top (x := 0) (r := r))
  have h1 : Integrable ({p | T p ≠ 0}.indicator fun _ => K / ε) :=
    (integrable_indicator_iff hO).2 (integrableOn_const hvol.ne)
  have h2 : Integrable fun p => ‖p‖ * ‖T p‖ := by
    refine hTi.norm.mono' (continuous_norm.aestronglyMeasurable.mul
      hTi.norm.aestronglyMeasurable) (.of_forall fun p => ?_)
    rw [norm_mul, norm_norm, norm_norm]
    by_cases hp : T p = 0
    · simp [hp]
    · exact mul_le_of_le_one_left (norm_nonneg _) ((mem_ball_zero_iff.1 (hTr hp)).le.trans hr)
  refine ⟨fun p => {p | T p ≠ 0}.indicator (fun _ => K / ε) p + 3 * K * (‖p‖ * ‖T p‖),
    h1.add (h2.const_mul _),
    fun p => add_nonneg (indicator_nonneg (fun _ _ => by positivity) p) (by positivity),
    fun p => ?_, fun p hp => by simp [hp], fun s hs0 hs hsr => ?_⟩
  · by_cases hp : T p = 0
    · constructor <;> simp [hp]
    · beta_reduce
      rw [indicator_of_mem (show p ∈ {p | T p ≠ 0} from hp)]
      have h3 := hτ.isNearlyPositive hJ (mem_ball_self (pos_of_mem_ball (hTr hp))) hJ0 (hTr hp)
      rw [sub_zero] at h3
      rw [hT, indicator_of_mem (hTr hp)]
      convert h3 using 1
      ring
  · have hball {f : ℂ × ℂ → ℝ} (hf : Integrable f) (h0 : ∀ p, 0 ≤ f p) {a b : ℝ} (hab : a ≤ b) :
        ∫ p in ball 0 a, f p ≤ ∫ p in ball 0 b, f p :=
      setIntegral_mono_set hf.integrableOn (.of_forall h0) (ball_subset_ball hab).eventuallyLE
    have hC0 : 0 ≤ |C| * ε := by positivity
    have hεs : ε ≤ s := by linarith
    have hs' : 0 < s := hε.trans_le hεs
    have hCs : C * ε ≤ s := by
      have : C * ε ≤ |C| * ε := by gcongr; exact le_abs_self C
      linarith
    have hTτ {a : ℝ} (ha : a ≤ r) : ∫ p in ball 0 a, ‖T p‖ = ∫ p in ball 0 a, ‖τ p‖ :=
      setIntegral_congr_fun measurableSet_ball fun p hp => by
        simp only [hT, indicator_of_mem (ball_subset_ball ha hp)]
    rw [integral_add h1.integrableOn (h2.const_mul _).integrableOn, setIntegral_indicator hO,
      setIntegral_const, integral_const_mul, smul_eq_mul]
    have h3 : volume.real (ball 0 s ∩ {p | T p ≠ 0}) ≤ |C| * ε ^ 2 * (M * (2 * s) ^ 2) := by
      have h4 := hv J ε _ Z τ hε hτ 0 s hs'.le (closedBall_subset_ball (by linarith))
      have h5 : ball 0 s ∩ {p | T p ≠ 0} ⊆ Z ∩ ball 0 s := by
        refine fun p hp => ⟨by_contra fun hpZ => hp.2 ?_, hp.1⟩
        rw [hT, indicator_of_mem (hTr hp.2)]
        exact hτ.eq_zero p (hTr hp.2) hpZ
      refine (measureReal_mono h5 ((measure_mono inter_subset_right).trans_lt
        measure_ball_lt_top).ne).trans (h4.trans ?_)
      have h6 : ∫ q in ball 0 (s + C * ε), ‖τ q‖ ≤ M * (2 * s) ^ 2 := by
        rw [← hTτ (by linarith)]
        refine (hball hTi.norm (fun _ => norm_nonneg _) (b := 2 * s) (by linarith)).trans ?_
        rw [hTτ (by linarith)]
        exact hmass (2 * s) (by linarith) (by linarith)
      have h7 : 0 ≤ ∫ q in ball 0 (s + C * ε), ‖τ q‖ := integral_nonneg fun _ => norm_nonneg _
      gcongr
      exact le_abs_self C
    have h4 : ∫ p in ball 0 s, ‖p‖ * ‖T p‖ ≤ s * (M * s ^ 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hmass s hs0 (by linarith)) hs'.le)
      rw [← hTτ (by linarith), ← integral_const_mul]
      refine setIntegral_mono_on h2.integrableOn (hTi.norm.integrableOn.const_mul s)
        measurableSet_ball fun p hp => ?_
      gcongr
      exact (mem_ball_zero_iff.1 hp).le
    calc _ ≤ |C| * ε ^ 2 * (M * (2 * s) ^ 2) * (K / ε) + 3 * K * (s * (M * s ^ 2)) := by gcongr
      _ = 4 * K * |C| * M * s ^ 2 * ε + 3 * K * M * s ^ 3 := by
        field_simp
        ring
      _ ≤ 4 * K * |C| * M * s ^ 2 * s + 3 * K * M * s ^ 3 := by gcongr
      _ = _ := by ring

/-- **Integrals over vertical discs** are integers. -/
theorem IsThickCurve.exists_setIntegral_eq (hτ : IsThickCurve J K ε (ball 0 r) Z τ) {w a : ℂ}
    {s : ℝ} (hw : ‖w‖ < r) (hs : 0 ≤ s) (ha : ‖a‖ + s < r) (hZ : ∀ z, ‖z - a‖ = s → (w, z) ∉ Z) :
    ∃ k : ℤ, ∫ z in ball a s, τ (w, z) ![(0, 1), (0, I)] = k := by
  rcases hs.eq_or_lt with rfl | hs
  · exact ⟨0, by simp⟩
  let L : ℂ →L[ℝ] ℂ × ℂ := s • ContinuousLinearMap.inr ℝ ℂ ℂ
  have hL (z : ℂ) : L z = s • (0, z) := rfl
  have hp (z : ℂ) : (w, a) + L z = (w, a + s • z) := by simp [hL]
  have hn (z : ℂ) : ‖s • z‖ = s * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
  obtain ⟨k, hk⟩ := hτ.exists_integral_eq (w, a) L (fun z hz => by
    rw [hp, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    refine ⟨hw, (norm_add_le _ _).trans_lt ?_⟩
    rw [hn]
    nlinarith) fun z hz => by
      rw [hp]
      refine hZ _ ?_
      rw [add_sub_cancel_left, hn, hz, mul_one]
  refine ⟨k, ?_⟩
  have h1 : ∫ z in ball a s, τ (w, z) ![(0, 1), (0, I)] =
      ∫ z in ball 0 s, τ (w, a + z) ![(0, 1), (0, I)] := by
    rw [← (measurePreserving_add_left volume a).setIntegral_preimage_emb
      (measurableEmbedding_addLeft a), preimage_add_ball, sub_self]
  have h2 := setIntegral_ball_comp_smul (fun z => τ (w, a + z) ![(0, 1), (0, I)]) hs 1
  rw [mul_one] at h2
  rw [h1, h2, ← hk, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [hp]
  simp only [hL, ← twoForm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The extension of a thick curve by zero vanishes off its support. -/
theorem IsThickCurve.indicator_eq_zero (hτ : IsThickCurve J K ε (ball 0 r) Z τ) {p : ℂ × ℂ}
    (hp : p ∉ Z ∩ ball 0 r) : (ball 0 r).indicator τ p = 0 := by
  by_cases h : p ∈ ball 0 r
  · rw [indicator_of_mem h]
    exact hτ.eq_zero p h fun h' => hp ⟨h', h⟩
  · exact indicator_of_notMem h _

/-- Integrals over strips if the function vanishes off a ball. -/
theorem setIntegral_strip_le_pow {f : ℂ × ℂ → ℝ} (h0 : ∀ p, 0 ≤ f p) (hf : Integrable f)
    {s b M B : ℝ} {n : ℕ} (hs : 0 ≤ s) (h : ∀ p : ℂ × ℂ, ‖p.1‖ < s → b * s ≤ ‖p‖ → f p = 0)
    (hM : ∫ p in ball 0 (b * s), f p ≤ M * (b * s) ^ n) (hB : M * b ^ n ≤ B) :
    ∫ p in ball 0 s ×ˢ univ, f p ≤ B * s ^ n := by
  refine (setIntegral_strip_le h0 hf.integrableOn h).trans (hM.trans ?_)
  rw [mul_pow, ← mul_assoc]
  gcongr

/-- A larger bound for the support. -/
theorem IsFlatForm.mono {T : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {e : ℂ × ℂ → ℝ} {B η t δ' : ℝ}
    (h : IsFlatForm T e Z B r η δ ε t) (hδ : δ ≤ δ') : IsFlatForm T e Z B r η δ' ε t :=
  { h with eq_zero := fun hp => h.eq_zero (hδ.trans_lt hp) }

/-- **Thick curves in a cone** are flat forms. -/
theorem exists_isFlatForm {K : ℝ} (hK : 0 ≤ K) {η : ℝ} (hη : 0 < η) : ∃ r B C : ℝ, 0 < r ∧ r ≤ 1 ∧
    1 ≤ B ∧ 0 < C ∧ ∀ {J ε Z τ} {t δ : ℝ}, 0 < ε → IsNearlyStandard J K (ball 0 r) →
      (∀ x, J 0 x = I • x) → IsThickCurve J K ε (ball 0 r) Z τ → ∫ p in ball 0 r, ‖τ p‖ ≤ K →
      ∫ z in ball 0 (r / 2), τ (0, z) ![(0, 1), (0, I)] = 1 → C * ε ≤ t → δ ≤ r / 4 →
      (∀ p ∈ Z ∩ ball 0 r, ‖p.2‖ ≤ δ) → (∀ p ∈ Z ∩ ball 0 r, ‖p.2‖ ≤ η * max t ‖p.1‖) →
        ∃ e, IsFlatForm ((ball 0 r).indicator τ) e (Z ∩ ball 0 r) B r η δ ε t := by
  obtain ⟨r, M, C₁, hr, hr1, hM, hC₁, hmass⟩ := exists_setIntegral_ball_le hK
  obtain ⟨B₁, C₂, hB₁, hC₂, herr⟩ := exists_thickError hK hM
  obtain ⟨C₃, hC₃, hsq⟩ := exists_sq_le_integral_norm K
  set b := η + 1 with hb
  have hb1 : 1 ≤ b := by linarith
  have h1 : 0 ≤ M * b ^ 2 := by positivity
  have h2 : 0 ≤ B₁ * b ^ 3 := by positivity
  set B := 8 * b + M * b ^ 2 + B₁ * b ^ 3 + C₃ with hB
  have hB0 : 0 < B := by linarith
  refine ⟨r, B, C₁ + C₂, hr, hr1, by linarith, by positivity,
    fun {J ε Z τ t δ} hε hJ hJ0 hτ hK' h1 hεt hδr hZδ hZη => ?_⟩
  have hC₁ε : 0 < C₁ * ε := by positivity
  have hC₂ε : 0 ≤ C₂ * ε := by positivity
  have ht0 : 0 < t := by linarith
  obtain ⟨e, hei, he0, hep, heT, hes⟩ := herr (s₀ := C₁ * ε) hε hr1 hJ hJ0 hτ
    fun s hs hs' => hmass hε hJ hτ hK' hs hs'
  have hstrip := hτ.isStripForm hZδ (by linarith)
  have hTi : Integrable ((ball 0 r).indicator τ) :=
    IntegrableOn.integrable_indicator (f := τ) hτ.integrableOn measurableSet_ball
  -- the form is zero off a ball
  have hfar {s : ℝ} (hs : t ≤ s) (p : ℂ × ℂ) (hp : ‖p.1‖ < s) (hpb : b * s ≤ ‖p‖) :
      (ball 0 r).indicator τ p = 0 := by
    refine hτ.indicator_eq_zero fun h => hpb.not_gt (max_lt (by nlinarith) ((hZη p h).trans_lt ?_))
    have h2 : max t ‖p.1‖ ≤ s := max_le hs hp.le
    nlinarith
  have hin {a : ℂ × ℂ} {s : ℝ} (ha : ball a s ⊆ ball 0 r) :
      ∫ p in ball a s, ‖(ball 0 r).indicator τ p‖ = ∫ p in ball a s, ‖τ p‖ :=
    setIntegral_congr_fun measurableSet_ball fun p hp => by simp only [indicator_of_mem (ha hp)]
  have hsB {s : ℝ} (hs : t ≤ s) (hsr : s ≤ r / B) : s ≤ b * s ∧ b * s ≤ r / 8 := by
    rw [le_div_iff₀ hB0] at hsr
    exact ⟨le_mul_of_one_le_left (by linarith) hb1, by nlinarith⟩
  refine ⟨e, hstrip, ?_, fun _ => hei.integrableOn, fun p _ => hep p,
    fun _ hp => ⟨hτ.indicator_eq_zero hp, heT _ (hτ.indicator_eq_zero hp)⟩, fun hp _ => hZη _ hp,
    fun {s} hs hsr => ?_, fun {s} hs hsr => ?_, fun {p} hp hpr {s} hs hsr => ?_,
    fun {w a s} hw hs ha hZ => ?_⟩
  · rw [← h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 (r / 2)) fun z hz => by
      have h3 : r / 2 ≤ ‖z‖ := by simpa using hz
      rw [hstrip.eq_zero (lt_of_lt_of_le (by linarith) h3)]
      rfl]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    rw [mem_ball_zero_iff] at hz
    have h3 : ((0 : ℂ), z) ∈ ball 0 r :=
      mem_ball_zero_iff.2 (max_lt (by simpa using hr) (hz.trans (by linarith)))
    simp only [indicator_of_mem h3]
  · obtain ⟨h3, h4⟩ := hsB hs hsr
    refine setIntegral_strip_le_pow (fun _ => norm_nonneg _) hTi.norm (by linarith)
      (fun p hp hpb => by rw [hfar hs p hp hpb, norm_zero]) ?_ (M := M) (by linarith)
    rw [hin (ball_subset_ball (by linarith))]
    exact hmass hε hJ hτ hK' (by linarith) (by linarith)
  · obtain ⟨h3, h4⟩ := hsB hs hsr
    exact setIntegral_strip_le_pow he0 hei (by linarith) (fun p hp hpb => heT p (hfar hs p hp hpb))
      (hes (b * s) (by linarith) (by linarith) h4) (by linarith)
  · have hs0 : 0 < s := (mul_pos hB0 hε).trans_le hs
    rw [le_div_iff₀ hB0] at hsr
    have hpr' : ‖p‖ < r / 2 := max_lt hpr ((hZδ p hp).trans_lt (by linarith))
    have hpb : closedBall p s ⊆ ball 0 r :=
      closedBall_subset_ball' (by rw [dist_zero_right]; nlinarith)
    rw [hin (ball_subset_closedBall.trans hpb)]
    refine (hsq J ε _ Z τ hε hJ hτ p hp.1 s (le_trans (by gcongr; linarith) hs) ?_ hpb).trans ?_
    · rw [le_inv_comm₀ hs0 hC₃, ← one_div, le_div_iff₀ hs0]
      nlinarith
    · exact mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ => norm_nonneg _)
  · have h3 {z : ℂ} (hz : ‖z - a‖ ≤ s) : (w, z) ∈ ball 0 r := by
      have := norm_le_norm_add_norm_sub' z a
      exact mem_ball_zero_iff.2 (max_lt (by linarith) (by linarith))
    obtain ⟨k, hk⟩ := hτ.exists_setIntegral_eq (w := w) (by linarith) hs (by linarith)
      fun z hz hzZ => hZ z hz ⟨hzZ, h3 hz.le⟩
    refine ⟨k, hk ▸ setIntegral_congr_fun measurableSet_ball fun z hz => ?_⟩
    simp only [indicator_of_mem (h3 (mem_ball_iff_norm.1 hz).le)]

/-- **One step of the proof of flatness**: if a simple thick curve is flat at all larger scales,
then it is flatter at the given one. -/
theorem exists_flat_step (K : ℝ) {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) : ∃ ρ δ L : ℝ, 0 < ρ ∧ 0 < δ ∧
    0 < L ∧ ρ ≤ 1 ∧ ∀ J ε Z τ t, 0 < ε → ε ≤ δ → IsNearlyStandard J K (ball 0 ρ) →
      (∀ x, J 0 x = I • x) → IsThickCurve J K ε (ball 0 ρ) Z τ → ∫ p in ball 0 ρ, ‖τ p‖ ≤ K →
      ∫ z in ball 0 (ρ / 2), τ (0, z) ![(0, 1), (0, I)] = 1 → L * ε ≤ t →
      (∀ p ∈ Z ∩ ball 0 ρ, ‖p.2‖ ≤ δ) → (∀ p ∈ Z ∩ ball 0 ρ, ‖p.2‖ ≤ η * max t ‖p.1‖) →
        ∃ c, ∀ p ∈ Z ∩ ball 0 ρ, ‖p.1‖ ≤ t → ‖p.2 - c‖ ≤ κ * η * t := by
  rcases lt_or_ge K 0 with hK | hK
  · exact ⟨1, 1, 1, one_pos, one_pos, one_pos, le_rfl, fun J ε Z τ t _ _ _ _ _ h =>
      absurd (h.trans_lt hK) (not_lt.2 (integral_nonneg fun _ => norm_nonneg _))⟩
  obtain ⟨r, B, C, hr, hr1, hB, hC, hform⟩ := exists_isFlatForm hK hη
  obtain ⟨δ, L, hδ, hL, hflat⟩ := exists_flatForm hB hr hη hκ
  refine ⟨r, min (min δ (κ * η * δ)) (r / 4), L + C, hr, by positivity, by positivity, hr1,
    fun J ε Z τ t hε _ hJ hJ0 hτ hK' h1 hεt hZδ hZη => ?_⟩
  rcases lt_or_ge δ t with ht | ht
  · refine ⟨0, fun p hp _ => ?_⟩
    rw [sub_zero]
    refine (hZδ p hp).trans (((min_le_left _ _).trans (min_le_right _ _)).trans ?_)
    gcongr
  have hLε : 0 < L * ε := by positivity
  have hCε : 0 < C * ε := by positivity
  obtain ⟨e, he⟩ := hform hε hJ hJ0 hτ hK' h1 (by linarith) (min_le_right _ _) hZδ hZη
  exact hflat (he.mono ((min_le_left _ _).trans (min_le_left _ _))) hε (by linarith) ht

end EmbeddedContact
