/-
Weak limits of thick curves as currents.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Slope
import Canon.Lemmas.EmbeddedContact.ManyValued.ThickSequence
import Canon.Lemmas.EmbeddedContact.ThickCurve.Bounds
import Canon.Lemmas.EmbeddedContact.ThickCurve.Radial
import Canon.Lemmas.MeasureTheory.NonnegativeDensity
import Canon.Lemmas.MeasureTheory.WeakSubsequence
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The limit current of thick curves

A subsequence of thick curves over a disc converges weakly to a two-form times a measure. The limit
is closed, positive and of type `(1, 1)` for the limit of the complex structures.

## Main definitions

* `EmbeddedContact.IsWeakLimit`: weak convergence to a two-form times a measure.

## Main results

* `EmbeddedContact.IsThickSequence.exists_isWeakLimit`: existence.
* `EmbeddedContact.IsWeakLimit.integral_wedge`: the limit is closed.
* `EmbeddedContact.IsWeakLimit.ae_apply_apply`, `EmbeddedContact.IsWeakLimit.ae_nonneg`: its type.
-/

open Complex MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace EmbeddedContact

/-- The forms `τ n` on `ball 0 2 ×ˢ ball 0 R` converge weakly to the form `T` times the measure
`ρ`. -/
structure IsWeakLimit (R : ℝ) (τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (ρ : Measure (ℂ × ℂ))
    (T : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  isFiniteMeasure : IsFiniteMeasure ρ
  stronglyMeasurable : StronglyMeasurable T
  integrable : Integrable T ρ
  tendsto (F : ℂ × ℂ → ((ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ) (hF : Continuous F)
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ ball 0 2 ×ˢ ball 0 R) :
    Tendsto (fun n => ∫ p, F p (τ n p)) atTop (𝓝 (∫ p, F p (T p) ∂ρ))

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K R : ℝ} {N : ℕ} {ε : ℕ → ℝ} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {ρ : Measure (ℂ × ℂ)}
  {T : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}

/-- The two-forms at a point are a vector space of finite dimension. -/
theorem finiteDimensional_twoForm : FiniteDimensional ℝ ((ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) := by
  let L : ((ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] LinearMap.BilinForm ℝ (ℂ × ℂ) :=
    { toFun := twoForm, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective L fun s t hst => ?_
  ext m
  have hm : m = ![m 0, m 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [hm]
  exact LinearMap.congr_fun₂ hst (m 0) (m 1)

/-- A subsequence converges weakly. -/
theorem IsThickSequence.exists_isWeakLimit (h : IsThickSequence J K R N ε Z τ) :
    ∃ (φ : ℕ → ℕ) (ρ : Measure (ℂ × ℂ)) (T : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ), StrictMono φ ∧
      IsWeakLimit R (τ ∘ φ) ρ T := by
  set U := ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R with hU
  have hUm : MeasurableSet U := isOpen_bidisc.measurableSet
  have hUQ : U ⊆ closedBall 0 2 ×ˢ closedBall 0 R :=
    prod_mono ball_subset_closedBall ball_subset_closedBall
  have e (n : ℕ) : ∫ p in closedBall 0 2 ×ˢ closedBall 0 R, ‖U.indicator (τ n) p‖ =
      ∫ p in U, ‖τ n p‖ := by
    simp only [norm_indicator_eq_indicator_norm]
    rw [setIntegral_indicator hUm, inter_eq_self_of_subset_right hUQ]
  have := finiteDimensional_twoForm
  obtain ⟨φ, ρ, T, hφ, hρ, hT, hTi, hF⟩ := exists_subseq_tendsto_setIntegral
    (μ := volume) (t := fun n => U.indicator (τ n)) (K := K)
    ((isCompact_closedBall 0 2).prod (isCompact_closedBall 0 R))
    (fun n => ((integrable_indicator_iff hUm).2 (h.integrableOn n)).integrableOn)
    fun n => (e n).trans_le (h.integral_norm_le n)
  refine ⟨φ, ρ, T, hφ, hρ, hT, hTi, fun F hFc hc hs => (hF F hFc).congr fun n => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 2 ×ˢ closedBall 0 R)
    (f := fun p => F p ((τ ∘ φ) n p))]
  · refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases hp : p ∈ U
    · simp [indicator_of_mem hp]
    · simp [indicator_of_notMem hp, image_eq_zero_of_notMem_tsupport fun h => hp (hs h)]
  · intro p hp
    simp [image_eq_zero_of_notMem_tsupport fun h => hp (hUQ (hs h))]

/-- The curves have nearly type `(1, 1)` for the limit of the structures. -/
theorem IsThickSequence.eventually_abs_sub_le (h : IsThickSequence J K R N ε Z τ) (a b : ℂ × ℂ)
    {c : ℝ} (hc : 0 < c) : ∀ᶠ n in atTop, ∀ p ∈ ball 0 2 ×ˢ ball 0 R,
      |τ n p ![J p a, J p b] - τ n p ![a, b]| ≤ K * ‖a‖ * ‖b‖ / ε n + c * ‖τ n p‖ := by
  obtain ⟨J', hJ, hJ'⟩ := h.exists_isThickCurve
  have hd : 0 < c / (9 / 4 * (‖a‖ * ‖b‖) + 1) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hJ _ hd] with n hn p hp
  set d := c / (9 / 4 * (‖a‖ * ‖b‖) + 1) with hd'
  have h₁ := (hJ' n).2.abs_sub_le p hp a b
  have h₂ (x : ℂ × ℂ) : ‖J p x - J' n p x‖ ≤ d * ‖x‖ := by
    have := hn p hp
    rw [dist_eq_norm] at this
    exact (J p - J' n p).le_of_opNorm_le this.le x
  have h₃ := h.isNearlyStandard.norm_apply_le hp b
  have h₄ := (hJ' n).1.norm_apply_le hp a
  have e : τ n p ![J p a, J p b] - τ n p ![a, b] = τ n p ![J p a - J' n p a, J p b] +
      τ n p ![J' n p a, J p b - J' n p b] + (τ n p ![J' n p a, J' n p b] - τ n p ![a, b]) := by
    simp only [← twoForm_apply, map_sub, LinearMap.sub_apply]
    ring
  have h₅ := (abs_apply_le (τ n p) (J p a - J' n p a) (J p b)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (h₂ a) h₃ (norm_nonneg _) (by positivity)) (norm_nonneg _))
  have h₆ := (abs_apply_le (τ n p) (J' n p a) (J p b - J' n p b)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h₄ (h₂ b) (norm_nonneg _) (by positivity)) (norm_nonneg _))
  have h₇ : d * (9 / 4 * (‖a‖ * ‖b‖)) ≤ c := by
    have : d * (9 / 4 * (‖a‖ * ‖b‖) + 1) = c := div_mul_cancel₀ _ (by positivity)
    linarith [hd.le]
  have h₈ := mul_le_mul_of_nonneg_right h₇ (norm_nonneg (τ n p))
  have h₉ : K / ε n * ‖a‖ * ‖b‖ = K * ‖a‖ * ‖b‖ / ε n := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  linarith

/-- The curves are nearly positive for the limit of the structures. -/
theorem IsThickSequence.eventually_neg_le (h : IsThickSequence J K R N ε Z τ) (a : ℂ × ℂ) {c : ℝ}
    (hc : 0 < c) : ∀ᶠ n in atTop, ∀ p ∈ ball 0 2 ×ˢ ball 0 R,
      -(K * ‖a‖ ^ 2 / ε n + c * ‖τ n p‖) ≤ τ n p ![a, J p a] := by
  obtain ⟨J', hJ, hJ'⟩ := h.exists_isThickCurve
  have hd : 0 < c / (‖a‖ ^ 2 + 1) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hJ _ hd] with n hn p hp
  set d := c / (‖a‖ ^ 2 + 1) with hd'
  have h₁ := (hJ' n).2.neg_le p hp a
  have h₂ : ‖J p a - J' n p a‖ ≤ d * ‖a‖ := by
    have := hn p hp
    rw [dist_eq_norm] at this
    exact (J p - J' n p).le_of_opNorm_le this.le a
  have e : τ n p ![a, J p a] = τ n p ![a, J p a - J' n p a] + τ n p ![a, J' n p a] := by
    simp only [← twoForm_apply, map_sub]
    ring
  have h₃ := (abs_apply_le (τ n p) a (J p a - J' n p a)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)) (norm_nonneg _))
  have h₄ : d * ‖a‖ ^ 2 ≤ c := by
    have : d * (‖a‖ ^ 2 + 1) = c := div_mul_cancel₀ _ (by positivity)
    linarith [hd.le]
  have h₅ := mul_le_mul_of_nonneg_right h₄ (norm_nonneg (τ n p))
  have h₆ : K / ε n * ‖a‖ ^ 2 = K * ‖a‖ ^ 2 / ε n := by ring
  rw [e]
  linarith [neg_abs_le (τ n p ![a, J p a - J' n p a])]

/-- The forms vanish off their supports. -/
theorem IsThickSequence.eq_zero_of_notMem (h : IsThickSequence J K R N ε Z τ) {n : ℕ} {p : ℂ × ℂ}
    (hp : p ∈ ball 0 2 ×ˢ ball 0 R) (hpZ : p ∉ Z n) : τ n p = 0 := by
  obtain ⟨J', -, hJ'⟩ := h.exists_isThickCurve
  exact (hJ' n).2.eq_zero p hp hpZ

/-- A function with compact support in an open set times one that is only defined there. -/
theorem integrable_mul_of_tsupport {ν : Measure (ℂ × ℂ)} [IsFiniteMeasureOnCompacts ν]
    {V : Set (ℂ × ℂ)} (hV : IsOpen V) {f ψ : ℂ × ℂ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ V) (hψ : ContinuousOn ψ V) :
    Integrable (fun p => f p * ψ p) ν :=
  Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun _ hp => hf.continuousAt.mul
    (hψ.continuousAt (hV.mem_nhds (hs (tsupport_mul_subset_left hp))))) hc.mul_right

/-- Terms that are small compared with the curves. -/
theorem IsThickSequence.tendsto_integral_mul (h : IsThickSequence J K R N ε Z τ) {f : ℂ × ℂ → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ ball 0 2 ×ˢ ball 0 R)
    {ψ : ℕ → ℂ × ℂ → ℝ} {B : ℝ} (hψ : ∀ c > 0, ∀ᶠ n in atTop, ∀ p ∈ ball 0 2 ×ˢ ball 0 R,
      |ψ n p| ≤ B / ε n + c * ‖τ n p‖)
    (h0 : ∀ n, ∀ p ∈ ball 0 2 ×ˢ ball 0 R, p ∉ Z n → ψ n p = 0) :
    Tendsto (fun n => ∫ p, f p * ψ n p) atTop (𝓝 0) := by
  obtain ⟨J', -, hJ'⟩ := h.exists_isThickCurve
  obtain ⟨C, hC, hW⟩ := exists_neighbourhood K
  choose W hWm hWv hWZ using fun n => hW (J' n) (ε n) _ (Z n) (τ n) (h.pos n) isOpen_bidisc
    (hJ' n).2 (h.integrableOn n) (h.integral_norm_le n)
  set U := ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R with hU
  have hUm : MeasurableSet U := isOpen_bidisc.measurableSet
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hc
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hK : 0 ≤ K := (integral_nonneg fun _ => norm_nonneg _).trans (h.integral_norm_le 0)
  obtain ⟨δ, hδ, hδU⟩ := hc.isCompact.exists_cthickening_subset_open isOpen_bidisc hs
  have hKε : Tendsto (fun n => K * ε n) atTop (𝓝 0) := by simpa using h.tendsto_zero.const_mul K
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (norm_nonneg _),
    fun a ha => ?_⟩
  set c := a / (2 * (M * K + 1)) with hc'
  have hc₀ : 0 < c := by positivity
  have h₁ : Tendsto (fun n => M * (|B| * C) * ε n) atTop (𝓝 0) := by
    simpa using h.tendsto_zero.const_mul (M * (|B| * C))
  filter_upwards [hψ c hc₀, hKε.eventually_le_const hδ, h₁.eventually_lt_const (half_pos ha)]
    with n h₂ h₃ h₄
  have hε := h.pos n
  have hWf : volume (W n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hWv n)
  have h₅ (p) : ‖f p * ψ n p‖ ≤
      M * ((W n).indicator (fun _ => |B| / ε n) p + c * U.indicator (fun p => ‖τ n p‖) p) := by
    have h₆ : 0 ≤ (W n).indicator (fun _ => |B| / ε n) p :=
      indicator_nonneg (fun _ _ => by positivity) _
    have h₇ : 0 ≤ U.indicator (fun p => ‖τ n p‖) p := indicator_nonneg (fun _ _ => norm_nonneg _) _
    by_cases hp : p ∈ tsupport f
    · by_cases hpZ : p ∈ Z n
      · have hpW : p ∈ W n := hWZ n p hpZ ((closedBall_subset_cthickening hp _).trans
          ((cthickening_mono h₃ _).trans hδU)) (mem_ball_self hε)
        rw [indicator_of_mem hpW, indicator_of_mem (hs hp), norm_mul]
        refine mul_le_mul (hM p) ((h₂ p (hs hp)).trans ?_) (norm_nonneg _) hM₀
        gcongr
        exact le_abs_self B
      · rw [h0 n p (hs hp) hpZ, mul_zero, norm_zero]
        positivity
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul, norm_zero]
      positivity
  have h₆ : Integrable ((W n).indicator fun _ => |B| / ε n) :=
    (integrable_indicator_iff (hWm n)).2 (integrableOn_const hWf)
  have h₇ : Integrable (U.indicator fun p => ‖τ n p‖) :=
    (integrable_indicator_iff hUm).2 (h.integrableOn n).norm
  refine (norm_integral_le_of_norm_le ((h₆.add (h₇.const_mul c)).const_mul M)
    (.of_forall h₅)).trans_lt ?_
  rw [integral_const_mul, integral_add' h₆ (h₇.const_mul c), integral_const_mul,
    integral_indicator (hWm n), integral_indicator hUm, setIntegral_const, smul_eq_mul]
  have h₈ : volume.real (W n) ≤ C * ε n ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hWv n)
  have h₉ : M * (volume.real (W n) * (|B| / ε n)) ≤ M * (|B| * C) * ε n := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₈ (by positivity))
      hM₀).trans_eq ?_
    field_simp
  have h₁₀ : M * (c * ∫ p in U, ‖τ n p‖) ≤ a / 2 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.integral_norm_le n) hc₀.le)
      hM₀).trans ?_
    rw [hc', show M * (a / (2 * (M * K + 1)) * K) = a * (M * K) / (2 * (M * K + 1)) by ring,
      div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_nonneg hM₀ hK]
  linarith

/-- Closed two-forms as functionals. -/
theorem integral_fderiv_mul_apply {t : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {V : Set (ℂ × ℂ)}
    (hV : IsOpen V) (ht : ContDiffOn ℝ 1 t V) (hd : ∀ p ∈ V, extDeriv t p = 0) {g : ℂ × ℂ → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ V) (a b c : ℂ × ℂ) :
    ∫ p, (fderiv ℝ g p a * t p ![b, c] - fderiv ℝ g p b * t p ![a, c] +
      fderiv ℝ g p c * t p ![a, b]) = 0 := by
  have hw (x y : ℂ × ℂ) : ContDiffOn ℝ 1 (fun p => t p ![x, y]) V :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).contDiff.comp_contDiffOn ht
  obtain ⟨i₁, e₁⟩ := integral_mul_fderiv_add hV hg hc hs (hw b c) a
  obtain ⟨i₂, e₂⟩ := integral_mul_fderiv_add hV hg hc hs (hw a c) b
  obtain ⟨i₃, e₃⟩ := integral_mul_fderiv_add hV hg hc hs (hw a b) c
  have e := integral_add (i₁.sub i₂) i₃
  rw [integral_sub' i₁ i₂, e₁, e₂, e₃, sub_zero, add_zero] at e
  refine (integral_congr_ae (.of_forall fun p => ?_)).trans e
  by_cases hp : p ∈ V
  · have hd' (x y : ℂ × ℂ) (v : ℂ × ℂ) :
        fderiv ℝ (fun p => t p ![x, y]) p v = fderiv ℝ t p v ![x, y] := by
      have h₁ : DifferentiableAt ℝ t p :=
        (ht.contDiffAt (hV.mem_nhds hp)).differentiableAt one_ne_zero
      exact congrArg (· v) ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).hasFDerivAt.comp p
        h₁.hasFDerivAt).fderiv
    simp only [Pi.sub_apply, hd', fderiv_apply_of_extDeriv (hd p hp) a b c]
    ring
  · have hp' : p ∉ tsupport g := fun h => hp (hs h)
    have h₁ : fderiv ℝ g p = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hp' (tsupport_fderiv_subset ℝ h)
    simp [h₁, image_eq_zero_of_notMem_tsupport hp']

namespace IsWeakLimit

/-- Limits of integrals with coefficients that are only defined near the support. -/
theorem tendsto_mul (hw : IsWeakLimit R τ ρ T) {f : ℂ × ℂ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ ball 0 2 ×ˢ ball 0 R)
    {G : ℂ × ℂ → ((ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hG : ContinuousOn G (ball 0 2 ×ˢ ball 0 R)) :
    Tendsto (fun n => ∫ p, f p * G p (τ n p)) atTop (𝓝 (∫ p, f p * G p (T p) ∂ρ)) := by
  refine hw.tendsto (fun p => f p • G p) (continuous_of_tsupport fun p hp => ?_) hc.smul_right
    ((tsupport_smul_subset_left f _).trans hs)
  exact hf.continuousAt.smul (hG.continuousAt (isOpen_bidisc.mem_nhds
    (hs (tsupport_smul_subset_left f _ hp))))

/-- The limit is closed. -/
theorem integral_eq_zero (hw : IsWeakLimit R τ ρ T) (h : IsThickSequence J K R N ε Z τ)
    {g : ℂ × ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ ball 0 2 ×ˢ ball 0 R) (a b c : ℂ × ℂ) :
    Integrable (fun p => fderiv ℝ g p a * T p ![b, c] - fderiv ℝ g p b * T p ![a, c] +
        fderiv ℝ g p c * T p ![a, b]) ρ ∧
      ∫ p, (fderiv ℝ g p a * T p ![b, c] - fderiv ℝ g p b * T p ![a, c] +
        fderiv ℝ g p c * T p ![a, b]) ∂ρ = 0 := by
  let F (p : ℂ × ℂ) : ((ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    fderiv ℝ g p a • ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![b, c] -
      fderiv ℝ g p b • ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![a, c] +
        fderiv ℝ g p c • ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![a, b]
  have h₁ (v : ℂ × ℂ) : Continuous fun p => fderiv ℝ g p v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hF : Continuous F := by
    have := finiteDimensional_twoForm
    exact continuous_clm_apply.2 fun t => (((h₁ a).mul_const (t ![b, c])).sub
      ((h₁ b).mul_const (t ![a, c]))).add ((h₁ c).mul_const (t ![a, b]))
  have hFg : tsupport F ⊆ tsupport g := closure_minimal (fun p hp => by
    by_contra hp'
    have h₁ : fderiv ℝ g p = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hp' (tsupport_fderiv_subset ℝ h)
    exact hp (by ext t; simp [F, h₁])) (isClosed_tsupport _)
  have hi (v x y : ℂ × ℂ) : Integrable (fun p => fderiv ℝ g p v * T p ![x, y]) ρ := by
    obtain ⟨C, hC⟩ := (h₁ v).bounded_above_of_compact_support (hc.fderiv_apply ℝ v)
    exact ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).integrable_comp
      hw.integrable).bdd_mul (h₁ v).aestronglyMeasurable (.of_forall hC)
  refine ⟨((hi _ _ _).sub (hi _ _ _)).add (hi _ _ _), ?_⟩
  refine tendsto_nhds_unique (hw.tendsto F hF (hc.mono' ((subset_tsupport _).trans hFg))
    (hFg.trans hs)) (tendsto_const_nhds.congr fun n => ?_)
  exact (integral_fderiv_mul_apply isOpen_bidisc
    ((h.contDiffOn_form n).of_le (by simp)) (h.extDeriv_eq_zero n) hg hc hs a b c).symm

/-- The limit is closed: Stokes' theorem for one-forms. -/
theorem integral_wedge (hw : IsWeakLimit R τ ρ T) (h : IsThickSequence J K R N ε Z τ)
    {β : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hβ : ContDiff ℝ 1 β) (hc : HasCompactSupport β)
    (hs : tsupport β ⊆ ball 0 2 ×ˢ ball 0 R) : Integrable (fun p => wedge (fderiv ℝ β p) (T p)) ρ ∧
      ∫ p, wedge (fderiv ℝ β p) (T p) ∂ρ = 0 := by
  have h₀ (v : ℂ × ℂ) : Function.support (fun p => β p v) ⊆ Function.support β :=
    fun p hp h0 => hp (by simp [h0])
  have h₁ (v a b c : ℂ × ℂ) := hw.integral_eq_zero h (g := fun p => β p v)
    (hβ.clm_apply contDiff_const) (hc.mono (h₀ v)) ((closure_mono (h₀ v)).trans hs) a b c
  obtain ⟨i₁, e₁⟩ := h₁ (1, 0) (I, 0) (0, 1) (0, I)
  obtain ⟨i₂, e₂⟩ := h₁ (I, 0) (1, 0) (0, 1) (0, I)
  obtain ⟨i₃, e₃⟩ := h₁ (0, 1) (1, 0) (I, 0) (0, I)
  obtain ⟨i₄, e₄⟩ := h₁ (0, I) (1, 0) (I, 0) (0, 1)
  have e := integral_add (i₂.sub i₁) (i₄.sub i₃)
  rw [integral_sub' i₂ i₁, integral_sub' i₄ i₃, e₁, e₂, e₃, e₄, sub_zero, add_zero] at e
  have hd (p u v : ℂ × ℂ) : fderiv ℝ (fun p => β p v) p u = fderiv ℝ β p u v := by
    rw [fderiv_clm_apply (hβ.differentiable one_ne_zero p) (differentiableAt_const v)]
    simp
  refine ⟨((i₂.sub i₁).add (i₄.sub i₃)).congr (.of_forall fun p => ?_),
    (integral_congr_ae (.of_forall fun p => ?_)).trans e⟩ <;>
  · simp only [wedge, Pi.sub_apply, Pi.add_apply, hd]
    ring

/-- Values of the limit at bounded vector fields are integrable. -/
theorem integrableOn_apply (hw : IsWeakLimit R τ ρ T) {a b : ℂ × ℂ → ℂ × ℂ} {A B : ℝ}
    (ha : ContinuousOn a (ball 0 2 ×ˢ ball 0 R)) (hb : ContinuousOn b (ball 0 2 ×ˢ ball 0 R))
    (hA : ∀ p ∈ ball 0 2 ×ˢ ball 0 R, ‖a p‖ ≤ A) (hB : ∀ p ∈ ball 0 2 ×ˢ ball 0 R, ‖b p‖ ≤ B) :
    IntegrableOn (fun p => T p ![a p, b p]) (ball 0 2 ×ˢ ball 0 R) ρ := by
  have hU : MeasurableSet (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) :=
    isOpen_bidisc.measurableSet
  have hc : Continuous fun q : ((ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) × (ℂ × ℂ) × ℂ × ℂ =>
    q.1 ![q.2.1, q.2.2] := by fun_prop
  refine (hw.integrable.integrableOn.norm.mul_const (A * B)).mono'
    (hc.comp_aestronglyMeasurable (hw.stronglyMeasurable.aestronglyMeasurable.prodMk
      ((ha.aestronglyMeasurable hU).prodMk (hb.aestronglyMeasurable hU))))
    (ae_restrict_of_forall_mem hU fun p hp => ?_)
  refine ((T p).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Fin.prod_univ_two]
  exact mul_le_mul (hA p hp) (hB p hp) (norm_nonneg _) ((norm_nonneg _).trans (hA p hp))

/-- The limit has type `(1, 1)`. -/
theorem ae_apply_apply (hw : IsWeakLimit R τ ρ T) (h : IsThickSequence J K R N ε Z τ) :
    ∀ᵐ p ∂ρ, p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R → ∀ a b, T p ![J p a, J p b] = T p ![a, b] := by
  have := hw.isFiniteMeasure
  have hfin := finiteDimensional_twoForm
  have hJ (a : ℂ × ℂ) : ContinuousOn (fun p => J p a) (ball 0 2 ×ˢ ball 0 R) :=
    h.contDiffOn.continuousOn.clm_apply continuousOn_const
  have hJn (a : ℂ × ℂ) (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) :
      ‖J p a‖ ≤ 9 / 8 * ‖a‖ := h.isNearlyStandard.norm_apply_le hp a
  have h₁ (q : (ℂ × ℂ) × ℂ × ℂ) : ∀ᵐ p ∂ρ, p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R →
      T p ![J p q.1, J p q.2] - T p ![q.1, q.2] = 0 := by
    refine isOpen_bidisc |>.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hw.integrableOn_apply (hJ _) (hJ _) (hJn _) (hJn _)).sub (hw.integrableOn_apply
        continuousOn_const continuousOn_const (fun _ _ => le_rfl)
          fun _ _ => le_rfl)).locallyIntegrableOn fun f hf hc hs => ?_
    let G (p : ℂ × ℂ) : ((ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![J p q.1, J p q.2] -
        ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![q.1, q.2]
    have hG : ContinuousOn G (ball 0 2 ×ˢ ball 0 R) := continuousOn_clm_apply.2 fun t => by
      have hc : Continuous fun q : (ℂ × ℂ) × ℂ × ℂ => t ![q.1, q.2] := by fun_prop
      exact (hc.comp_continuousOn ((hJ q.1).prodMk (hJ q.2))).sub continuousOn_const
    exact tendsto_nhds_unique (hw.tendsto_mul hf.continuous hc hs hG)
      (h.tendsto_integral_mul hf.continuous hc hs (B := K * ‖q.1‖ * ‖q.2‖)
        (fun c hc => h.eventually_abs_sub_le q.1 q.2 hc) fun n p hp hpZ => by
          simp [G, h.eq_zero_of_notMem hp hpZ])
  filter_upwards [ae_all_iff.2 fun n => h₁ (TopologicalSpace.denseSeq _ n)] with p hp hpU a b
  refine (TopologicalSpace.denseRange_denseSeq ((ℂ × ℂ) × ℂ × ℂ)).induction_on
    (p := fun q => T p ![J p q.1, J p q.2] = T p ![q.1, q.2]) (a, b)
    (isClosed_eq (by fun_prop) (by fun_prop)) fun n => sub_eq_zero.1 (hp n hpU)

/-- The limit is positive. -/
theorem ae_nonneg (hw : IsWeakLimit R τ ρ T) (h : IsThickSequence J K R N ε Z τ) :
    ∀ᵐ p ∂ρ, p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R → ∀ a, 0 ≤ T p ![a, J p a] := by
  have := hw.isFiniteMeasure
  have hfin := finiteDimensional_twoForm
  have hJ (a : ℂ × ℂ) : ContinuousOn (fun p => J p a) (ball 0 2 ×ˢ ball 0 R) :=
    h.contDiffOn.continuousOn.clm_apply continuousOn_const
  have h₁ (a : ℂ × ℂ) : ∀ᵐ p ∂ρ, p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R → 0 ≤ T p ![a, J p a] := by
    refine ae_nonneg_of_forall_integral_mul_nonneg isOpen_bidisc
      (hw.integrableOn_apply continuousOn_const (hJ a) (fun _ _ => le_rfl)
        fun p hp => h.isNearlyStandard.norm_apply_le hp a) fun f hf hc hs hf₀ => ?_
    have hG : ContinuousOn (fun p => ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![a, J p a])
        (ball 0 2 ×ˢ ball 0 R) := continuousOn_clm_apply.2 fun t => by
      have hc : Continuous fun q : ℂ × ℂ => t ![a, q] := by fun_prop
      exact hc.comp_continuousOn (hJ a)
    refine le_of_tendsto_of_tendsto (h.tendsto_integral_mul hf hc hs (B := K * ‖a‖ ^ 2)
      (ψ := fun n p => min (τ n p ![a, J p a]) 0) (fun c hc => ?_) fun n p hp hpZ => by
          simp [h.eq_zero_of_notMem hp hpZ]) (hw.tendsto_mul hf hc hs hG)
      (.of_forall fun n => ?_)
    · have hK : 0 ≤ K := (integral_nonneg fun _ => norm_nonneg _).trans (h.integral_norm_le 0)
      filter_upwards [h.eventually_neg_le a hc] with n hn p hp
      have := h.pos n
      rw [abs_of_nonpos (min_le_right _ _), neg_le]
      exact le_min (hn p hp) (neg_nonpos.2 (by positivity))
    · have hτ : ContinuousOn (fun p => τ n p ![a, J p a]) (ball 0 2 ×ˢ ball 0 R) := by
        have hc : Continuous fun q : ((ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) × ℂ × ℂ => q.1 ![a, q.2] := by
          fun_prop
        exact hc.comp_continuousOn ((h.contDiffOn_form n).continuousOn.prodMk (hJ a))
      have hi (ψ : ℂ × ℂ → ℝ) (hψ : ContinuousOn ψ (ball 0 2 ×ˢ ball 0 R)) :=
        integrable_mul_of_tsupport (ν := volume) isOpen_bidisc hf hc hs hψ
      exact integral_mono (hi _ (ContinuousOn.inf hτ continuousOn_const)) (hi _ hτ) fun p =>
        mul_le_mul_of_nonneg_left (min_le_left _ _) (hf₀ p)
  filter_upwards [ae_all_iff.2 fun n => h₁ (TopologicalSpace.denseSeq _ n)] with p hp hpU a
  exact (TopologicalSpace.denseRange_denseSeq (ℂ × ℂ)).induction_on
    (p := fun a => 0 ≤ T p ![a, J p a]) a (isClosed_le continuous_const (by fun_prop))
    fun n => hp n hpU

/-- The limit vanishes far from the zero section. -/
theorem ae_eq_zero (hw : IsWeakLimit R τ ρ T) (h : IsThickSequence J K R N ε Z τ) :
    ∀ᵐ p ∂ρ, p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R → 1 < ‖p.2‖ → T p = 0 := by
  have hV : IsOpen ((ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) ∩ {p | 1 < ‖p.2‖}) :=
    isOpen_bidisc.inter (isOpen_lt continuous_const (by fun_prop))
  refine (hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hw.integrable.locallyIntegrable.locallyIntegrableOn _) fun f hf hc hs => ?_).mono
      fun p hp h₁ h₂ => hp ⟨h₁, h₂⟩
  ext m
  have hi : Integrable (fun p => f p • T p) ρ := by
    obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hc
    exact hw.integrable.bdd_smul C hf.continuous.aestronglyMeasurable (.of_forall hC)
  refine ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ m).integral_comp_comm hi).symm.trans ?_
  refine tendsto_nhds_unique (hw.tendsto_mul hf.continuous hc (hs.trans inter_subset_left)
    (G := fun _ => ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ m) continuousOn_const)
    (tendsto_const_nhds.congr fun n => ?_)
  refine (integral_eq_zero_of_ae (.of_forall fun p => ?_)).symm
  by_cases hp : p ∈ tsupport f
  · simp [h.eq_zero n p (hs hp).1 (hs hp).2]
  · simp [image_eq_zero_of_notMem_tsupport hp]

/-- Subsequences have the same limit. -/
theorem comp (hw : IsWeakLimit R τ ρ T) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsWeakLimit R (τ ∘ φ) ρ T where
  isFiniteMeasure := hw.isFiniteMeasure
  stronglyMeasurable := hw.stronglyMeasurable
  integrable := hw.integrable
  tendsto F hF hc hs := (hw.tendsto F hF hc hs).comp hφ.tendsto_atTop

end IsWeakLimit

end EmbeddedContact
