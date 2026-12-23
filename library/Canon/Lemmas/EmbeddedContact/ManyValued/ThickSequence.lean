/-
The fibres of thick curves over a disc.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Limit
import Canon.Lemmas.EmbeddedContact.ManyValued.PointMasses
import Canon.Lemmas.EmbeddedContact.ThickCurve.FibreIntegral
import Canon.Lemmas.EmbeddedContact.ThickCurve.Neighbourhood
import Canon.Lemmas.EmbeddedContact.ThickCurve.Norm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Sequences of thick curves over a disc

The slices of the curves by the planes `{x} × ℂ` have the same integral for all `x`. For almost
every `x` a subsequence has slices of bounded mass and bounded area. It tends to a sum of point
masses, because the integrals over discs are integers.

* `EmbeddedContact.IsThickSequence.integral_fibre`
* `EmbeddedContact.IsThickSequence.ae_exists_subseq`
-/

open Complex MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K R : ℝ} {N : ℕ} {ε : ℕ → ℝ} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}

/-- The set where the curves live. -/
theorem isOpen_bidisc : IsOpen (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) := isOpen_ball.prod isOpen_ball

namespace IsThickSequence

/-- The forms are smooth. -/
theorem contDiffOn_form (h : IsThickSequence J K R N ε Z τ) (n : ℕ) :
    ContDiffOn ℝ ∞ (τ n) (ball 0 2 ×ˢ ball 0 R) := by
  obtain ⟨J', -, hJ'⟩ := h.exists_isThickCurve
  exact (hJ' n).2.contDiffOn

/-- The forms are closed. -/
theorem extDeriv_eq_zero (h : IsThickSequence J K R N ε Z τ) (n : ℕ) (p : ℂ × ℂ)
    (hp : p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) : extDeriv (τ n) p = 0 := by
  obtain ⟨J', -, hJ'⟩ := h.exists_isThickCurve
  exact (hJ' n).2.extDeriv_eq_zero p hp

/-- The forms vanish far from the zero section. -/
theorem eq_zero (h : IsThickSequence J K R N ε Z τ) (n : ℕ) (p : ℂ × ℂ)
    (hp : p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) (hp₁ : 1 < ‖p.2‖) : τ n p = 0 := by
  obtain ⟨J', -, hJ'⟩ := h.exists_isThickCurve
  refine (hJ' n).2.eq_zero p hp fun hpZ => ?_
  exact hp₁.not_ge (h.norm_snd_le n p hpZ (mem_ball_zero_iff.1 hp.1) (mem_ball_zero_iff.1 hp.2))

/-- The forms are integrable. -/
theorem integrableOn (h : IsThickSequence J K R N ε Z τ) (n : ℕ) :
    IntegrableOn (τ n) (ball 0 2 ×ˢ ball 0 R) := by
  obtain ⟨J', -, hJ'⟩ := h.exists_isThickCurve
  exact .of_bound ((isBounded_ball.prod isBounded_ball).measure_lt_top)
    ((h.contDiffOn_form n).continuousOn.aestronglyMeasurable isOpen_bidisc.measurableSet) _
      (ae_restrict_of_forall_mem isOpen_bidisc.measurableSet (hJ' n).2.norm_le)

/-- A subsequence. -/
theorem comp (h : IsThickSequence J K R N ε Z τ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsThickSequence J K R N (ε ∘ φ) (Z ∘ φ) (τ ∘ φ) where
  one_lt := h.one_lt
  contDiffOn := h.contDiffOn
  isNearlyStandard := h.isNearlyStandard
  apply_vertical := h.apply_vertical
  exists_isThickCurve := by
    obtain ⟨J', hJ, hJ'⟩ := h.exists_isThickCurve
    exact ⟨J' ∘ φ, fun u hu => hφ.tendsto_atTop.eventually (hJ u hu), fun n => hJ' (φ n)⟩
  pos n := h.pos _
  tendsto_zero := h.tendsto_zero.comp hφ.tendsto_atTop
  integral_norm_le n := h.integral_norm_le _
  norm_snd_le n := h.norm_snd_le _
  integral_eq n := h.integral_eq _

/-- The integrals over all fibres are `N`. -/
theorem integral_fibre (h : IsThickSequence J K R N ε Z τ) (n : ℕ) {x : ℂ} (hx : x ∈ ball 0 2) :
    ∫ z in ball 0 R, τ n (x, z) ![(0, 1), (0, I)] = N :=
  (integral_fibre_eq (h.contDiffOn_form n) h.one_lt (h.extDeriv_eq_zero n) (h.eq_zero n) hx
    (mem_ball_self two_pos)).trans (h.integral_eq n)

/-- Over almost every point a subsequence of the fibres tends to a sum of point masses. -/
theorem ae_exists_subseq (h : IsThickSequence J K R N ε Z τ) : ∀ᵐ x, x ∈ ball (0 : ℂ) 2 →
    ∃ (φ : ℕ → ℕ) (y : Fin N → ℂ), StrictMono φ ∧ (∀ i, ‖y i‖ ≤ 1) ∧ ∀ g : ℂ → ℂ, Continuous g →
      Tendsto (fun n => ∫ z in ball 0 R, (τ (φ n) (x, z) ![(0, 1), (0, I)] : ℂ) * g z) atTop
        (𝓝 (∑ i, g (y i))) := by
  obtain ⟨J', hJ, hJ'⟩ := h.exists_isThickCurve
  obtain ⟨C, hC, hW⟩ := exists_neighbourhood K
  choose W hWm hWv hWZ using fun n => hW (J' n) (ε n) _ (Z n) (τ n) (h.pos n) isOpen_bidisc
    (hJ' n).2 (h.integrableOn n) (h.integral_norm_le n)
  -- the mass over a point
  let G (n : ℕ) : ℂ × ℂ → ℝ≥0∞ := (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R).indicator fun p => ‖τ n p‖ₑ
  have hG (n : ℕ) : Measurable (G n) := by
    classical
    change Measurable ((ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R).indicator fun p => ‖τ n p‖ₑ)
    rw [← piecewise_eq_indicator]
    exact (h.contDiffOn_form n).continuousOn.enorm.measurable_piecewise continuousOn_const
      isOpen_bidisc.measurableSet
  have hGx (n : ℕ) {x : ℂ} (hx : x ∈ ball 0 2) :
      ∫⁻ z, G n (x, z) = ENNReal.ofReal (∫ z in ball 0 R, ‖τ n (x, z)‖) := by
    have e (z : ℂ) : G n (x, z) = (ball 0 R).indicator (fun z => ‖τ n (x, z)‖ₑ) z := by
      by_cases hz : z ∈ ball 0 R
      · rw [indicator_of_mem hz]
        exact indicator_of_mem (mk_mem_prod hx hz) fun p => ‖τ n p‖ₑ
      · rw [indicator_of_notMem hz]
        exact indicator_of_notMem (fun h => hz h.2) _
    simp only [e]
    rw [lintegral_indicator measurableSet_ball, ofReal_integral_norm_eq_lintegral_enorm
      (integrableOn_fibre (h.contDiffOn_form n) h.one_lt (h.eq_zero n) hx)]
  -- the area of the fibres and the mass over them
  let Q (n : ℕ) (x : ℂ) : ℝ≥0∞ := volume (Prod.mk x ⁻¹' W n) / volume (ball (0 : ℂ) (ε n)) +
    ∫⁻ z, G n (x, z)
  have hQ : ∀ᵐ x, ∃ M : ℕ, ∃ᶠ n in atTop, Q n x ≤ M := by
    have h₁ (n : ℕ) : ∫⁻ x, Q n x ≤ ENNReal.ofReal C + ENNReal.ofReal K := by
      rw [lintegral_add_left ((measurable_measure_prodMk_left (hWm n)).div_const _)]
      refine add_le_add ?_ ?_
      · simp only [div_eq_mul_inv]
        rw [lintegral_mul_const _ (measurable_measure_prodMk_left (hWm n)),
          ← Measure.prod_apply (hWm n), ← Measure.volume_eq_prod, ← div_eq_mul_inv]
        refine ENNReal.div_le_of_le_mul ((hWv n).trans ?_)
        rw [ENNReal.ofReal_mul hC, Complex.volume_ball, ENNReal.ofReal_pow (h.pos n).le]
        gcongr
        refine le_mul_of_one_le_right' ?_
        rw [ENNReal.one_le_coe_iff, ← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_real_pi]
        linarith [Real.two_le_pi]
      · rw [← lintegral_prod _ (hG n).aemeasurable, ← Measure.volume_eq_prod]
        change ∫⁻ p, (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R).indicator (fun p => ‖τ n p‖ₑ) p ≤ _
        rw [lintegral_indicator isOpen_bidisc.measurableSet,
          ← ofReal_integral_norm_eq_lintegral_enorm (h.integrableOn n)]
        exact ENNReal.ofReal_le_ofReal (h.integral_norm_le n)
    have h₂ (n : ℕ) : Measurable (Q n) :=
      ((measurable_measure_prodMk_left (hWm n)).div_const _).add (hG n).lintegral_prod_right'
    have h₃ : ∫⁻ x, liminf (fun n => Q n x) atTop ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal C + ENNReal.ofReal K) (by finiteness)
        ((lintegral_liminf_le h₂).trans ?_)
      exact liminf_le_of_frequently_le' (.of_forall h₁)
    filter_upwards [ae_lt_top (.liminf h₂) h₃] with x hx
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hx.ne
    exact ⟨M, (frequently_lt_of_liminf_lt (by isBoundedDefault) hM).mono fun n hn => hn.le⟩
  filter_upwards [hQ] with x hx hx₂
  obtain ⟨M, hM⟩ := hx
  -- a subsequence with bounded area and mass, far from the boundary
  have hfar : ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 →
      closedBall (x, z) (K * ε n) ⊆ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R := by
    have h₁ : Tendsto (fun n => K * ε n) atTop (𝓝 0) := by simpa using h.tendsto_zero.const_mul K
    filter_upwards [h₁.eventually_lt_const (sub_pos.2 (mem_ball_zero_iff.1 hx₂)),
      h₁.eventually_lt_const (sub_pos.2 h.one_lt)] with n h₂ h₃ z hz
    rw [← closedBall_prod_same]
    exact prod_mono (closedBall_subset_ball' (by rw [dist_zero_right]; linarith))
      (closedBall_subset_ball' (by rw [dist_zero_right]; linarith))
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop (hM.and_eventually hfar)
  let t (n : ℕ) (z : ℂ) : ℝ := τ (φ n) (x, z) ![(0, 1), (0, I)]
  let S (n : ℕ) : Set ℂ := {z | (x, z) ∈ Z (φ n) ∧ ‖z‖ < R}
  have hS (n) (z) (hz : z ∈ S n) : ‖z‖ ≤ 1 :=
    h.norm_snd_le (φ n) _ hz.1 (mem_ball_zero_iff.1 hx₂) hz.2
  have hSW (n) (z) (hz : z ∈ S n) : ball z (ε (φ n)) ⊆ Prod.mk x ⁻¹' W (φ n) := fun w hw =>
    hWZ (φ n) _ hz.1 ((hφ' n).2 z (hS n z hz)) (by
      rw [mem_ball, Prod.dist_eq, dist_self]
      exact max_lt (h.pos _) hw)
  have hSv (n) : volume (Prod.mk x ⁻¹' W (φ n)) ≤ M * volume (ball (0 : ℂ) (ε (φ n))) :=
    (ENNReal.div_le_iff (measure_ball_pos _ _ (h.pos _)).ne' measure_ball_lt_top.ne).1
      (le_self_add.trans (hφ' n).1)
  have hmass (n) : ∫ z in ball 0 R, ‖τ (φ n) (x, z)‖ ≤ M := by
    have := le_add_self.trans (hφ' n).1
    rwa [hGx (φ n) hx₂, ENNReal.ofReal_le_natCast] at this
  choose c hc hcS using fun n => exists_cover_of_volume_le (h.pos (φ n)) (hSW n) (hSv n) (hS n)
  have hi (n) := integrableOn_fibre (h.contDiffOn_form (φ n)) h.one_lt (h.eq_zero (φ n)) hx₂
  have ht (n) : IntegrableOn (t n) (ball 0 R) :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(0, 1), (0, I)]).integrable_comp (hi n)
  have h0 (n) (z) (hz : z ∈ ball 0 R) (hzS : z ∉ S n) : τ (φ n) (x, z) = 0 :=
    (hJ' (φ n)).2.eq_zero _ ⟨hx₂, hz⟩ fun hZ => hzS ⟨hZ, mem_ball_zero_iff.1 hz⟩
  have hB (n) : ∫ z in ball 0 R, |t n z| ≤ M := by
    refine (setIntegral_mono_on (ht n).abs (hi n).norm measurableSet_ball fun z _ => ?_).trans
      (hmass n)
    simpa using (τ (φ n) (x, z)).le_opNorm ![(0, 1), (0, I)]
  have hK : 0 ≤ K := (integral_nonneg fun _ => norm_nonneg _).trans (h.integral_norm_le 0)
  have hneg : Tendsto (fun n => ∫ z in ball 0 R, max (-t n z) 0) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (integral_nonneg fun z =>
      le_max_right _ _), fun a ha => ?_⟩
    have h₁ : Tendsto (fun n => K * M * Real.pi * ε (φ n)) atTop (𝓝 0) := by
      simpa using (h.tendsto_zero.comp hφ.tendsto_atTop).const_mul (K * M * Real.pi)
    filter_upwards [h₁.eventually_lt_const (half_pos ha), hφ.tendsto_atTop.eventually
      (Metric.tendstoUniformlyOn_iff.1 hJ (a / (2 * (M + 1))) (by positivity))] with n h₂ h₃
    set e := a / (2 * (M + 1)) with he
    have he₀ : 0 < e := by positivity
    have hε := h.pos (φ n)
    set A := Prod.mk x ⁻¹' W (φ n)
    have hA : MeasurableSet A := measurable_prodMk_left (hWm _)
    have hAv : volume.real A ≤ M * (ε (φ n) ^ 2 * Real.pi) := by
      have := ENNReal.toReal_mono (by finiteness) (hSv n)
      rw [ENNReal.toReal_mul, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hε.le] at this
      simpa [measureReal_def] using this
    have h₄ (z) (hz : z ∈ ball 0 R) : max (-t n z) 0 ≤
        A.indicator (fun _ => K / ε (φ n)) z + e * ‖τ (φ n) (x, z)‖ := by
      by_cases hτ : τ (φ n) (x, z) = 0
      · have : 0 ≤ A.indicator (fun _ => K / ε (φ n)) z :=
          indicator_nonneg (fun _ _ => by positivity) _
        simpa [t, hτ] using this
      have hzA : z ∈ A := hSW n z (of_not_not fun hzS => hτ (h0 n z hz hzS)) (mem_ball_self hε)
      rw [indicator_of_mem hzA]
      refine max_le ?_ (by positivity)
      have hp : (x, z) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R := ⟨hx₂, hz⟩
      have h₅ := (hJ' (φ n)).2.neg_le _ hp (0, 1)
      have h₆ := h.apply_vertical _ hp 1
      have h₇ := h₃ _ hp
      rw [dist_comm, dist_eq_norm] at h₇
      set d := (J' (φ n) (x, z) - J (x, z)) (0, 1) with hd
      have hdn : ‖d‖ ≤ e := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        simpa using h₇.le
      have h₈ : J' (φ n) (x, z) (0, 1) = (0, I) + d := by
        rw [hd, sub_apply, h₆, mul_one]
        abel
      have h₉ : |twoForm (τ (φ n) (x, z)) (0, 1) d| ≤ e * ‖τ (φ n) (x, z)‖ := by
        rw [twoForm_apply]
        refine ((τ (φ n) (x, z)).le_opNorm _).trans ?_
        rw [Fin.prod_univ_two, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simpa using hdn
      rw [← twoForm_apply, h₈, map_add, twoForm_apply] at h₅
      have h₁₀ : ‖((0 : ℂ), (1 : ℂ))‖ = 1 := by simp
      rw [h₁₀, one_pow, mul_one] at h₅
      have := le_abs_self (twoForm (τ (φ n) (x, z)) (0, 1) d)
      change -(τ (φ n) (x, z) ![(0, 1), (0, I)]) ≤ _
      linarith
    have h₅ : IntegrableOn (A.indicator fun _ => K / ε (φ n)) (ball 0 R) :=
      (integrableOn_const (by finiteness)).indicator hA
    refine (setIntegral_mono_on ((ht n).neg.sup (integrable_zero _ _ _))
      (h₅.add ((hi n).norm.const_mul e)) measurableSet_ball h₄).trans_lt ?_
    rw [integral_add' h₅ ((hi n).norm.const_mul e), integral_const_mul, setIntegral_indicator hA,
      setIntegral_const, smul_eq_mul]
    have h₆ : volume.real (ball 0 R ∩ A) ≤ M * (ε (φ n) ^ 2 * Real.pi) :=
      (measureReal_mono inter_subset_right (by
        refine ne_top_of_le_ne_top (by finiteness) (hSv n))).trans hAv
    have h₇ : volume.real (ball 0 R ∩ A) * (K / ε (φ n)) ≤ K * M * Real.pi * ε (φ n) := by
      refine (mul_le_mul_of_nonneg_right h₆ (by positivity)).trans_eq ?_
      field_simp
    have h₈ : e * ∫ z in ball 0 R, ‖τ (φ n) (x, z)‖ ≤ a / 2 := by
      refine (mul_le_mul_of_nonneg_left (hmass n) he₀.le).trans ?_
      rw [he, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [M.cast_nonneg (α := ℝ)]
    linarith
  obtain ⟨ψ, y, hψ, hy, hψy⟩ := exists_subseq_tendsto_sum (t := t) (S := S) (N := N) (B := M)
    (η := fun n => 2 * ε (φ n)) h.one_lt ht (fun n z hz hzS => by simp [t, h0 n z hz hzS]) hB hneg
    hc hcS (by simpa using (h.tendsto_zero.comp hφ.tendsto_atTop).const_mul 2)
    (fun n p r hr hp hrS => (hJ' (φ n)).2.exists_integral_ball_eq hr (fun z hz => ⟨hx₂, hp hz⟩)
      fun z hz hZ => hrS z ⟨hZ, mem_ball_zero_iff.1 (hp (mem_closedBall.2 hz.le))⟩ hz)
    fun n => h.integral_fibre (φ n) hx₂
  exact ⟨φ ∘ ψ, y, hφ.comp hψ, hy, hψy⟩

end IsThickSequence

end EmbeddedContact

