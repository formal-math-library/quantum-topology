/-
Limits of thick curves near points off the graph of the limit, and on the graph.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.ThickSequence
import Canon.Lemmas.EmbeddedContact.ManyValued.VerticalBump
import Canon.Lemmas.EmbeddedContact.ThickCurve.Fibre
import Canon.Lemmas.EmbeddedContact.ThickCurve.Monotone
import Canon.Lemmas.EmbeddedContact.ThickCurve.Norm
import Canon.Lemmas.EmbeddedContact.ThickCurve.Radial
import Canon.Lemmas.EmbeddedContact.ThickCurve.Volume

/-!
# Thick curves near their limit

Thick curves over a disc converge weakly to a function with several values. Near a point off its
graph the vertical and the mixed components of the forms tend to zero. A bump function near such a
point is a vertical derivative of a function that vanishes near the graph, so the horizontal
component tends to zero too, because the forms are closed. So no mass is left, and the curves have
no points there.

## Main results

* `EmbeddedContact.IsThickSequence.exists_tendsto_integral_norm`: no mass is left off the graph.
* `EmbeddedContact.IsThickSequence.eventually_exists_norm_sub_lt`: limit points are on the graph.
* `EmbeddedContact.IsThickSequence.eventually_exists_mem`: points of the graph are limit points.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ComplexConjugate

namespace EmbeddedContact

/-- A continuous function with compact support times a function that is continuous near it. -/
theorem integrable_mul_of_hasCompactSupport {U : Set (ℂ × ℂ)} (hU : IsOpen U) {φ ψ : ℂ × ℂ → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) (hψ : ContinuousOn ψ U) :
    Integrable fun p => φ p * ψ p :=
  Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun p hp => by
    have hpU : p ∈ U := hφU (tsupport_mul_subset_left hp)
    exact hφ.continuousAt.mul (hψ.continuousAt (hU.mem_nhds hpU))) hc.mul_right

/-- A closed two-form against the derivative of a function across the horizontal plane. -/
theorem integral_fderiv_mul_horizontal {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hτ : ContDiffOn ℝ ∞ τ U) (hd : ∀ p ∈ U, extDeriv τ p = 0) {g : ℂ × ℂ → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (hgU : tsupport g ⊆ U) (w : ℂ) :
    ∫ p, fderiv ℝ g p (0, w) * τ p ![(1, 0), (I, 0)] =
      (∫ p, fderiv ℝ g p (I, 0) * τ p ![(1, 0), (0, w)]) -
        ∫ p, fderiv ℝ g p (1, 0) * τ p ![(I, 0), (0, w)] := by
  have h1 (x y : ℂ × ℂ) : ContDiffOn ℝ ∞ (fun p => τ p ![x, y]) U :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).contDiff.comp_contDiffOn hτ
  have h2 (v x y : ℂ × ℂ) : Integrable fun p => fderiv ℝ g p v * τ p ![x, y] :=
    integrable_mul_of_hasCompactSupport hU ((hg.continuous_fderiv one_ne_zero).clm_apply
      continuous_const) (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hgU)
      (h1 x y).continuousOn
  have h3 (v x y : ℂ × ℂ) := integral_mul_fderiv_add hU hg hc hgU
    ((h1 x y).of_le (by simp)) v
  have h4 (v x y : ℂ × ℂ) {p : ℂ × ℂ} (hp : p ∈ U) :
      fderiv ℝ (fun p => τ p ![x, y]) p v = fderiv ℝ τ p v ![x, y] := by
    have h5 : HasFDerivAt τ (fderiv ℝ τ p) p :=
      ((hτ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h6 : HasFDerivAt (fun p => τ p ![x, y])
        ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).comp (fderiv ℝ τ p)) p :=
      (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).hasFDerivAt.comp p h5
    rw [h6.fderiv]
    rfl
  have h5 : ∫ p, (fderiv ℝ g p (0, w) * τ p ![(1, 0), (I, 0)] +
      (fderiv ℝ g p (1, 0) * τ p ![(I, 0), (0, w)] -
        fderiv ℝ g p (I, 0) * τ p ![(1, 0), (0, w)])) = 0 := by
    have h6 := integral_add (h3 (0, w) (1, 0) (I, 0)).1
      ((h3 (1, 0) (I, 0) (0, w)).1.sub (h3 (I, 0) (1, 0) (0, w)).1)
    have h7 := integral_sub (h3 (1, 0) (I, 0) (0, w)).1 (h3 (I, 0) (1, 0) (0, w)).1
    rw [(h3 _ _ _).2, (h3 _ _ _).2, sub_zero] at h7
    rw [(h3 _ _ _).2, zero_add] at h6
    refine Eq.trans ?_ (h6.trans h7)
    congr with p
    by_cases hp : p ∈ U
    · have h8 := fderiv_apply_of_extDeriv (hd p hp) (0, w) (1, 0) (I, 0)
      have h9 (x y : ℂ × ℂ) : fderiv ℝ τ p x ![(0, w), y] = -fderiv ℝ τ p x ![y, (0, w)] := by
        simpa only [twoForm_apply] using twoForm_swap (fderiv ℝ τ p x) y (0, w)
      rw [h9, h9] at h8
      simp only [Pi.sub_apply, h4 _ _ _ hp]
      linear_combination (-g p) * h8
    · have h8 : g p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hgU h)
      simp [h8]
  have h6 := integral_add (h2 (0, w) (1, 0) (I, 0))
    ((h2 (1, 0) (I, 0) (0, w)).sub (h2 (I, 0) (1, 0) (0, w)))
  have h7 := integral_sub (h2 (1, 0) (I, 0) (0, w)) (h2 (I, 0) (1, 0) (0, w))
  simp only [Pi.sub_apply] at h6
  linarith

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K R : ℝ} {N : ℕ} {ε : ℕ → ℝ} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {y : ℂ → Fin N → ℂ} {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

/-- The volume of thick curves in compact sets. -/
theorem IsThickSequence.exists_volume_inter_le (h : IsThickSequence J K R N ε Z τ)
    {S : Set (ℂ × ℂ)} (hS : IsCompact S) (hU : S ⊆ ball 0 2 ×ˢ ball 0 R) :
    ∃ M, ∀ᶠ n in atTop, volume (Z n ∩ S) ≤ ENNReal.ofReal (M * ε n ^ 2) := by
  obtain ⟨J', -, hJ'⟩ := h.exists_isThickCurve
  obtain ⟨C, hC⟩ := exists_volume_le K
  refine hS.induction_on (p := fun S => ∃ M, ∀ᶠ n in atTop,
    volume (Z n ∩ S) ≤ ENNReal.ofReal (M * ε n ^ 2)) ⟨0, by simp⟩ ?_ ?_ fun p hp => ?_
  · rintro s t hst ⟨M, hM⟩
    exact ⟨M, hM.mono fun n hn => (measure_mono (inter_subset_inter_right _ hst)).trans hn⟩
  · rintro s t ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
    refine ⟨|M₁| + |M₂|, ?_⟩
    filter_upwards [h₁, h₂] with n hn₁ hn₂
    rw [inter_union_distrib_left, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (measure_union_le _ _).trans (add_le_add (hn₁.trans ?_) (hn₂.trans ?_)) <;>
      refine ENNReal.ofReal_le_ofReal ?_ <;> gcongr <;> exact le_abs_self _
  · have hUo : IsOpen (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) := isOpen_ball.prod isOpen_ball
    obtain ⟨s, hs, hsU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds (hU hp))
    refine ⟨ball p (s / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (by positivity)),
      |C| * K, ?_⟩
    have h1 : Tendsto (fun n => s / 2 + C * ε n) atTop (𝓝 (s / 2 + C * 0)) :=
      (h.tendsto_zero.const_mul C).const_add _
    filter_upwards [h1.eventually_le_const (show s / 2 + C * 0 < s by linarith)] with n hn
    have h2 := hC (J' n) (ε n) _ (Z n) (τ n) (h.pos n) (hJ' n).2 p (s / 2) (by positivity)
      ((closedBall_subset_closedBall hn).trans hsU)
    have h3 : ∫ q in ball p (s / 2 + C * ε n), ‖τ n q‖ ≤ K :=
      (setIntegral_mono_set (h.integrableOn n).norm (.of_forall fun _ => norm_nonneg _)
        ((ball_subset_ball hn).trans (ball_subset_closedBall.trans hsU)).eventuallyLE).trans
        (h.integral_norm_le n)
    rw [← ENNReal.ofReal_toReal (measure_mono inter_subset_right |>.trans_lt
      measure_ball_lt_top).ne]
    refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
    have h4 : 0 ≤ ∫ q in ball p (s / 2 + C * ε n), ‖τ n q‖ :=
      integral_nonneg fun _ => norm_nonneg _
    calc C * ε n ^ 2 * ∫ q in ball p (s / 2 + C * ε n), ‖τ n q‖
        ≤ |C| * ε n ^ 2 * K := by gcongr; exact le_abs_self C
      _ = |C| * K * ε n ^ 2 := by ring

/-- **No mass is left** near points off the graph of the limit. -/
theorem IsThickSequence.exists_tendsto_integral_norm (h : IsThickSequence J K R N ε Z τ)
    (hy : ∀ f : ℂ → ℂ, Continuous f → ContinuousOn (fun x => ∑ i, f (y x i)) (ball 0 2))
    (hv : ∀ f : ℂ × ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball 0 2 ×ˢ ball 0 R →
      Tendsto (fun n => ∫ p, f p * τ n p ![(0, 1), (0, I)]) atTop
        (𝓝 (∫ x in ball 0 2, ∑ i, f (x, y x i))))
    (hm : ∀ f : ℂ × ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball 0 2 ×ˢ ball 0 R →
      ∀ v w, Tendsto (fun n => ∫ p, f p * τ n p ![(v, 0), (0, w)]) atTop
        (𝓝 (∫ x in ball 0 2, ∑ i, f (x, y x i) * (conj w * y' x i v).im)))
    {x₀ z₀ : ℂ} (hx₀ : x₀ ∈ ball (0 : ℂ) 2) (hz₀ : ‖z₀‖ ≤ 1) (hne : ∀ i, y x₀ i ≠ z₀) :
    ∃ s, 0 < s ∧ ball (x₀, z₀) s ⊆ ball 0 2 ×ˢ ball 0 R ∧
      Tendsto (fun n => ∫ p in ball (x₀, z₀) s, ‖τ n p‖) atTop (𝓝 0) := by
  obtain ⟨g, f, e, s, hs, hg, hf, hf01, hf1, hgf, S, hS, hSU, hgS, hfS, hyS⟩ :=
    exists_bump_eq_fderiv h.one_lt hy hx₀ hz₀ hne
  obtain ⟨J', -, hJ'⟩ := h.exists_isThickCurve
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_trace K
  obtain ⟨M, hM⟩ := h.exists_volume_inter_le hS hSU
  have hU : IsOpen (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) := isOpen_ball.prod isOpen_ball
  have hgc : HasCompactSupport g := hS.of_isClosed_subset (isClosed_tsupport g) hgS
  have hfc : HasCompactSupport f := hS.of_isClosed_subset (isClosed_tsupport f) hfS
  refine ⟨s, hs, fun p hp => hSU (hfS (subset_tsupport f (by simp [hf1 p hp]))), ?_⟩
  -- the vertical part
  have h1 : Tendsto (fun n => ∫ p, f p * τ n p ![(0, 1), (0, I)]) atTop (𝓝 0) := by
    have h2 := hv f hf hfc (hfS.trans hSU)
    have h3 (x i) : f (x, y x i) = 0 := image_eq_zero_of_notMem_tsupport fun h => hyS x i (hfS h)
    simpa [h3] using h2
  -- the horizontal part
  have h2 : Tendsto (fun n => ∫ p, f p * τ n p ![(1, 0), (I, 0)]) atTop (𝓝 0) := by
    have h3 (v w : ℂ) :
        Tendsto (fun n => ∫ p, fderiv ℝ g p (v, 0) * τ n p ![(w, 0), (0, e)]) atTop (𝓝 0) := by
      have h4 (x i) : fderiv ℝ g (x, y x i) (v, 0) = 0 := by
        rw [fderiv_of_notMem_tsupport ℝ fun h => hyS x i (hgS h)]
        rfl
      have h5 := hm (fun p => fderiv ℝ g p (v, 0)) ((hg.continuous_fderiv (by simp)).clm_apply
        continuous_const) (hgc.fderiv_apply ℝ (v, 0))
        ((tsupport_fderiv_apply_subset ℝ _).trans (hgS.trans hSU)) w e
      simpa [h4] using h5
    have h4 := (h3 I 1).sub (h3 1 I)
    rw [sub_zero] at h4
    refine h4.congr fun n => ?_
    rw [← integral_fderiv_mul_horizontal hU (hJ' n).2.contDiffOn (hJ' n).2.extDeriv_eq_zero
      (hg.of_le (by simp)) hgc (hgS.trans hSU)]
    congr with p
    by_cases hpS : p ∈ S
    · have hp := hSU hpS
      rcases le_or_gt ‖p.2‖ 1 with h5 | h5
      · rw [hgf p h5]
      · rw [(hJ' n).2.eq_zero p hp fun hpZ => h5.not_ge (h.norm_snd_le n p hpZ
          (mem_ball_zero_iff.1 hp.1) (mem_ball_zero_iff.1 hp.2))]
        simp
    · rw [fderiv_of_notMem_tsupport ℝ fun h => hpS (hgS h),
        image_eq_zero_of_notMem_tsupport fun h => hpS (hfS h)]
      simp
  have h3 : Tendsto (fun n => C * ((∫ p, f p * τ n p ![(1, 0), (I, 0)]) +
      ∫ p, f p * τ n p ![(0, 1), (0, I)]) + |M| * C ^ 2 * ε n) atTop (𝓝 0) := by
    simpa using ((h2.add h1).const_mul C).add (h.tendsto_zero.const_mul (|M| * C ^ 2))
  refine squeeze_zero' (.of_forall fun n => integral_nonneg fun _ => norm_nonneg _) ?_ h3
  filter_upwards [hM] with n hn
  have hτ := (hJ' n).2.contDiffOn.continuousOn
  have hε := h.pos n
  have hi (u v : ℂ × ℂ) : Integrable fun p => f p * τ n p ![u, v] :=
    integrable_mul_of_hasCompactSupport hU hf hfc (hfS.trans hSU)
      ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![u, v]).continuous.comp_continuousOn hτ)
  have hi' : Integrable fun p => f p * ‖τ n p‖ :=
    integrable_mul_of_hasCompactSupport hU hf hfc (hfS.trans hSU) hτ.norm
  -- the support of the form
  set A : Set (ℂ × ℂ) := S ∩ ((ball 0 2 ×ˢ ball 0 R) ∩ τ n ⁻¹' {0}ᶜ) with hA
  have hAm : MeasurableSet A :=
    hS.measurableSet.inter (hτ.isOpen_inter_preimage hU isOpen_compl_singleton).measurableSet
  have hAZ : A ⊆ Z n ∩ S := fun p hp => ⟨by_contra fun h => hp.2.2 ((hJ' n).2.eq_zero p hp.2.1 h),
    hp.1⟩
  have hAv : volume A ≤ ENNReal.ofReal (|M| * ε n ^ 2) :=
    (measure_mono hAZ).trans (hn.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self M)))
  have hAi : Integrable (A.indicator fun _ => C ^ 2 / ε n) :=
    (integrable_indicator_iff hAm).2 (integrableOn_const
      (hAv.trans_lt ENNReal.ofReal_lt_top).ne)
  have hi2 : Integrable fun p => C * (f p * τ n p ![(1, 0), (I, 0)] +
      f p * τ n p ![(0, 1), (0, I)]) := ((hi _ _).add (hi _ _)).const_mul C
  have h4 (p : ℂ × ℂ) : f p * ‖τ n p‖ ≤ C * (f p * τ n p ![(1, 0), (I, 0)] +
      f p * τ n p ![(0, 1), (0, I)]) + A.indicator (fun _ => C ^ 2 / ε n) p := by
    by_cases hpA : p ∈ A
    · have h5 := hC (J' n) (ε n) _ (Z n) (τ n) hε (hJ' n).1 (hJ' n).2 p hpA.2.1
      rw [indicator_of_mem hpA]
      have h6 := mul_le_mul_of_nonneg_left h5 (hf01 p).1
      have h7 : f p * (C ^ 2 / ε n) ≤ 1 * (C ^ 2 / ε n) := by
        gcongr
        exact (hf01 p).2
      rw [one_mul] at h7
      refine h6.trans (le_of_eq_of_le ?_ (add_le_add_right h7 _))
      ring
    · rw [indicator_of_notMem hpA]
      by_cases hpS : p ∈ S
      · have h5 : τ n p = 0 := by_contra fun h => hpA ⟨hpS, hSU hpS, h⟩
        simp [h5]
      · have h5 : f p = 0 := image_eq_zero_of_notMem_tsupport fun h => hpS (hfS h)
        simp [h5]
  calc ∫ p in ball (x₀, z₀) s, ‖τ n p‖ = ∫ p in ball (x₀, z₀) s, f p * ‖τ n p‖ :=
        setIntegral_congr_fun measurableSet_ball fun p hp => by rw [hf1 p hp, one_mul]
    _ ≤ ∫ p, f p * ‖τ n p‖ := setIntegral_le_integral hi'
        (.of_forall fun p => mul_nonneg (hf01 p).1 (norm_nonneg _))
    _ ≤ ∫ p, (C * (f p * τ n p ![(1, 0), (I, 0)] +
          f p * τ n p ![(0, 1), (0, I)]) + A.indicator (fun _ => C ^ 2 / ε n) p) :=
        integral_mono hi' (hi2.add hAi) h4
    _ = C * ((∫ p, f p * τ n p ![(1, 0), (I, 0)]) + ∫ p, f p * τ n p ![(0, 1), (0, I)]) +
          volume.real A * (C ^ 2 / ε n) := by
        rw [integral_add hi2 hAi, integral_const_mul, integral_add (hi _ _) (hi _ _),
          integral_indicator hAm, setIntegral_const, smul_eq_mul]
    _ ≤ _ := by
        have h5 : volume.real A ≤ |M| * ε n ^ 2 :=
          ENNReal.toReal_le_of_le_ofReal (by positivity) hAv
        refine add_le_add_right ((mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq ?_) _
        field_simp

/-- Values near a given value at a point. -/
theorem eventually_exists_norm_sub_lt {D : Set ℂ} (hD : IsOpen D)
    (hy : ∀ f : ℂ → ℂ, Continuous f → ContinuousOn (fun x => ∑ i, f (y x i)) D) {x₀ : ℂ}
    (hx₀ : x₀ ∈ D) (i : Fin N) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 x₀, ∃ j, ‖y x j - y x₀ i‖ < η := by
  have h1 := ((hy (fun z => (max 0 (η - ‖z - y x₀ i‖) : ℝ)) (by fun_prop)).continuousAt
    (hD.mem_nhds hx₀)).norm
  have h2 (x : ℂ) : ‖∑ j, ((max 0 (η - ‖y x j - y x₀ i‖) : ℝ) : ℂ)‖ =
      ∑ j, max 0 (η - ‖y x j - y x₀ i‖) := by
    rw [← ofReal_sum, norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun j _ => le_max_left _ _)]
  simp only [h2] at h1
  have h3 : 0 < ∑ j, max 0 (η - ‖y x₀ j - y x₀ i‖) := by
    refine Finset.sum_pos' (fun j _ => le_max_left _ _) ⟨i, Finset.mem_univ i, ?_⟩
    simp [hη]
  filter_upwards [h1.eventually_const_lt h3] with x hx
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by simpa using hx)
  refine ⟨j, ?_⟩
  rcases lt_max_iff.1 hj with h4 | h4 <;> linarith

/-- **The limits of points** of thick curves are on the graph. -/
theorem IsThickSequence.eventually_exists_norm_sub_lt (h : IsThickSequence J K R N ε Z τ)
    (hy : ∀ f : ℂ → ℂ, Continuous f → ContinuousOn (fun x => ∑ i, f (y x i)) (ball 0 2))
    (hv : ∀ f : ℂ × ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball 0 2 ×ˢ ball 0 R →
      Tendsto (fun n => ∫ p, f p * τ n p ![(0, 1), (0, I)]) atTop
        (𝓝 (∫ x in ball 0 2, ∑ i, f (x, y x i))))
    (hm : ∀ f : ℂ × ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball 0 2 ×ˢ ball 0 R →
      ∀ v w, Tendsto (fun n => ∫ p, f p * τ n p ![(v, 0), (0, w)]) atTop
        (𝓝 (∫ x in ball 0 2, ∑ i, f (x, y x i) * (conj w * y' x i v).im))) {r δ : ℝ} (hr : r < 2)
    (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ p ∈ Z n, ‖p.1‖ ≤ r → ‖p.2‖ < R → ∃ i, ‖p.2 - y p.1 i‖ < δ := by
  obtain ⟨J', -, hJ'⟩ := h.exists_isThickCurve
  obtain ⟨C, hC0, hC⟩ := exists_sq_le_integral_norm K
  have hU : IsOpen (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) := isOpen_ball.prod isOpen_ball
  have key : ∀ᶠ n in atTop, ∀ p ∈ Z n ∩ (closedBall 0 r ×ˢ closedBall 0 1),
      ∃ i, ‖p.2 - y p.1 i‖ < δ := by
    refine ((isCompact_closedBall (0 : ℂ) r).prod (isCompact_closedBall (0 : ℂ) 1)).induction_on
      (p := fun S => ∀ᶠ n in atTop, ∀ p ∈ Z n ∩ S, ∃ i, ‖p.2 - y p.1 i‖ < δ) (by simp) ?_ ?_
      fun p₀ hp₀ => ?_
    · exact fun s t hst ht => ht.mono fun n hn p hp => hn p ⟨hp.1, hst hp.2⟩
    · intro s t hs ht
      filter_upwards [hs, ht] with n hns hnt p hp
      exact hp.2.elim (fun h => hns p ⟨hp.1, h⟩) fun h => hnt p ⟨hp.1, h⟩
    · have hx₀ : p₀.1 ∈ ball (0 : ℂ) 2 := closedBall_subset_ball hr hp₀.1
      have hz₀ : ‖p₀.2‖ ≤ 1 := mem_closedBall_zero_iff.1 hp₀.2
      by_cases hi : ∃ i, y p₀.1 i = p₀.2
      · obtain ⟨i, hi⟩ := hi
        have h1 := EmbeddedContact.eventually_exists_norm_sub_lt isOpen_ball hy hx₀ i (half_pos hδ)
        refine ⟨{p | (∃ j, ‖y p.1 j - y p₀.1 i‖ < δ / 2) ∧ ‖p.2 - p₀.2‖ < δ / 2},
          mem_nhdsWithin_of_mem_nhds (Filter.inter_mem (continuousAt_fst.eventually h1) ?_),
          .of_forall fun n p hp => ?_⟩
        · exact (continuousAt_snd.sub continuousAt_const).norm.eventually_lt_const
            (by simpa using half_pos hδ)
        · obtain ⟨-, ⟨j, hj⟩, hp2⟩ := hp
          refine ⟨j, ?_⟩
          have h2 := norm_sub_le (p.2 - p₀.2) (y p.1 j - p₀.2)
          rw [sub_sub_sub_cancel_right] at h2
          rw [hi] at hj
          linarith
      · obtain ⟨s, hs, hsU, hst⟩ := h.exists_tendsto_integral_norm hy hv hm hx₀ hz₀
          (not_exists.1 hi)
        set t := min (s / 3) C⁻¹ with ht
        have ht0 : 0 < t := by positivity
        have hts : 3 * t ≤ s := by linarith [min_le_left (s / 3) C⁻¹]
        refine ⟨ball p₀ t, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p₀ ht0), ?_⟩
        have h1 := h.tendsto_zero.const_mul C
        rw [mul_zero] at h1
        have h2 := hst.const_mul C
        rw [mul_zero] at h2
        filter_upwards [h1.eventually_le_const ht0, h2.eventually_lt_const (pow_pos ht0 2)]
          with n hn1 hn2 p hp
        have h3 : closedBall p t ⊆ ball p₀ s := fun q hq => by
          have h4 := dist_triangle q p p₀
          have h5 := mem_closedBall.1 hq
          have h6 := mem_ball.1 hp.2
          rw [mem_ball]
          linarith
        have h4 := hC (J' n) (ε n) _ (Z n) (τ n) (h.pos n) (hJ' n).1 (hJ' n).2 p hp.1 t hn1
          (min_le_right _ _) (h3.trans hsU)
        have h5 : ∫ q in ball p t, ‖τ n q‖ ≤ ∫ q in ball p₀ s, ‖τ n q‖ :=
          setIntegral_mono_set ((h.integrableOn n).mono_set hsU).norm
            (.of_forall fun _ => norm_nonneg _) (ball_subset_closedBall.trans h3).eventuallyLE
        exact absurd (h4.trans (mul_le_mul_of_nonneg_left h5 hC0.le)) hn2.not_ge
  filter_upwards [key] with n hn p hp h1 h2
  exact hn p ⟨hp, mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2
    (h.norm_snd_le n p hp (h1.trans_lt hr) h2)⟩

/-- **Points of the graph** are limits of points of thick curves. -/
theorem IsThickSequence.eventually_exists_mem (h : IsThickSequence J K R N ε Z τ)
    (hy : ∀ f : ℂ → ℂ, Continuous f → ContinuousOn (fun x => ∑ i, f (y x i)) (ball 0 2))
    (hv : ∀ f : ℂ × ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball 0 2 ×ˢ ball 0 R →
      Tendsto (fun n => ∫ p, f p * τ n p ![(0, 1), (0, I)]) atTop
        (𝓝 (∫ x in ball 0 2, ∑ i, f (x, y x i)))) {x₀ : ℂ} (hx₀ : x₀ ∈ ball (0 : ℂ) 2) {i : Fin N}
    (hi : ‖y x₀ i‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ p ∈ Z n, ‖p - (x₀, y x₀ i)‖ < δ := by
  obtain ⟨J', -, hJ'⟩ := h.exists_isThickCurve
  have hU : IsOpen (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) := isOpen_ball.prod isOpen_ball
  have hp₀ : (x₀, y x₀ i) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R :=
    ⟨hx₀, mem_ball_zero_iff.2 (hi.trans_lt h.one_lt)⟩
  obtain ⟨s, hs, hsU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hp₀)
  set ρ := min s (δ / 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  set f : ℂ × ℂ → ℝ := fun p => max 0 (ρ - ‖p.1 - x₀‖) * max 0 (ρ - ‖p.2 - y x₀ i‖) with hf
  have hfc : Continuous f := by fun_prop
  have hf0 (p) : 0 ≤ f p := mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hfs : tsupport f ⊆ closedBall (x₀, y x₀ i) ρ := closure_minimal (fun p hp => by
    rw [mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    have h1 := left_ne_zero_of_mul hp
    have h2 := right_ne_zero_of_mul hp
    refine max_le (le_of_not_gt fun h3 => h1 ?_) (le_of_not_gt fun h3 => h2 ?_) <;>
      exact max_eq_left (by dsimp only at h3; linarith)) isClosed_closedBall
  have hfS : HasCompactSupport f :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport f) hfs
  have h1 := hv f hfc hfS (hfs.trans ((closedBall_subset_closedBall (min_le_left _ _)).trans hsU))
  have h2 : 0 < ∫ x in ball 0 2, ∑ j, f (x, y x j) := by
    have h2 : ContinuousOn (fun x => ∑ j, f (x, y x j)) (ball 0 2) := by
      have h3 := hy (fun z => (max 0 (ρ - ‖z - y x₀ i‖) : ℝ)) (by fun_prop)
      have h4 : ContinuousOn (fun x => max 0 (ρ - ‖x - x₀‖)) (ball 0 2) := by fun_prop
      refine (h4.mul (continuous_re.comp_continuousOn h3)).congr fun x _ => ?_
      simp only [hf, Function.comp_apply, Pi.mul_apply]
      rw [← ofReal_sum, ofReal_re, Finset.mul_sum]
    have h3 (x) : 0 ≤ ∑ j, f (x, y x j) := Finset.sum_nonneg fun j _ => hf0 _
    rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall h3)]
    · have h4 := h2.isOpen_inter_preimage isOpen_ball (isOpen_compl_singleton (x := (0 : ℝ)))
      rw [inter_comm]
      refine h4.measure_pos volume ⟨x₀, hx₀, ?_⟩
      have h5 : 0 < f (x₀, y x₀ i) := by
        simp only [hf, sub_self, norm_zero, sub_zero]
        positivity
      exact (h5.trans_le (Finset.single_le_sum (f := fun j => f (x₀, y x₀ j)) (fun j _ => hf0 _)
        (Finset.mem_univ i))).ne'
    · refine .of_bound measure_ball_lt_top (h2.aestronglyMeasurable measurableSet_ball)
        (N * (ρ * ρ)) (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (h3 x)]
      refine (Finset.sum_le_card_nsmul _ _ (ρ * ρ) fun j _ => ?_).trans_eq (by simp)
      exact mul_le_mul (max_le hρ0.le (by linarith [norm_nonneg (x - x₀)]))
        (max_le hρ0.le (by linarith [norm_nonneg (y x j - y x₀ i)])) (le_max_left _ _) hρ0.le
  filter_upwards [h1.eventually_const_lt h2] with n hn
  by_contra! h3
  refine hn.ne' (integral_eq_zero_of_ae (.of_forall fun p => ?_))
  beta_reduce
  rw [Pi.zero_apply]
  by_cases hp : p ∈ closedBall (x₀, y x₀ i) ρ
  · rw [(hJ' n).2.eq_zero p (hsU (closedBall_subset_closedBall (min_le_left _ _) hp)) fun hpZ =>
      (h3 p hpZ).not_gt ?_]
    · simp
    · rw [← dist_eq_norm]
      exact (mem_closedBall.1 hp).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
  · rw [image_eq_zero_of_notMem_tsupport fun h => hp (hfs h), zero_mul]

end EmbeddedContact
