import Canon.Lemmas.ComplementaryLemmas.FreeField.OneParticle
import Canon.Lemmas.ComplementaryLemmas.FreeField.TwoPoint
import Canon.Lemmas.ComplementaryLemmas.SchwartzTruncation

/-!
# Locality of the free scalar field

If the supports of two real test functions are spacelike to each other, the inner product of the
one-particle states that they create is real. This is what makes the fields commute. For test
functions with compact support it follows from the two-point function at spacelike vectors, and
these are dense.
-/

open MeasureTheory Complex ProbabilityTheory Filter
open scoped SchwartzMap Topology InnerProductSpace

noncomputable section

namespace ComplementaryLemmas.FreeField

variable {k : ℕ} {m : ℝ}

/-- At spacelike vectors the two-point function has a limit, which is real and even. -/
theorem tendsto_twoPoint (hm : 0 < m) {ξ : Fin (k + 1) → ℝ}
    (hξ : Lorentz.minkowskiForm (k + 1) ξ < 0) :
    Tendsto (fun ε => twoPoint m ε ξ) (𝓝[>] 0)
      (𝓝 (laplace k m (√(-Lorentz.minkowskiForm (k + 1) ξ) : ℝ))) := by
  set Q := Lorentz.minkowskiForm (k + 1) ξ
  have h₁ : ContinuousAt
      (fun ε : ℝ => laplace k m ((ε ^ 2 - Q - 2 * ε * ξ 0 * I) ^ (2⁻¹ : ℂ))) 0 := by
    have h₂ : 0 < (((0 : ℝ) : ℂ) ^ 2 - Q - 2 * (0 : ℝ) * ξ 0 * I).re := by simpa using hξ
    refine ContinuousAt.comp (g := laplace k m) (analyticAt_laplace hm
      ((Real.sqrt_pos.2 h₂).trans_le (sqrt_re_le h₂))).continuousAt ?_
    exact (by fun_prop : ContinuousAt (fun ε : ℝ => (ε : ℂ) ^ 2 - Q - 2 * ε * ξ 0 * I) 0).cpow
      continuousAt_const (Or.inl h₂)
  have h₃ := h₁.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine (h₃.congr' ?_).trans_eq ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (twoPoint_eq_laplace hm hε hξ).symm
  · congr 2
    rw [Real.sqrt_eq_rpow, ofReal_cpow (neg_nonneg.2 hξ.le)]
    push_cast
    norm_num

/-- The regularised two-point function is bounded at vectors whose spacelike square is bounded
away from zero. -/
theorem norm_twoPoint_le (hm : 0 < m) {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε)
    {ξ : Fin (k + 1) → ℝ} (hξ : Lorentz.minkowskiForm (k + 1) ξ ≤ -c) :
    ‖twoPoint m ε ξ‖ ≤ ∫ p, Real.exp (-(√c * p 0)) ∂shellMeasure (k + 1) m := by
  rw [twoPoint_eq_laplace hm hε (by linarith)]
  set w : ℂ := ε ^ 2 - Lorentz.minkowskiForm (k + 1) ξ - 2 * ε * ξ 0 * I with hw
  have h₁ : c ≤ w.re := by
    have : w.re = ε ^ 2 - Lorentz.minkowskiForm (k + 1) ξ := by simp [hw, ← ofReal_pow]
    rw [this]
    nlinarith [sq_nonneg ε]
  have h₂ : √c ≤ (w ^ (2⁻¹ : ℂ)).re := (Real.sqrt_le_sqrt h₁).trans (sqrt_re_le (hc.trans_le h₁))
  have hc' := Real.sqrt_pos.2 hc
  refine norm_complexMGF_le_mgf.trans (integral_mono_ae ?_ (integrable_exp_neg_time hm hc') ?_)
  · refine (integrable_exp_neg_time hm (hc'.trans_le h₂)).congr (ae_of_all _ fun p => ?_)
    simp only [mul_neg]
  · refine (ae_shellMeasure hm).mono fun p hp => ?_
    have h₀ : 0 < p 0 := hp.1.2 0 rfl
    simp only [mul_neg, Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right h₂ h₀.le

/-- With the regularising factor `e^{-ε p₀}`, the inner product of the wave functions of two test
functions is the integral of the test functions against the regularised two-point function. -/
theorem integral_exp_mul_wave (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) (f g : 𝓢(Fin (k + 1) → ℝ, ℝ)) :
    ∫ p, exp (-(ε * p 0)) * (starRingEnd ℂ (wave f p) * wave g p) ∂shellMeasure (k + 1) m =
      ∫ x : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ), twoPoint m ε (x.2 - x.1) * (f x.1 * g x.2) := by
  set μ := shellMeasure (k + 1) m
  set F : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) → ℂ := fun p x =>
    exp (-(ε * p 0) + I * Minkowski.pairing (k + 1) p (x.2 - x.1)) * (f x.1 * g x.2) with hF
  have h₁ (p : Fin (k + 1) → ℝ) :
      exp (-(ε * p 0)) * (starRingEnd ℂ (wave f p) * wave g p) = ∫ x, F p x := by
    rw [wave_apply, wave_apply, ← integral_conj, ← integral_prod_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hF, map_mul, conj_ofReal, ← exp_conj, conj_I, map_sub, ofReal_sub]
    rw [Complex.exp_add, mul_sub, sub_eq_add_neg, Complex.exp_add, neg_mul]
    ring
  have hFc : Continuous (Function.uncurry F) := by
    have hf := f.continuous
    have hg := g.continuous
    simp only [Function.uncurry_def, hF, pairing_apply]
    fun_prop
  have hFi : Integrable (Function.uncurry F) (μ.prod volume) := by
    have h₂ : Integrable (fun x : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) => ‖f x.1‖ * ‖g x.2‖) :=
      f.integrable.norm.mul_prod g.integrable.norm
    refine ((integrable_exp_neg_time hm hε).mul_prod h₂).mono' hFc.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simp only [Function.uncurry, hF, norm_mul, norm_exp, norm_real]
    simp
  simp only [h₁]
  rw [integral_integral_swap hFi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [hF, integral_mul_const, twoPoint, μ]

/-- The regularised two-point function is continuous. -/
theorem continuous_twoPoint (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun ξ : Fin (k + 1) → ℝ => twoPoint m ε ξ := by
  refine continuous_of_dominated (bound := fun p => Real.exp (-(ε * p 0))) (fun ξ => ?_)
    (fun ξ => ae_of_all _ fun p => ?_) (integrable_exp_neg_time hm hε) (ae_of_all _ fun p => ?_)
  · simp only [pairing_apply]
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [norm_exp]
    simp
  · simp only [pairing_apply]
    fun_prop

/-- Locality for test functions with compact support: if the supports of `f` and `g` are spacelike
to each other, the inner product of their wave functions on the mass shell is real. -/
theorem im_integral_wave_of_hasCompactSupport (hm : 0 < m) {f g : 𝓢(Fin (k + 1) → ℝ, ℝ)}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (h : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, Lorentz.minkowskiForm (k + 1) (y - x) < 0) :
    (∫ p, starRingEnd ℂ (wave f p) * wave g p ∂shellMeasure (k + 1) m).im = 0 := by
  set μ := shellMeasure (k + 1) m
  set Q := Lorentz.minkowskiForm (k + 1)
  obtain ⟨c, hc, hcQ⟩ := (hf.isCompact.prod hg.isCompact).exists_forall_le'
    (f := fun x => -Q (x.2 - x.1)) (a := 0)
    (continuous_form.comp (continuous_snd.sub continuous_fst)).neg.continuousOn
    fun x hx => neg_pos.2 (h x.1 hx.1 x.2 hx.2)
  have hzero {x : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)} (hx : x ∉ tsupport f ×ˢ tsupport g) :
      (f x.1 * g x.2 : ℂ) = 0 := by
    rw [Set.mem_prod, not_and_or] at hx
    rcases hx with hx | hx <;> simp [image_eq_zero_of_notMem_tsupport hx]
  -- remove the regularising factor
  have h₁ : Tendsto (fun ε : ℝ =>
      ∫ p, exp (-(ε * p 0)) * (starRingEnd ℂ (wave f p) * wave g p) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ p, starRingEnd ℂ (wave f p) * wave g p ∂μ)) := by
    have hi : Integrable (fun p => starRingEnd ℂ (wave f p) * wave g p) μ :=
      ((wave f).memLp 2 μ).star.integrable_mul ((wave g).memLp 2 μ)
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun ε => ?_)
      ?_ hi.norm (ae_of_all _ fun p => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine (ae_shellMeasure hm).mono fun p hp => ?_
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [norm_exp, Real.exp_le_one_iff]
      have h₀ : 0 < p 0 := hp.1.2 0 rfl
      simpa using mul_nonneg (le_of_lt hε) h₀.le
    · have : Continuous fun ε : ℝ => exp (-(ε * p 0)) * (starRingEnd ℂ (wave f p) * wave g p) := by
        fun_prop
      exact (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  -- the regularised two-point function converges
  have h₂ : Tendsto (fun ε : ℝ =>
      ∫ x : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ), twoPoint m ε (x.2 - x.1) * (f x.1 * g x.2))
      (𝓝[>] 0) (𝓝 (∫ x : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ),
        laplace k m (√(-Q (x.2 - x.1)) : ℝ) * (f x.1 * g x.2))) := by
    have hi : Integrable (fun x : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) => (f x.1 * g x.2 : ℂ)) :=
      f.integrable.ofReal.mul_prod g.integrable.ofReal
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hi.norm.const_mul
      (∫ p, Real.exp (-(√c * p 0)) ∂μ)) (ae_of_all _ fun x => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ((continuous_twoPoint hm hε).comp
        (continuous_snd.sub continuous_fst)).aestronglyMeasurable.mul hi.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ tsupport f ×ˢ tsupport g
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (norm_twoPoint_le hm hc hε (by linarith [hcQ x hx])) (norm_nonneg _)
      · simp [hzero hx]
    · by_cases hx : x ∈ tsupport f ×ˢ tsupport g
      · exact (tendsto_twoPoint hm (h x.1 hx.1 x.2 hx.2)).mul_const _
      · simp [hzero hx]
  have h₃ := tendsto_nhds_unique (h₁.congr' ?_) h₂
  · rw [h₃]
    have h₄ (x : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) :
        laplace k m (√(-Q (x.2 - x.1)) : ℝ) * (f x.1 * g x.2) =
          ((mgf (fun p => -p 0) μ √(-Q (x.2 - x.1)) * (f x.1 * g x.2) : ℝ) : ℂ) := by
      rw [laplace, complexMGF_ofReal]
      push_cast
      rfl
    simp only [h₄, integral_complex_ofReal, ofReal_im]
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integral_exp_mul_wave hm hε f g

/-- The inner product of the one-particle states that two test functions create. -/
theorem inner_create {n : ℕ} (f g : 𝓢(Fin n → ℝ, ℝ)) : ⟪create n m f, create n m g⟫_ℂ =
    ∫ p, starRingEnd ℂ (wave f p) * wave g p ∂shellMeasure n m := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_create (m := m) f, coeFn_create (m := m) g] with p h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, mul_comm]

/-- Locality: if the supports of the test functions `f` and `g` are spacelike to each other, the
inner product of the one-particle states that they create is real. -/
theorem im_inner_create {n : ℕ} (hm : 0 < m) {f g : 𝓢(Fin n → ℝ, ℝ)}
    (h : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, Lorentz.minkowskiForm n (x - y) < 0) :
    (⟪create n m f, create n m g⟫_ℂ).im = 0 := by
  cases n with
  | zero =>
    have h₀ : ⟪create 0 m f, create 0 m g⟫_ℂ = ∫ p, 0 ∂shellMeasure 0 m := by
      rw [L2.inner_def]
      refine integral_congr_ae ((ae_shellMeasure hm).mono fun p hp => ?_)
      exact absurd hp.1.1 (by simp [← pairing_self, pairing_apply])
    simp [h₀]
  | succ k =>
    have h₁ : Tendsto (fun j => (⟪create (k + 1) m (truncate f j),
        create (k + 1) m (truncate g j)⟫_ℂ).im) atTop
        (𝓝 (⟪create (k + 1) m f, create (k + 1) m g⟫_ℂ).im) :=
      (continuous_im.tendsto _).comp
        ((((create (k + 1) m).continuous.tendsto f).comp (tendsto_truncate f)).inner
          (((create (k + 1) m).continuous.tendsto g).comp (tendsto_truncate g)))
    refine tendsto_nhds_unique h₁ ((tendsto_congr fun j => ?_).2 tendsto_const_nhds)
    rw [inner_create]
    refine im_integral_wave_of_hasCompactSupport hm (hasCompactSupport_truncate f j)
      (hasCompactSupport_truncate g j) fun x hx y hy => ?_
    have := h x (tsupport_truncate_subset f j hx) y (tsupport_truncate_subset g j hy)
    rwa [← neg_sub, QuadraticMap.map_neg] at this

end ComplementaryLemmas.FreeField
