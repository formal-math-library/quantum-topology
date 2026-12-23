/-
Cauchy-Riemann operators on the strip with a tamed leading term: estimates in `L²`, with weights
and summed over the windows of length one.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cauchy-Riemann operators on the strip with a tamed leading term

Let `E` be a finite-dimensional space with a skew form `ω`, let `F₀`, `F₁` be isotropic subspaces
meeting in zero and let `J x` be endomorphisms, bounded on the strip and continuous in the point `x`,
with `ω v (J x v) ≥ c ‖v‖²` for `c > 0`.  For a continuously differentiable `ξ` of compact
support with values in `F₀` at `s = 0` and in `F₁` at `s = 1`
the form `ω (∂ξ/∂s) (∂ξ/∂t)` has integral zero over the strip.  So `∂ξ/∂t`, hence `∂ξ/∂s`, hence,
the two subspaces being transverse, `ξ` itself is bounded in `L²` by
`D ξ = ∂ξ/∂s + J ∂ξ/∂t`.  With the weights `1 / cosh (δ (t - c))` this gives the exponentially
localised bound of `ξ` in `L²` of a window by the right-hand side, and hence, for `q ≥ 1`, the
bound of `∑ⱼ (∫_{window j} ‖ξ‖²) ^ q` by `∫ ‖D ξ‖ ^ (2 q)`.

## Main results

* `FloerAnalysis.integral_form_fderiv_eq_zero`: the integral of the form vanishes.
* `FloerAnalysis.exists_integral_sq_le_tamed`: the bound in `L²`.
* `FloerAnalysis.exists_integral_weighted_sq_le_tamed`: the bound with weights.
* `FloerAnalysis.exists_sum_window_rpow_le_tamed`: the bound summed over windows.
-/

open MeasureTheory Set

noncomputable section

namespace FloerAnalysis

/-- A function of compact support on the plane vanishes outside a horizontal band. -/
theorem exists_band_of_hasCompactSupport {E : Type*} [Zero E] {f : ℝ × ℝ → E}
    (hf : HasCompactSupport f) : ∃ R > 0, ∀ p : ℝ × ℝ, R ≤ |p.2| → f p = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0 + 1, by positivity, fun p hp => ?_⟩
  by_contra h
  have h1 : ‖p‖ ≤ R := mem_closedBall_zero_iff.1 (hR (subset_tsupport f h))
  have h2 : |p.2| ≤ ‖p‖ := norm_snd_le p
  linarith [le_max_left R 0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A continuous factor times the squared norm of a map of compact support is integrable over the
strip. -/
theorem integrableOn_strip_mul_sq {w : ℝ × ℝ → ℝ} {f : ℝ × ℝ → E} (hw : Continuous w)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    IntegrableOn (fun p => w p * ‖f p‖ ^ 2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  refine ((hw.mul (hf.norm.pow 2)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hc.isCompact fun p hp =>
      subset_tsupport _ fun h => hp ?_)).integrableOn
  simp [h]

omit [NormedSpace ℝ E] in
/-- The squared norm of a map of compact support is integrable over the strip. -/
theorem integrableOn_strip_sq {f : ℝ × ℝ → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    IntegrableOn (fun p => ‖f p‖ ^ 2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  simpa using integrableOn_strip_mul_sq continuous_const hf hc (w := fun _ => 1)

/-- The value `∂ξ/∂s + J ∂ξ/∂t` of a map of compact support with a continuous field `J` is
continuous and of compact support. -/
theorem continuous_hasCompactSupport_op {J : ℝ × ℝ → E →L[ℝ] E} (hJ : Continuous J)
    {ξ : ℝ × ℝ → E} (hξ : ContDiff ℝ 1 ξ) (hc : HasCompactSupport ξ) :
    Continuous (fun p => fderiv ℝ ξ p (1, 0) + J p (fderiv ℝ ξ p (0, 1))) ∧
      HasCompactSupport (fun p => fderiv ℝ ξ p (1, 0) + J p (fderiv ℝ ξ p (0, 1))) := by
  refine ⟨((hξ.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
    (hJ.clm_apply
      ((hξ.continuous_fderiv one_ne_zero).clm_apply continuous_const)),
    HasCompactSupport.of_support_subset_isCompact (hc.fderiv ℝ).isCompact fun p hp =>
      subset_tsupport _ fun h => hp ?_⟩
  simp [h]

variable [FiniteDimensional ℝ E] {ξ : ℝ × ℝ → E}

variable {ω : E →L[ℝ] E →L[ℝ] ℝ} {F₀ F₁ : Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
/-- For boundary values in two isotropic subspaces the form on the two derivatives has integral
zero over the strip. -/
theorem integral_form_fderiv_eq_zero (hω : ∀ v w, ω v w = -ω w v)
    (h₀ : ∀ v ∈ F₀, ∀ w ∈ F₀, ω v w = 0) (h₁ : ∀ v ∈ F₁, ∀ w ∈ F₁, ω v w = 0)
    (hξ : ContDiff ℝ 1 ξ) (hc : HasCompactSupport ξ) (hb₀ : ∀ t, ξ (0, t) ∈ F₀)
    (hb₁ : ∀ t, ξ (1, t) ∈ F₁) :
    ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, ω (fderiv ℝ ξ p (1, 0)) (fderiv ℝ ξ p (0, 1)) = 0 := by
  have hd : Differentiable ℝ ξ := hξ.differentiable one_ne_zero
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  set a : ℝ × ℝ → E := fun p => fderiv ℝ ξ p (1, 0)
  have ha : Continuous a := (hξ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have has : HasCompactSupport a := hc.fderiv_apply ℝ (1, 0)
  have hint : ∀ f : ℝ × ℝ → ℝ, Continuous f → (∀ p, a p = 0 → f p = 0) → IntegrableOn f S :=
    fun f hf h => (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      has.isCompact fun p hp => subset_tsupport _ fun h' => hp (h p h'))).integrableOn
  have iA : ∀ v : ℝ × ℝ, IntegrableOn (fun p => ω (a p) (ξ (p + v))) S := fun v =>
    hint _ ((ω.continuous.comp ha).clm_apply
      (hξ.continuous.comp (continuous_id.add continuous_const))) fun p h => by simp [h]
  have iB : ∀ v : ℝ × ℝ, IntegrableOn (fun p => ω (ξ p) (a (p + v))) S := fun v =>
    (((ω.continuous.comp hξ.continuous).clm_apply
      (ha.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hc.isCompact fun p hp =>
        subset_tsupport _ fun h' => hp (by simp [h']))).integrableOn
  -- the derivative along `s` of the form on the map and a translate integrates to zero
  have hftc : ∀ h : ℝ, (∫ p in S, ω (a p) (ξ (p + (0, h)))) +
      ∫ p in S, ω (ξ p) (a (p + (0, h))) = 0 := fun h => by
    rw [← integral_add (iA (0, h)) (iB (0, h))]
    have i := (iA (0, h)).add (iB (0, h))
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at i
    simp only [S, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    refine (integral_prod_symm _ i).trans (integral_eq_zero_of_ae (Filter.Eventually.of_forall
      fun t => ?_))
    simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      Pi.zero_apply, Pi.add_apply]
    have hda : ∀ c s, HasDerivAt (fun s => ξ (s, c)) (a (s, c)) s := fun c s =>
      (hd _).hasFDerivAt.comp_hasDerivAt (f := fun s => (s, c)) s
        ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    have hder : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => ω (ξ (s, t)) (ξ (s, t + h)))
        (ω (a (s, t)) (ξ ((s, t) + (0, h))) + ω (ξ (s, t)) (a ((s, t) + (0, h)))) s := fun s _ => by
      simpa using (ω.hasFDerivAt.comp_hasDerivAt s (hda t s)).clm_apply (hda (t + h) s)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      h₁ _ (hb₁ t) _ (hb₁ (t + h)), h₀ _ (hb₀ t) _ (hb₀ (t + h)), sub_zero]
  have hshift : ∀ (h : ℝ) (G : ℝ × ℝ → ℝ), ∫ p in S, G (p + (0, h)) = ∫ p in S, G p := fun h G => by
    have e : ∀ p : ℝ × ℝ, (p + (0, h) ∈ S ↔ p ∈ S) := fun p => by simp [S]
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    rw [← integral_indicator (measurableSet_Icc.prod .univ),
      ← integral_indicator (measurableSet_Icc.prod .univ),
      ← integral_add_right_eq_self (μ := volume) (S.indicator G) ((0 : ℝ), h)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [indicator, e]
    rfl
  -- so the form on `a` and a symmetric difference integrates to zero
  have hdiff : ∀ h : ℝ,
      ∫ p in S, ω (a p) ((2 * h)⁻¹ • (ξ (p + (0, h)) - ξ (p + (0, -h)))) = 0 := fun h => by
    have h2 : ∫ p in S, ω (ξ p) (a (p + (0, h))) =
        -∫ p in S, ω (a p) (ξ (p + (0, -h))) := by
      rw [← hshift (-h), ← integral_neg]
      refine setIntegral_congr_fun (measurableSet_Icc.prod .univ) fun p _ => ?_
      simp only [add_assoc, Prod.mk_add_mk, add_zero, neg_add_cancel, ← Prod.zero_eq_mk]
      exact hω _ _
    simp only [map_smul, map_sub, smul_eq_mul, integral_const_mul,
      integral_sub (iA (0, h)) (iA (0, -h))]
    rw [show (∫ p in S, ω (a p) (ξ (p + (0, h)))) - ∫ p in S, ω (a p) (ξ (p + (0, -h))) = 0 by
      linarith [hftc h], mul_zero]
  obtain ⟨M, hM⟩ := (hξ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hu : ∀ n, 0 < u n := fun n => by positivity
  set ψ : ℕ → ℝ × ℝ → E := fun n p =>
    (2 * u n)⁻¹ • (ξ (p + (0, u n)) - ξ (p + (0, -u n)))
  have hlim : ∀ p, Filter.Tendsto (fun n => ψ n p) Filter.atTop
      (nhds (fderiv ℝ ξ p (0, 1))) := fun p => by
    have hl : ∀ σ : ℝ, HasDerivAt (fun r : ℝ => ξ (p + (0, σ * r)))
        (σ • fderiv ℝ ξ p (0, 1)) 0 := fun σ => by
      have h1 : HasDerivAt (fun r : ℝ => p + ((0 : ℝ), σ * r)) ((0 : ℝ), σ) 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
          ((hasDerivAt_id (0 : ℝ)).const_mul σ)).const_add p
      have h2 := (hd p).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
      rwa [show ((0 : ℝ), σ) = σ • ((0 : ℝ), (1 : ℝ)) by simp, map_smul] at h2
    have h := (hasDerivAt_iff_tendsto_slope_zero.1 ((hl 1).sub (hl (-1)))).comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Filter.Eventually.of_forall fun n => (hu n).ne'⟩)
    have h' := h.const_smul (2⁻¹ : ℝ)
    convert h' using 2 with n
    · simp [ψ, u, smul_smul, mul_comm]
    · simp [← two_smul ℝ, smul_smul]
  have hbound : ∀ n p, ‖ψ n p‖ ≤ M := fun n p => by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x) (fun x _ => hM x)
      convex_univ (mem_univ (p + ((0 : ℝ), -u n))) (mem_univ (p + ((0 : ℝ), u n)))
    have e : ‖(p + ((0 : ℝ), u n)) - (p + ((0 : ℝ), -u n))‖ = 2 * u n := by
      simp [Prod.norm_def, (hu n).le, two_mul]
    rw [e] at h
    simp only [ψ]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith [hu n]),
      inv_mul_le_iff₀ (by linarith [hu n]), mul_comm]
    exact h
  have hF : ∀ n, Continuous fun p => ω (a p) (ψ n p) := fun n =>
    (ω.continuous.comp ha).clm_apply (((hξ.continuous.comp (continuous_id.add continuous_const)).sub
      (hξ.continuous.comp (continuous_id.add continuous_const))).fun_const_smul _)
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (F := fun n p => ω (a p) (ψ n p)) (fun p => ‖ω‖ * M * ‖a p‖)
    (fun n => (hF n).aestronglyMeasurable)
    (hint _ (continuous_const.mul ha.norm) fun p h => by simp [h])
    (fun n => Filter.Eventually.of_forall fun p => ?_) (Filter.Eventually.of_forall fun p =>
      ((ω (a p)).continuous.tendsto _).comp (hlim p))) ?_
  · exact (ω.le_opNorm₂ _ _).trans
      ((mul_le_mul_of_nonneg_left (hbound n p) (by positivity)).trans_eq (mul_right_comm _ _ _))
  · simpa only [ψ, hdiff] using tendsto_const_nhds

/-- Poincaré's inequality on the unit interval for values in two transverse subspaces at the
ends. -/
theorem exists_integral_sq_le_of_transverse_ends (hF : F₀ ⊓ F₁ = ⊥) :
    ∃ P > 0, ∀ g g' : ℝ → E, (∀ s, HasDerivAt g (g' s) s) → Continuous g' → g 0 ∈ F₀ → g 1 ∈ F₁ →
      ∫ s in (0 : ℝ)..1, ‖g s‖ ^ 2 ≤ P * ∫ s in (0 : ℝ)..1, ‖g' s‖ ^ 2 := by
  obtain ⟨K, _, hK⟩ := (F₁.subtype.coprod (-F₀.subtype)).exists_antilipschitzWith
    (LinearMap.ker_eq_bot'.2 fun ⟨a, b⟩ h => by
      have h' : (a : E) = b := by simpa [← sub_eq_add_neg, sub_eq_zero] using h
      have ha : (a : E) = 0 := by
        have : (a : E) ∈ F₀ ⊓ F₁ := ⟨h' ▸ b.2, a.2⟩
        rwa [hF, Submodule.mem_bot] at this
      ext1 <;> ext1
      · exact ha
      · exact h' ▸ ha)
  refine ⟨(1 + (K : ℝ)) ^ 2, by positivity, fun g g' hg hg' h0 h1 => ?_⟩
  have hcs : ∀ {f : ℝ → ℝ}, Continuous f →
      (∫ s in (0 : ℝ)..1, f s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, f s ^ 2 := fun {f} hf => by
    set m := ∫ s in (0 : ℝ)..1, f s
    have h : 0 ≤ ∫ s in (0 : ℝ)..1, (f s - m) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ => sq_nonneg _
    have he : ∫ s in (0 : ℝ)..1, (f s - m) ^ 2 =
        (∫ s in (0 : ℝ)..1, f s ^ 2) - (2 * m) * (∫ s in (0 : ℝ)..1, f s) + m ^ 2 := by
      have : ∀ s, (f s - m) ^ 2 = f s ^ 2 - (2 * m) * f s + m ^ 2 := fun s => by ring
      simp only [this]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul] <;>
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [he] at h
    nlinarith
  set A := ∫ s in (0 : ℝ)..1, ‖g' s‖
  have hftc : ∀ s ∈ Icc (0 : ℝ) 1, ‖g s - g 0‖ ≤ A := fun s hs => by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x)
      (hg'.intervalIntegrable _ _)]
    exact (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
      (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hg'.norm.intervalIntegrable _ _))
  have hstart : ‖g 0‖ ≤ K * A := by
    have h := hK.le_mul_norm (x := ((⟨g 1, h1⟩ : F₁), (⟨g 0, h0⟩ : F₀))) (by simp)
    simp only [Prod.norm_def, LinearMap.coprod_apply, Submodule.coe_norm, Submodule.coe_subtype,
      LinearMap.neg_apply, ← sub_eq_add_neg] at h
    exact ((le_max_right _ _).trans h).trans
      (mul_le_mul_of_nonneg_left (hftc 1 ⟨zero_le_one, le_rfl⟩) K.coe_nonneg)
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  have hsup : ∀ s ∈ Icc (0 : ℝ) 1, ‖g s‖ ≤ (1 + K) * A := fun s hs => by
    linarith [norm_le_norm_sub_add (g s) (g 0), hftc s hs]
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  calc ∫ s in (0 : ℝ)..1, ‖g s‖ ^ 2
      ≤ ∫ _s in (0 : ℝ)..1, ((1 + K) * A) ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one ((hgc.norm.pow 2).intervalIntegrable _ _)
          intervalIntegrable_const fun s hs => pow_le_pow_left₀ (norm_nonneg _) (hsup s hs) 2
    _ = (1 + (K : ℝ)) ^ 2 * A ^ 2 := by simp [mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcs hg'.norm) (sq_nonneg _)

variable {J : ℝ × ℝ → E →L[ℝ] E} {M c : ℝ}

/-- **The bound in `L²`.** With boundary values in two transverse isotropic subspaces and a taming
field `J` the map and its derivatives are bounded in `L²` by `∂ξ/∂s + J ∂ξ/∂t`. -/
theorem exists_integral_sq_le_tamed (hω : ∀ v w, ω v w = -ω w v)
    (h₀ : ∀ v ∈ F₀, ∀ w ∈ F₀, ω v w = 0) (h₁ : ∀ v ∈ F₁, ∀ w ∈ F₁, ω v w = 0) (hF : F₀ ⊓ F₁ = ⊥)
    (hJ : Continuous J) (hM : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖J x‖ ≤ M) (hc : 0 < c)
    (htame : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J x v)) :
    ∃ K ≥ 0, ∀ ξ : ℝ × ℝ → E, ContDiff ℝ 1 ξ → HasCompactSupport ξ → (∀ t, ξ (0, t) ∈ F₀) →
      (∀ t, ξ (1, t) ∈ F₁) →
      (∫ p in Icc (0 : ℝ) 1 ×ˢ univ, ‖ξ p‖ ^ 2) +
          (∫ p in Icc (0 : ℝ) 1 ×ˢ univ, ‖fderiv ℝ ξ p (1, 0)‖ ^ 2) +
          (∫ p in Icc (0 : ℝ) 1 ×ˢ univ, ‖fderiv ℝ ξ p (0, 1)‖ ^ 2) ≤
        K * ∫ p in Icc (0 : ℝ) 1 ×ˢ univ,
          ‖fderiv ℝ ξ p (1, 0) + J p (fderiv ℝ ξ p (0, 1))‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg (J 0)).trans (hM 0 ⟨by simp, trivial⟩)
  obtain ⟨P, hP, hpoin⟩ := exists_integral_sq_le_of_transverse_ends hF
  set L : ℝ := (‖ω‖ / c) ^ 2
  refine ⟨(P + 1) * (2 + 2 * M ^ 2 * L) + L, by positivity, fun ξ hξ hξc hb₀ hb₁ => ?_⟩
  have hx : ContDiff ℝ 1 ξ := hξ.of_le (by norm_num)
  set a : ℝ × ℝ → E := fun p => fderiv ℝ ξ p (1, 0)
  set b : ℝ × ℝ → E := fun p => fderiv ℝ ξ p (0, 1)
  set F : ℝ × ℝ → E := fun p => a p + J p (b p)
  have ha : Continuous a := (hx.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hb : Continuous b := (hx.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨hFc, hFs⟩ : Continuous F ∧ HasCompactSupport F :=
    continuous_hasCompactSupport_op hJ hx hξc
  have ia := integrableOn_strip_sq ha (hξc.fderiv_apply ℝ (1, 0))
  have ib := integrableOn_strip_sq hb (hξc.fderiv_apply ℝ (0, 1))
  have iF := integrableOn_strip_sq hFc hFs
  have iab : IntegrableOn (fun p => ω (a p) (b p)) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    refine (((ω.continuous.comp ha).clm_apply hb).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hξc.fderiv_apply ℝ (1, 0)).isCompact
        fun p hp => subset_tsupport _ fun h => hp ?_)).integrableOn
    simp [show a p = 0 from h]
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      c / 2 * ‖b p‖ ^ 2 + (-1) * ω (a p) (b p) ≤ ‖ω‖ ^ 2 / (2 * c) * ‖F p‖ ^ 2 := fun p hp => by
    have h1 : c * ‖b p‖ ^ 2 ≤ ω (b p) (F p) + (-ω (b p) (a p)) := by
      simpa [F] using htame p hp (b p)
    have h2 : ω (b p) (F p) ≤ ‖ω‖ * ‖b p‖ * ‖F p‖ :=
      (le_abs_self _).trans (ω.le_opNorm₂ _ _)
    have h3 : ‖ω‖ * ‖b p‖ * ‖F p‖ ≤ c / 2 * ‖b p‖ ^ 2 + ‖ω‖ ^ 2 / (2 * c) * ‖F p‖ ^ 2 := by
      have : 0 ≤ (c * ‖b p‖ - ‖ω‖ * ‖F p‖) ^ 2 / (2 * c) := by positivity
      have e : (c * ‖b p‖ - ‖ω‖ * ‖F p‖) ^ 2 / (2 * c) =
          c / 2 * ‖b p‖ ^ 2 + ‖ω‖ ^ 2 / (2 * c) * ‖F p‖ ^ 2 - ‖ω‖ * ‖b p‖ * ‖F p‖ := by
        field_simp
        ring
      linarith
    linarith [hω (a p) (b p)]
  have hmono := setIntegral_mono_on ((ib.const_mul (c / 2)).add (iab.const_mul (-1)))
    (iF.const_mul (‖ω‖ ^ 2 / (2 * c))) (measurableSet_Icc.prod .univ) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add (ib.const_mul _) (iab.const_mul (-1)), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_form_fderiv_eq_zero hω h₀ h₁ hξ hξc hb₀ hb₁, mul_zero,
    add_zero] at hmono
  have hbF : ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, ‖b p‖ ^ 2 ≤
      L * ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, ‖F p‖ ^ 2 := by
    have e : ‖ω‖ ^ 2 / (2 * c) = c / 2 * L := by
      simp only [L]
      field_simp
    rw [e, mul_assoc] at hmono
    exact le_of_mul_le_mul_left hmono (half_pos hc)
  have haF : ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, ‖a p‖ ^ 2 ≤
      2 * (∫ p in Icc (0 : ℝ) 1 ×ˢ univ, ‖F p‖ ^ 2) +
        2 * M ^ 2 * ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, ‖b p‖ ^ 2 := by
    refine (setIntegral_mono_on ia ((iF.const_mul 2).add (ib.const_mul (2 * M ^ 2)))
      (measurableSet_Icc.prod .univ) fun p hp => ?_).trans_eq ?_
    · have h : ‖a p‖ ≤ ‖F p‖ + M * ‖b p‖ := by
        have h' := norm_sub_le (F p) (J p (b p))
        rw [show F p - J p (b p) = a p from add_sub_cancel_right _ _] at h'
        exact h'.trans (add_le_add le_rfl
          ((J p).le_of_opNorm_le (hM p hp) _))
      have := pow_le_pow_left₀ (norm_nonneg _) h 2
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖F p‖ - M * ‖b p‖)]
    · simp only [Pi.add_apply]
      rw [integral_add (iF.const_mul 2) (ib.const_mul _), integral_const_mul, integral_const_mul]
  have hξa : ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, ‖ξ p‖ ^ 2 ≤
      P * ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, ‖a p‖ ^ 2 := by
    have ixi := integrableOn_strip_sq hξ.continuous hξc
    have is := ia
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      at ixi is
    simp only [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [integral_prod_symm _ ixi, integral_prod_symm _ is, ← integral_const_mul]
    refine integral_mono ixi.integral_prod_right (is.integral_prod_right.const_mul _) fun t => ?_
    simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact hpoin (fun s => ξ (s, t)) _ (fun s => (hξ.differentiable (by norm_num) _).hasFDerivAt
      |>.comp_hasDerivAt (f := fun s => (s, t)) s ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)))
      (ha.comp (continuous_id.prodMk continuous_const)) (hb₀ t) (hb₁ t)
  have hY : 0 ≤ ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, ‖b p‖ ^ 2 := integral_nonneg fun p => sq_nonneg _
  have haF' := haF.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbF (by positivity)))
  show _ + _ + _ ≤ _ * ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, ‖F p‖ ^ 2
  have h4 := mul_le_mul_of_nonneg_left haF' (show (0 : ℝ) ≤ P + 1 by linarith)
  nlinarith

/-- The reciprocal of the hyperbolic cosine lies between `exp (-|x|)` and twice that. -/
theorem exp_neg_abs_le_inv_cosh (x : ℝ) :
    Real.exp (-|x|) ≤ (Real.cosh x)⁻¹ ∧ (Real.cosh x)⁻¹ ≤ 2 * Real.exp (-|x|) := by
  have hpos := Real.cosh_pos x
  have he := Real.exp_pos |x|
  have hupper : Real.cosh x ≤ Real.exp |x| := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_le_exp.2 (neg_le_self (abs_nonneg x))]
  have hlower : Real.exp |x| ≤ 2 * Real.cosh x := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_pos (-|x|)]
  rw [Real.exp_neg]
  refine ⟨inv_anti₀ hpos hupper, ?_⟩
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hpos he]
  linarith

/-- **The bound with weights.** For small `δ` the bound in `L²` holds with the weights
`(cosh (δ (t - c)))⁻²`, uniformly in `c`. -/
theorem exists_integral_weighted_sq_le_tamed (hω : ∀ v w, ω v w = -ω w v)
    (h₀ : ∀ v ∈ F₀, ∀ w ∈ F₀, ω v w = 0) (h₁ : ∀ v ∈ F₁, ∀ w ∈ F₁, ω v w = 0) (hF : F₀ ⊓ F₁ = ⊥)
    (hJ : Continuous J) (hM : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖J x‖ ≤ M) (hpos : 0 < c)
    (htame : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J x v)) :
    ∃ δ > 0, ∃ K ≥ 0, ∀ (c : ℝ) (ξ : ℝ × ℝ → E), ContDiff ℝ 1 ξ → HasCompactSupport ξ →
      (∀ t, ξ (0, t) ∈ F₀) → (∀ t, ξ (1, t) ∈ F₁) →
      ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, (Real.cosh (δ * (p.2 - c)))⁻¹ ^ 2 * ‖ξ p‖ ^ 2 ≤
        K * ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, (Real.cosh (δ * (p.2 - c)))⁻¹ ^ 2 *
          ‖fderiv ℝ ξ p (1, 0) + J p (fderiv ℝ ξ p (0, 1))‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg (J 0)).trans (hM 0 ⟨by simp, trivial⟩)
  obtain ⟨K₀, hK₀, hmain⟩ := exists_integral_sq_le_tamed hω h₀ h₁ hF hJ hM hpos htame
  set P : ℝ := K₀ + 1
  have hP : 1 ≤ P := le_add_of_nonneg_left hK₀
  have hδ : (0 : ℝ) < 1 / (2 * √P * (M + 1)) := by positivity
  refine ⟨1 / (2 * √P * (M + 1)), hδ, 4 * P, by positivity, fun c ξ hξ hc h0 h1 => ?_⟩
  set δ := 1 / (2 * √P * (M + 1))
  have hPδ : P * (δ * M) ^ 2 ≤ 1 / 4 := by
    have h : δ * M ≤ 1 / (2 * √P) := by
      rw [show δ = 1 / (2 * √P) / (M + 1) from (div_div _ _ _).symm, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by linarith)).trans
      (le_of_eq ?_)
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
    field_simp
    ring
  set w : ℝ × ℝ → ℝ := fun p => (Real.cosh (δ * (p.2 - c)))⁻¹
  have hw : ContDiff ℝ 1 w :=
    ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).cosh).inv
      fun p => (Real.cosh_pos _).ne'
  have hwd : ∀ p : ℝ × ℝ, fderiv ℝ w p (1, 0) = 0 ∧
      |fderiv ℝ w p (0, 1)| ≤ δ * w p := fun p => by
    have h := (hasDerivAt_id' p.2).sub_const c |>.const_mul δ |>.cosh
      |>.inv (Real.cosh_pos _).ne'
    have h' := h.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    rw [show fderiv ℝ w p = _ from h'.fderiv]
    refine ⟨by simp, ?_⟩
    simp only [smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one,
      abs_div, abs_neg, abs_mul, abs_of_pos hδ, abs_of_pos (pow_pos (Real.cosh_pos _) 2)]
    have hsc : |Real.sinh (δ * (p.2 - c))| ≤ Real.cosh (δ * (p.2 - c)) := by
      rw [Real.abs_sinh, ← Real.cosh_abs]
      exact (Real.sinh_lt_cosh _).le
    simp only [w]
    rw [div_le_iff₀ (pow_pos (Real.cosh_pos _) 2)]
    field_simp
    exact hsc
  set η : ℝ × ℝ → E := fun p => w p • ξ p
  have hη : ContDiff ℝ 1 η := hw.smul hξ
  have hηc : HasCompactSupport η := hc.smul_left
  have hηd : ∀ p a, fderiv ℝ η p a = fderiv ℝ w p a • ξ p + w p • fderiv ℝ ξ p a := fun p a => by
    have h := (hw.differentiable (by norm_num) p).hasFDerivAt.smul
      (hξ.differentiable (by norm_num) p).hasFDerivAt
    rw [show fderiv ℝ η p = _ from h.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [add_comm]
  have hmain' := hmain η hη hηc (fun t => F₀.smul_mem _ (h0 t)) (fun t => F₁.smul_mem _ (h1 t))
  set F : ℝ × ℝ → E := fun p => fderiv ℝ ξ p (1, 0) + J p (fderiv ℝ ξ p (0, 1))
  obtain ⟨hFc, hFs⟩ : Continuous F ∧ HasCompactSupport F :=
    continuous_hasCompactSupport_op hJ (hξ.of_le (by norm_num)) hc
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖fderiv ℝ η p (1, 0) + J p (fderiv ℝ η p (0, 1))‖ ^ 2 ≤
      2 * (w p ^ 2 * ‖F p‖ ^ 2) + 2 * (δ * M) ^ 2 * (w p ^ 2 * ‖ξ p‖ ^ 2) := fun p hp => by
    have hwn : (0 : ℝ) ≤ w p := inv_nonneg.2 (Real.cosh_pos _).le
    have he : fderiv ℝ η p (1, 0) + J p (fderiv ℝ η p (0, 1)) =
        w p • F p + fderiv ℝ w p (0, 1) • J p (ξ p) := by
      rw [hηd, hηd, (hwd p).1]
      simp only [F, map_add, map_smul, zero_smul, zero_add, smul_add]
      abel
    have hn : ‖fderiv ℝ η p (1, 0) + J p (fderiv ℝ η p (0, 1))‖ ≤
        w p * ‖F p‖ + δ * M * w p * ‖ξ p‖ := by
      rw [he]
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · rw [norm_smul, Real.norm_of_nonneg hwn]
      · rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul (hwd p).2 ((J p).le_of_opNorm_le (hM p hp) _) (norm_nonneg _)
          (by positivity)).trans_eq ?_
        ring
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    nlinarith [sq_nonneg (w p * ‖F p‖ - δ * M * w p * ‖ξ p‖)]
  have iF := integrableOn_strip_mul_sq (hw.continuous.fun_pow 2) hFc hFs
  have iξ := integrableOn_strip_mul_sq (hw.continuous.fun_pow 2) hξ.continuous hc
  obtain ⟨hGc, hGs⟩ := continuous_hasCompactSupport_op hJ (hη.of_le (by norm_num)) hηc
  have hbound : ∫ p in Icc (0 : ℝ) 1 ×ˢ univ,
      ‖fderiv ℝ η p (1, 0) + J p (fderiv ℝ η p (0, 1))‖ ^ 2 ≤
      2 * (∫ p in Icc (0 : ℝ) 1 ×ˢ univ, w p ^ 2 * ‖F p‖ ^ 2) +
        2 * (δ * M) ^ 2 * ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, w p ^ 2 * ‖ξ p‖ ^ 2 := by
    refine (setIntegral_mono_on (integrableOn_strip_sq hGc hGs)
      ((iF.const_mul 2).add (iξ.const_mul (2 * (δ * M) ^ 2))) (measurableSet_Icc.prod .univ)
      hpt).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (iF.const_mul 2) (iξ.const_mul _), integral_const_mul, integral_const_mul]
  have heq : ∀ p, ‖η p‖ ^ 2 = w p ^ 2 * ‖ξ p‖ ^ 2 := fun p => by
    simp [η, norm_smul, mul_pow]
  simp only [heq] at hmain'
  show ∫ p in _, w p ^ 2 * ‖ξ p‖ ^ 2 ≤ 4 * P * ∫ p in _, w p ^ 2 * ‖F p‖ ^ 2
  set X := ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, w p ^ 2 * ‖ξ p‖ ^ 2
  set Y := ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, w p ^ 2 * ‖F p‖ ^ 2
  set Z := ∫ p in Icc (0 : ℝ) 1 ×ˢ univ,
    ‖fderiv ℝ η p (1, 0) + J p (fderiv ℝ η p (0, 1))‖ ^ 2
  have hX : 0 ≤ X := integral_nonneg fun p => by positivity
  have hZ : 0 ≤ Z := integral_nonneg fun p => by positivity
  have hXZ : X ≤ P * Z := by
    refine le_trans ?_ (hmain'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      zero_le_one) hZ))
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (integral_nonneg fun p => by positivity))
      (integral_nonneg fun p => by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hbound (show (0 : ℝ) ≤ P by linarith),
    mul_le_mul_of_nonneg_right hPδ hX]

/-- The powers of a number below one are summable over the integers by absolute value. -/
theorem summable_pow_natAbs {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable fun n : ℤ => r ^ n.natAbs :=
  .of_nat_of_neg (by simpa using summable_geometric_of_lt_one h0 h1)
    (by simpa using summable_geometric_of_lt_one h0 h1)

/-- Young's inequality for sums: powers of sums against a geometric kernel are bounded by the sum
of the powers. -/
theorem sum_rpow_geometric_le {r q : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hq : 1 ≤ q) (S : Finset ℤ)
    {b : ℤ → ℝ} (hb : ∀ k, 0 ≤ b k) :
    ∑ j ∈ S, (∑ k ∈ S, r ^ (k - j).natAbs * b k) ^ q ≤
      (∑' n : ℤ, r ^ n.natAbs) ^ q * ∑ k ∈ S, b k ^ q := by
  set W := ∑' n : ℤ, r ^ n.natAbs
  have hW : 0 ≤ W := tsum_nonneg fun n => by positivity
  have hsum : ∀ m : ℤ, ∑ k ∈ S, r ^ (k - m).natAbs ≤ W := fun m => by
    rw [← Finset.sum_image (f := fun n : ℤ => r ^ n.natAbs) (g := fun k => k - m)
      (fun a _ b _ h => by simpa using h)]
    exact (summable_pow_natAbs hr0 hr1).sum_le_tsum _ fun n _ => by positivity
  have hj : ∀ j, (∑ k ∈ S, r ^ (k - j).natAbs * b k) ^ q ≤
      W ^ (q - 1) * ∑ k ∈ S, r ^ (k - j).natAbs * b k ^ q := fun j => by
    have h := Real.inner_le_weight_mul_Lp_of_nonneg S hq (fun k => r ^ (k - j).natAbs) b
      (fun k => by positivity) hb
    have hs0 : 0 ≤ ∑ k ∈ S, r ^ (k - j).natAbs := Finset.sum_nonneg fun k _ => by positivity
    have hw0 : 0 ≤ ∑ k ∈ S, r ^ (k - j).natAbs * b k ^ q :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hb k) q)
    refine (Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hb k))
      h (by linarith)).trans ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hs0 _) (Real.rpow_nonneg hw0 _),
      Real.rpow_inv_rpow hw0 (by linarith), ← Real.rpow_mul hs0,
      show (1 - q⁻¹) * q = q - 1 by field_simp]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs0 (hsum j) (by linarith)) hw0
  have hswap : ∀ k, ∑ j ∈ S, r ^ (k - j).natAbs ≤ W := fun k => by
    simpa [← Int.natAbs_neg (k - _), neg_sub] using hsum k
  calc _ ≤ ∑ j ∈ S, W ^ (q - 1) * ∑ k ∈ S, r ^ (k - j).natAbs * b k ^ q :=
        Finset.sum_le_sum fun j _ => hj j
    _ = W ^ (q - 1) * ∑ k ∈ S, (∑ j ∈ S, r ^ (k - j).natAbs) * b k ^ q := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ W ^ (q - 1) * ∑ k ∈ S, W * b k ^ q :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (hswap k) (Real.rpow_nonneg (hb k) q))
          (Real.rpow_nonneg hW _)
    _ = W ^ q * ∑ k ∈ S, b k ^ q := by
        rw [← Finset.mul_sum, ← mul_assoc]
        congr 1
        rcases hW.eq_or_lt with h | h
        · simp [← h, Real.zero_rpow (show q ≠ 0 by linarith)]
        · rw [Real.rpow_sub_one h.ne', div_mul_cancel₀ _ h.ne']

/-- The strip is the disjoint union of its windows `[0, 1] × [j, j + 1)`: for a function that
vanishes outside a band the integral is the sum over finitely many windows. -/
theorem sum_setIntegral_window_eq {f : ℝ × ℝ → ℝ} (N : ℕ)
    (hi : IntegrableOn f (Icc (0 : ℝ) 1 ×ˢ univ))
    (h : ∀ p : ℝ × ℝ, (N : ℝ) ≤ |p.2| → f p = 0) :
    ∑ j ∈ Finset.Ico (-(N : ℤ)) N, ∫ p in Icc (0 : ℝ) 1 ×ˢ Ico (j : ℝ) (j + 1), f p =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, f p := by
  have hdis : (↑(Finset.Ico (-(N : ℤ)) N) : Set ℤ).Pairwise
      (Function.onFun Disjoint fun j : ℤ => Icc (0 : ℝ) 1 ×ˢ Ico (j : ℝ) (j + 1)) :=
    fun a _ b _ hab => Set.Disjoint.set_prod_right (by
      simpa using (pairwise_disjoint_Ico_intCast ℝ) hab) _ _
  rw [← integral_biUnion_finset _ (fun j _ => measurableSet_Icc.prod measurableSet_Ico) hdis
    fun j _ => hi.mono_set (prod_mono subset_rfl (subset_univ _))]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Icc.prod .univ)
    (iUnion₂_subset fun j _ => prod_mono subset_rfl (subset_univ _)) fun p hp => h p ?_).symm
  by_contra hlt
  obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hlt)
  refine hp.2 (mem_iUnion₂.2 ⟨⌊p.2⌋, Finset.mem_Ico.2 ⟨Int.le_floor.2 ?_, Int.floor_lt.2 ?_⟩,
    hp.1.1, Int.floor_le _, Int.lt_floor_add_one _⟩)
  · push_cast
    linarith
  · exact_mod_cast h2

/-- A window has area one. -/
theorem volume_window (j : ℝ) :
    (volume : Measure (ℝ × ℝ)) (Icc (0 : ℝ) 1 ×ˢ Ico j (j + 1)) = 1 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-- Over a window the power of the integral is at most the integral of the power. -/
theorem rpow_setIntegral_window_le {f : ℝ × ℝ → ℝ} {q : ℝ} (hq : 1 ≤ q) (j : ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) (h0 : ∀ p, 0 ≤ f p) :
    (∫ p in Icc (0 : ℝ) 1 ×ˢ Ico j (j + 1), f p) ^ q ≤
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Ico j (j + 1), f p ^ q := by
  have : IsProbabilityMeasure
      ((volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ Ico j (j + 1))) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_window]⟩
  exact (convexOn_rpow hq).map_integral_le (Real.continuous_rpow_const (by linarith)).continuousOn
    isClosed_Ici (Filter.Eventually.of_forall h0)
    (hf.integrable_of_hasCompactSupport hc).integrableOn
    (((Real.continuous_rpow_const (by linarith)).comp hf).integrable_of_hasCompactSupport
      (hc.comp_left (Real.zero_rpow (by linarith)))).integrableOn

/-- **The bound summed over windows.** For `q ≥ 1` the sum over the windows of the `q`th powers of
the squared `L²` norms is bounded by the `L^(2q)` norm of `∂ξ/∂s + J ∂ξ/∂t`, to the power `2q`. -/
theorem exists_sum_window_rpow_le_tamed (hω : ∀ v w, ω v w = -ω w v)
    (h₀ : ∀ v ∈ F₀, ∀ w ∈ F₀, ω v w = 0) (h₁ : ∀ v ∈ F₁, ∀ w ∈ F₁, ω v w = 0) (hF : F₀ ⊓ F₁ = ⊥)
    (hJ : Continuous J) (hM : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖J x‖ ≤ M) (hpos : 0 < c)
    (htame : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J x v)) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C ≥ 0, ∀ (ξ : ℝ × ℝ → E), ContDiff ℝ 1 ξ → HasCompactSupport ξ →
      (∀ t, ξ (0, t) ∈ F₀) → (∀ t, ξ (1, t) ∈ F₁) →
      ∀ N : ℕ, (∀ p : ℝ × ℝ, (N : ℝ) ≤ |p.2| → ξ p = 0) →
      ∑ j ∈ Finset.Ico (-(N : ℤ)) N,
          (∫ p in Icc (0 : ℝ) 1 ×ˢ Ico (j : ℝ) (j + 1), ‖ξ p‖ ^ 2) ^ q ≤
        C * ∫ p in Icc (0 : ℝ) 1 ×ˢ univ,
          ‖fderiv ℝ ξ p (1, 0) + J p (fderiv ℝ ξ p (0, 1))‖ ^ (2 * q) := by
  obtain ⟨δ, hδ, K, hK, hw⟩ := exists_integral_weighted_sq_le_tamed hω h₀ h₁ hF hJ hM hpos htame
  set r := Real.exp (-(2 * δ))
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set K' := 4 * Real.exp (4 * δ) * K
  refine ⟨K' ^ q * (∑' n : ℤ, r ^ n.natAbs) ^ q, mul_nonneg (by positivity)
    (Real.rpow_nonneg (tsum_nonneg fun n => by positivity) _), fun ξ hξ hc h0 h1 N hN => ?_⟩
  set F : ℝ × ℝ → E := fun p => fderiv ℝ ξ p (1, 0) + J p (fderiv ℝ ξ p (0, 1))
  obtain ⟨hFc, hFs⟩ : Continuous F ∧ HasCompactSupport F :=
    continuous_hasCompactSupport_op hJ (hξ.of_le (by norm_num)) hc
  have hFN : ∀ p : ℝ × ℝ, (N : ℝ) + 0 < |p.2| → F p = 0 := fun p hp => by
    have hev : ξ =ᶠ[nhds p] fun _ => 0 :=
      Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_snd.abs).mem_nhds
        (by simpa using hp)) fun x hx => hN x hx.le
    simp only [F, hev.fderiv_eq, fderiv_fun_const]
    simp
  have hFN' : ∀ p : ℝ × ℝ, (N : ℝ) ≤ |p.2| → F p = 0 := fun p hp => by
    refine ((isClosed_eq hFc continuous_const).closure_subset_iff.2 (fun x hx => hFN x hx))
      (?_ : p ∈ closure {x : ℝ × ℝ | (N : ℝ) + 0 < |x.2|})
    have hl : Filter.Tendsto (fun n : ℕ => (p.1, p.2 + (if 0 ≤ p.2 then 1 else -1) * (1 / (n + 1))))
        Filter.atTop (nhds p) := by
      simpa using (tendsto_const_nhds (x := p.1)).prodMk_nhds
        ((tendsto_const_nhds (x := p.2)).add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          (if 0 ≤ p.2 then (1 : ℝ) else -1)))
    refine mem_closure_of_tendsto hl (Filter.Eventually.of_forall fun n => ?_)
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    simp only [mem_ofPred_eq, add_zero]
    split_ifs with h
    · rw [abs_of_nonneg h] at hp
      rw [abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg (not_le.1 h)] at hp
      rw [abs_of_neg (by linarith)]
      linarith
  set S := Finset.Ico (-(N : ℤ)) N
  set b : ℤ → ℝ := fun k => ∫ p in Icc (0 : ℝ) 1 ×ˢ Ico (k : ℝ) (k + 1), ‖F p‖ ^ 2
  have hb : ∀ k, 0 ≤ b k := fun k => integral_nonneg fun _ => sq_nonneg _
  have hwin : ∀ j : ℤ, ∫ p in Icc (0 : ℝ) 1 ×ˢ Ico (j : ℝ) (j + 1), ‖ξ p‖ ^ 2 ≤
      K' * ∑ k ∈ S, r ^ (k - j).natAbs * b k := fun j => by
    set w : ℝ × ℝ → ℝ := fun p => (Real.cosh (δ * (p.2 - j)))⁻¹ ^ 2
    have hwc : Continuous w := (((Real.continuous_cosh.comp (by fun_prop)).inv₀
      fun p => (Real.cosh_pos _).ne')).pow 2
    have iξ := integrableOn_strip_mul_sq hwc hξ.continuous hc
    have iF := integrableOn_strip_mul_sq hwc hFc hFs
    have hlow : Real.exp (-(2 * δ)) *
        (∫ p in Icc (0 : ℝ) 1 ×ˢ Ico (j : ℝ) (j + 1), ‖ξ p‖ ^ 2) ≤
        ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, w p * ‖ξ p‖ ^ 2 := by
      rw [← integral_const_mul]
      refine le_trans (setIntegral_mono_on (((integrableOn_strip_sq
        hξ.continuous hc).mono_set
          (prod_mono subset_rfl (subset_univ _))).const_mul _)
        (iξ.mono_set (prod_mono subset_rfl (subset_univ _)))
        (measurableSet_Icc.prod measurableSet_Ico) fun p hp => ?_)
        (setIntegral_mono_set iξ (Filter.Eventually.of_forall fun p => by positivity)
          (Filter.Eventually.of_forall (prod_mono subset_rfl (subset_univ _))))
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc Real.exp (-(2 * δ)) = Real.exp (-δ) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ w p := pow_le_pow_left₀ (Real.exp_pos _).le
            ((Real.exp_le_exp.2 ?_).trans (exp_neg_abs_le_inv_cosh _).1) 2
      rw [abs_mul, abs_of_pos hδ, abs_of_nonneg (by linarith [hp.2.1])]
      nlinarith [hp.2.2]
    have hup : ∫ p in Icc (0 : ℝ) 1 ×ˢ univ, w p * ‖F p‖ ^ 2 ≤
        4 * Real.exp (2 * δ) * ∑ k ∈ S, r ^ (k - j).natAbs * b k := by
      rw [← sum_setIntegral_window_eq N iF fun p hp => by simp [hFN' p hp], Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_assoc, ← integral_const_mul]
      refine setIntegral_mono_on (iF.mono_set (prod_mono subset_rfl (subset_univ _)))
        (((integrableOn_strip_sq hFc hFs).mono_set
          (prod_mono subset_rfl (subset_univ _))).const_mul _)
        (measurableSet_Icc.prod measurableSet_Ico) fun p hp => ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc w p ≤ (2 * Real.exp (-|δ * (p.2 - j)|)) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.2 (Real.cosh_pos _).le) (exp_neg_abs_le_inv_cosh _).2 2
        _ ≤ (2 * Real.exp (δ - δ * (k - j).natAbs)) ^ 2 := by
            gcongr
            have hk : ((k - j).natAbs : ℝ) = |(k : ℝ) - j| := by
              rw [Nat.cast_natAbs]; push_cast; ring_nf
            have habs : |(k : ℝ) - j| ≤ |p.2 - j| + 1 := by
              have := abs_sub_le (k : ℝ) p.2 j
              have h' : |(k : ℝ) - p.2| ≤ 1 :=
                abs_le.2 ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
              linarith
            rw [abs_mul, abs_of_pos hδ, hk]
            nlinarith
        _ = 4 * Real.exp (2 * δ) * r ^ (k - j).natAbs := by
            rw [mul_pow, ← Real.exp_nat_mul, show r ^ (k - j).natAbs =
              Real.exp (-(2 * δ) * (k - j).natAbs) by rw [← Real.exp_nat_mul, mul_comm],
              mul_assoc, ← Real.exp_add]
            ring_nf
    have hj := hlow.trans ((hw j ξ hξ hc h0 h1).trans (mul_le_mul_of_nonneg_left hup hK))
    rw [Real.exp_neg, ← le_div_iff₀' (by positivity), div_inv_eq_mul] at hj
    refine hj.trans (le_of_eq ?_)
    simp only [K', show (4 : ℝ) * δ = 2 * δ + 2 * δ by ring, Real.exp_add]
    ring
  have hsum0 : ∀ j : ℤ, 0 ≤ ∑ k ∈ S, r ^ (k - j).natAbs * b k := fun j =>
    Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (hb k)
  have hFq : ∀ p, (‖F p‖ ^ 2) ^ q = ‖F p‖ ^ (2 * q) := fun p => by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
  calc ∑ j ∈ S, (∫ p in Icc (0 : ℝ) 1 ×ˢ Ico (j : ℝ) (j + 1), ‖ξ p‖ ^ 2) ^ q
      ≤ ∑ j ∈ S, K' ^ q * (∑ k ∈ S, r ^ (k - j).natAbs * b k) ^ q :=
        Finset.sum_le_sum fun j _ => (Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _)
          (hwin j) (by linarith)).trans_eq (Real.mul_rpow (by positivity) (hsum0 j))
    _ ≤ K' ^ q * ((∑' n : ℤ, r ^ n.natAbs) ^ q * ∑ k ∈ S, b k ^ q) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_rpow_geometric_le (Real.exp_pos _).le hr1 hq S hb) (by positivity)
    _ ≤ _ := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity)
          (Real.rpow_nonneg (tsum_nonneg fun n => pow_nonneg (Real.exp_pos _).le _) _))
        have hFs2 : HasCompactSupport fun p => ‖F p‖ ^ (2 * q) :=
          hFs.comp_left (g := fun z : E => ‖z‖ ^ (2 * q))
            (by simp [Real.zero_rpow (show (2 * q) ≠ 0 by linarith)])
        rw [← sum_setIntegral_window_eq N
            ((hFc.norm.rpow_const fun _ => Or.inr (by linarith)).integrable_of_hasCompactSupport
              hFs2).integrableOn
          fun p hp => by simp [hFN' p hp, Real.zero_rpow (show (2 * q) ≠ 0 by linarith)]]
        refine Finset.sum_le_sum fun k _ => ?_
        refine (rpow_setIntegral_window_le (f := fun p => ‖F p‖ ^ 2) hq (k : ℝ)
          (hFc.norm.fun_pow 2) (hFs.comp_left (g := fun z : E => ‖z‖ ^ 2) (by simp))
          fun p => sq_nonneg _).trans_eq ?_
        simp only [hFq]

end FloerAnalysis
