/-
An area bound for a primitive bounded by the square root of the area density.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Energy bounds from a bounded primitive

Let `e = ∂Q/∂x - ∂P/∂y` on a closed half plane, with `P²` and `Q²` at most `C e` and with `Q = 0`
on the boundary line.  Testing against the square of a cut-off `χ` bounds the integral of `χ² e`
by the Dirichlet integral of `χ`, and cut-offs built from `n` dyadic annuli have Dirichlet
integral of order `1 / n`.  So the integral of `e` over a disc is at most a universal multiple of
`C / n` when the data are given on the disc of `2 ^ n` times its radius; finitely many missing
points make no difference, as points have capacity zero.

For a holomorphic curve that lies where the taming form has a bounded primitive vanishing on the
boundary condition, this is a bound on the energy in small discs that does not depend on the
curve, so that no bubbles form.

## Main statements

* `FloerAnalysis.Cutoff.lintegral_sq_mul_le`: the estimate for one cut-off.
* `FloerAnalysis.Cutoff.exists_cutoff`: the dyadic cut-off.
* `FloerAnalysis.Cutoff.exists_lintegral_le`: the bound on small discs.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace FloerAnalysis.Cutoff

/-- The square of the Euclidean distance of two points of the plane. -/
def distSq (c p : ℝ × ℝ) : ℝ := (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2

/-- The square of the Euclidean length of the gradient of a function on the plane. -/
def gradSq (χ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ χ p (1, 0) ^ 2 + fderiv ℝ χ p (0, 1) ^ 2

/-- The gradient square is not negative. -/
theorem gradSq_nonneg (χ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ gradSq χ p := by
  unfold gradSq; positivity

/-- The squared distance is continuous. -/
theorem continuous_distSq (c : ℝ × ℝ) : Continuous (distSq c) := by
  unfold distSq; fun_prop

/-- A point at squared distance at most `ρ²` lies in the square of half side `ρ`. -/
theorem mem_Icc_of_distSq_le {c p : ℝ × ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : distSq c p ≤ ρ ^ 2) :
    p ∈ Icc (c.1 - ρ, c.2 - ρ) (c.1 + ρ, c.2 + ρ) := by
  unfold distSq at h
  have h₁ := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p.2 - c.2)]) hρ (a := p.1 - c.1)
  have h₂ := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p.1 - c.1)]) hρ (a := p.2 - c.2)
  simp only [mem_Icc, Prod.le_def]
  constructor <;> constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The gradient square of a continuously differentiable function is continuous. -/
theorem continuous_gradSq {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) : Continuous (gradSq χ) := by
  have := hχ.continuous_fderiv one_ne_zero
  unfold gradSq
  fun_prop

/-- The gradient square of a function with compact support has compact support. -/
theorem hasCompactSupport_gradSq {χ : ℝ × ℝ → ℝ} (h : HasCompactSupport χ) :
    HasCompactSupport (gradSq χ) := by
  refine HasCompactSupport.mono' (h.fderiv ℝ) fun p hp => ?_
  contrapose! hp
  simp [gradSq, image_eq_zero_of_notMem_tsupport hp]

/-- **The estimate for one cut-off.**  If on the part in `{a ≤ x}` of the support of `χ` one has
`e = ∂Q/∂x - ∂P/∂y`, `P², Q² ≤ C e`, and `Q = 0` on the line `x = a`, then the integral of
`χ² e` over the half plane is at most `8 C` times the Dirichlet integral of `χ`. -/
theorem lintegral_sq_mul_le {a C : ℝ} {χ e P Q : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hs : HasCompactSupport χ) (hC : 0 < C)
    (hPc : ContinuousOn P (tsupport χ ∩ {p | a ≤ p.1}))
    (hQc : ContinuousOn Q (tsupport χ ∩ {p | a ≤ p.1}))
    (hec : ContinuousOn e (tsupport χ ∩ {p | a ≤ p.1}))
    (hd : ∀ p ∈ tsupport χ, a < p.1 → DifferentiableAt ℝ P p ∧ DifferentiableAt ℝ Q p ∧
      e p = fderiv ℝ Q p (1, 0) - fderiv ℝ P p (0, 1))
    (hP : ∀ p ∈ tsupport χ, a ≤ p.1 → P p ^ 2 ≤ C * e p)
    (hQ : ∀ p ∈ tsupport χ, a ≤ p.1 → Q p ^ 2 ≤ C * e p)
    (hQ0 : ∀ p ∈ tsupport χ, p.1 = a → Q p = 0) :
    ∫⁻ p in {p | a ≤ p.1}, ENNReal.ofReal (χ p ^ 2 * e p) ≤
      ENNReal.ofReal (8 * C * ∫ p, gradSq χ p) := by
  obtain ⟨M, hM⟩ := hs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨L, hL₁, hL⟩ : ∃ L, |a| < L ∧ ∀ p ∈ tsupport χ, |p.1| < L ∧ |p.2| < L := by
    refine ⟨max M |a| + 1, by linarith [le_max_right M |a|], fun p hp => ?_⟩
    have := hM hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs, Real.norm_eq_abs] at this
    constructor <;> linarith [le_max_left M |a|]
  have haL : a ≤ L := (le_abs_self a).trans hL₁.le
  set R : Set (ℝ × ℝ) := Icc (a, -L) (L, L) with hR
  have hsub : R ⊆ {p | a ≤ p.1} := fun p hp => hp.1.1
  have hout : ∀ p : ℝ × ℝ, p.1 = L ∨ p.2 = L ∨ p.2 = -L → χ p = 0 := fun p hp => by
    by_contra h
    have := hL p (subset_tsupport χ h)
    have hL0 : (0 : ℝ) ≤ L := (abs_nonneg a).trans hL₁.le
    rcases hp with hp | hp | hp <;>
      simp [hp, abs_of_nonneg hL0] at this
  have hcont : ∀ F : ℝ × ℝ → ℝ, ContinuousOn F (tsupport χ ∩ {p | a ≤ p.1}) →
      ∀ G : ℝ × ℝ → ℝ, Continuous G → (∀ p ∉ tsupport χ, G p = 0) →
      ContinuousOn (fun p => G p * F p) R := by
    intro F hF G hG hG0 p hp
    by_cases hps : p ∈ tsupport χ
    · refine ((hG.continuousWithinAt.mul ((hF p ⟨hps, hsub hp⟩).mono
        fun q hq => ⟨hq.2, hsub hq.1⟩)).union ?_).mono
        (show R ⊆ R ∩ tsupport χ ∪ R ∩ (tsupport χ)ᶜ by rw [← inter_union_distrib_left]; simp)
      by_cases hc : p ∈ closure (R ∩ (tsupport χ)ᶜ)
      · have : G p = 0 :=
          (isClosed_eq hG continuous_const).closure_subset_iff.2 (fun q hq => hG0 q hq.2) hc
        exact (continuousWithinAt_const (b := (0 : ℝ))).congr
          (fun q hq => by simp [hG0 q hq.2]) (by simp [this])
      · exact continuousWithinAt_of_notMem_closure hc
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_ |>.continuousWithinAt
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hps] with q hq
      simp [hG0 q hq]
  have hχd : Differentiable ℝ χ := hχ.differentiable one_ne_zero
  have hDv : ∀ v, Continuous fun p => fderiv ℝ χ p v := fun v =>
    (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hD0 : ∀ v, ∀ p ∉ tsupport χ, fderiv ℝ χ p v = 0 := fun v p hp => by
    rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ χ)
      fun h => hp (tsupport_fderiv_subset ℝ h)]; rfl
  have hsq0 : ∀ p ∉ tsupport χ, χ p ^ 2 = 0 := fun p hp => by
    simp [image_eq_zero_of_notMem_tsupport hp]
  set h : ℝ × ℝ → ℝ := fun p => χ p ^ 2 * e p + (2 * χ p * fderiv ℝ χ p (1, 0)) * Q p -
    (2 * χ p * fderiv ℝ χ p (0, 1)) * P p with hh
  have he_c : ContinuousOn (fun p => χ p ^ 2 * e p) R :=
    hcont e hec _ (hχ.continuous.pow 2) hsq0
  have hcQ := hcont Q hQc (fun p => 2 * χ p * fderiv ℝ χ p (1, 0))
    ((continuous_const.mul hχ.continuous).mul (hDv _)) fun p hp => by simp [hD0 _ p hp]
  have hcP := hcont P hPc (fun p => 2 * χ p * fderiv ℝ χ p (0, 1))
    ((continuous_const.mul hχ.continuous).mul (hDv _)) fun p hp => by simp [hD0 _ p hp]
  have hh_c : ContinuousOn h R := (he_c.add hcQ).sub hcP
  classical
  have hle : ((a, -L) : ℝ × ℝ) ≤ (L, L) := ⟨haL, by linarith [(abs_nonneg a).trans hL₁.le]⟩
  have hder : ∀ p ∈ Ioo a L ×ˢ Ioo (-L) L,
      HasFDerivAt (fun p => χ p ^ 2 * Q p) (fderiv ℝ (fun p => χ p ^ 2 * Q p) p) p ∧
      HasFDerivAt (fun p => -(χ p ^ 2 * P p)) (fderiv ℝ (fun p => -(χ p ^ 2 * P p)) p) p ∧
      fderiv ℝ (fun p => χ p ^ 2 * Q p) p (1, 0) +
        fderiv ℝ (fun p => -(χ p ^ 2 * P p)) p (0, 1) = h p := by
    intro p hp
    by_cases hps : p ∈ tsupport χ
    · obtain ⟨hdP, hdQ, hde⟩ := hd p hps hp.1.1
      have h₁ : HasFDerivAt (fun p => χ p ^ 2 * Q p) _ p :=
        ((hχd p).hasFDerivAt.pow 2).mul hdQ.hasFDerivAt
      have h₂ : HasFDerivAt (fun p => -(χ p ^ 2 * P p)) _ p :=
        (((hχd p).hasFDerivAt.pow 2).mul hdP.hasFDerivAt).neg
      refine ⟨h₁.differentiableAt.hasFDerivAt, h₂.differentiableAt.hasFDerivAt, ?_⟩
      rw [h₁.fderiv, h₂.fderiv, hh]
      simp [hde]
      ring
    · have hz : ∀ F : ℝ × ℝ → ℝ, (fun p => χ p ^ 2 * F p) =ᶠ[𝓝 p] fun _ => 0 := fun F => by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hps] with q hq
        simp [image_eq_zero_of_notMem_tsupport hq]
      have h₁ : HasFDerivAt (fun p => χ p ^ 2 * Q p) (0 : ℝ × ℝ →L[ℝ] ℝ) p :=
        (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq (hz Q)
      have h₂ : HasFDerivAt (fun p => -(χ p ^ 2 * P p)) (-0 : ℝ × ℝ →L[ℝ] ℝ) p :=
        ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq (hz P)).neg
      refine ⟨h₁.differentiableAt.hasFDerivAt, h₂.differentiableAt.hasFDerivAt, ?_⟩
      rw [h₁.fderiv, h₂.fderiv, hh]
      simp [image_eq_zero_of_notMem_tsupport hps]
  set d₁ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p =>
    if p ∈ Ioo a L ×ˢ Ioo (-L) L then fderiv ℝ (fun p => χ p ^ 2 * Q p) p
    else h p • ContinuousLinearMap.fst ℝ ℝ ℝ with hd₁
  set d₂ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p =>
    if p ∈ Ioo a L ×ˢ Ioo (-L) L then fderiv ℝ (fun p => -(χ p ^ 2 * P p)) p else 0 with hd₂
  have hdiv : ∀ p, d₁ p (1, 0) + d₂ p (0, 1) = h p := fun p => by
    by_cases hp : p ∈ Ioo a L ×ˢ Ioo (-L) L
    · simp only [hd₁, hd₂, if_pos hp]; exact (hder p hp).2.2
    · simp only [hd₁, hd₂, if_neg hp]; simp
  have hint : IntegrableOn h R := hh_c.integrableOn_compact isCompact_Icc
  have key := integral_divergence_prod_Icc_of_hasFDerivAt_of_le (fun p => χ p ^ 2 * Q p)
    (fun p => -(χ p ^ 2 * P p)) d₁ d₂ (a, -L) (L, L) hle
    (hcont Q hQc _ (hχ.continuous.pow 2) hsq0) (hcont P hPc _ (hχ.continuous.pow 2) hsq0).neg
    (fun p hp => by simp only [hd₁, if_pos hp]; exact (hder p hp).1)
    (fun p hp => by simp only [hd₂, if_pos hp]; exact (hder p hp).2.1)
    (by simp only [hdiv]; exact hint)
  simp only [hdiv] at key
  have hedge : (fun y => χ (a, y) ^ 2 * Q (a, y)) = fun _ => (0 : ℝ) := funext fun y => by
    by_cases hys : ((a, y) : ℝ × ℝ) ∈ tsupport χ
    · simp [hQ0 _ hys rfl]
    · simp [hsq0 _ hys]
  have hzero : ∫ p in R, h p = 0 := by
    simp [hR, key, hout, hedge]
  have he0 : ∀ p : ℝ × ℝ, a ≤ p.1 → 0 ≤ χ p ^ 2 * e p := fun p hp => by
    by_cases hps : p ∈ tsupport χ
    · exact mul_nonneg (sq_nonneg _)
        (nonneg_of_mul_nonneg_right ((sq_nonneg (P p)).trans (hP p hps hp)) hC)
    · simp [hsq0 p hps]
  have hbound : ∀ p ∈ R, χ p ^ 2 * e p ≤ 2 * h p + 8 * C * gradSq χ p := by
    intro p hp
    by_cases hps : p ∈ tsupport χ
    · set X := fderiv ℝ χ p (1, 0)
      set Y := fderiv ℝ χ p (0, 1)
      have hQ' := hQ p hps (hsub hp)
      have hP' := hP p hps (hsub hp)
      have i₁ := mul_le_mul_of_nonneg_left hQ' (sq_nonneg (χ p))
      have i₂ := mul_le_mul_of_nonneg_left hP' (sq_nonneg (χ p))
      refine le_of_mul_le_mul_left ?_ hC
      simp only [hh, gradSq]
      nlinarith [sq_nonneg (χ p * Q p + 4 * C * X), sq_nonneg (χ p * P p - 4 * C * Y)]
    · rw [hh, gradSq]
      simp [image_eq_zero_of_notMem_tsupport hps]
      positivity
  have hgi : Integrable (gradSq χ) :=
    (continuous_gradSq hχ).integrable_of_hasCompactSupport (hasCompactSupport_gradSq hs)
  have hei : IntegrableOn (fun p => χ p ^ 2 * e p) R :=
    he_c.integrableOn_compact isCompact_Icc
  have hmain : ∫ p in R, χ p ^ 2 * e p ≤ 8 * C * ∫ p, gradSq χ p :=
    calc ∫ p in R, χ p ^ 2 * e p ≤ ∫ p in R, 2 * h p + 8 * C * gradSq χ p :=
          setIntegral_mono_on hei ((hint.const_mul _).add (hgi.integrableOn.const_mul _))
            measurableSet_Icc hbound
      _ = 8 * C * ∫ p in R, gradSq χ p := by
          rw [integral_add (hint.const_mul _) (hgi.integrableOn.const_mul _),
            integral_const_mul, integral_const_mul, hzero]
          ring
      _ ≤ 8 * C * ∫ p, gradSq χ p := by
          exact mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hgi (Eventually.of_forall (gradSq_nonneg χ))) (by positivity)
  calc ∫⁻ p in {p | a ≤ p.1}, ENNReal.ofReal (χ p ^ 2 * e p)
      = ∫⁻ p in R, ENNReal.ofReal (χ p ^ 2 * e p) := by
        rw [← lintegral_indicator measurableSet_Icc,
          ← lintegral_indicator (measurableSet_le measurable_const measurable_fst)]
        refine lintegral_congr fun p => ?_
        by_cases hp : p ∈ {p : ℝ × ℝ | a ≤ p.1}
        · by_cases hpR : p ∈ R
          · rw [indicator_of_mem hp, indicator_of_mem hpR]
          · have : χ p = 0 := by
              by_contra hne
              have := hL p (subset_tsupport χ hne)
              exact hpR ⟨⟨hp, (abs_lt.1 this.2).1.le⟩, (abs_lt.1 this.1).2.le,
                (abs_lt.1 this.2).2.le⟩
            rw [indicator_of_mem hp, indicator_of_notMem hpR]
            simp [this]
        · rw [indicator_of_notMem hp, indicator_of_notMem fun hpR => hp (hsub hpR)]
    _ = ENNReal.ofReal (∫ p in R, χ p ^ 2 * e p) := by
        rw [ofReal_integral_eq_lintegral_ofReal hei ((ae_restrict_iff' measurableSet_Icc).2
          (Eventually.of_forall fun p hp => he0 p (hsub hp)))]
    _ ≤ ENNReal.ofReal (8 * C * ∫ p, gradSq χ p) := ENNReal.ofReal_le_ofReal hmain

/-- The profile of a cut-off: `1` up to `1` and `0` from `4` on. -/
def profile (t : ℝ) : ℝ := Real.smoothTransition ((4 - t) / 3)

/-- The profile is continuously differentiable. -/
theorem contDiff_profile : ContDiff ℝ 1 profile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 3)

/-- The profile takes values in `[0, 1]`. -/
theorem profile_mem (t : ℝ) : profile t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The profile is `1` up to `1`. -/
theorem profile_eq_one {t : ℝ} (h : t ≤ 1) : profile t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The profile vanishes from `4` on. -/
theorem profile_eq_zero {t : ℝ} (h : 4 ≤ t) : profile t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The derivative of the profile vanishes outside the interval from `1` to `4`. -/
theorem deriv_profile_eq_zero {t : ℝ} (h : t ≤ 1 ∨ 4 ≤ t) : deriv profile t = 0 := by
  rcases h with h | h
  · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun u => by
      simpa [profile_eq_one h] using (profile_mem u).2)
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun u => by
      simpa [profile_eq_zero h] using (profile_mem u).1)

/-- The derivative of the profile is bounded. -/
theorem exists_abs_deriv_profile_le : ∃ M, ∀ t, |deriv profile t| ≤ M := by
  obtain ⟨M, hM⟩ := (contDiff_profile.continuous_deriv le_rfl).bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc fun t ht => deriv_profile_eq_zero
      (t := t) (by rw [mem_Icc, not_and_or, not_le, not_le] at ht; exact ht.imp le_of_lt le_of_lt))
  exact ⟨M, hM⟩

/-- A cut-off with values in `[0, 1]` that is `1` on the disc of radius `r`, vanishes outside the
disc of radius `2 ^ n * r`, and has Dirichlet integral at most `K / n`. -/
theorem exists_cutoff : ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : ℝ × ℝ) {r : ℝ}, 0 < r → ∀ {n : ℕ}, n ≠ 0 →
    ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ (∀ p, χ p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, distSq c p ≤ r ^ 2 → χ p = 1) ∧
      (∀ p ∈ tsupport χ, distSq c p ≤ (2 ^ n * r) ^ 2) ∧
      ∫ p, gradSq χ p ≤ K / n := by
  obtain ⟨M, hM⟩ := exists_abs_deriv_profile_le
  refine ⟨256 * M ^ 2, by positivity, fun c r hr n hn => ?_⟩
  set ρ : ℕ → ℝ := fun j => r * 2 ^ j with hρ
  have hρ0 : ∀ j, 0 < ρ j := fun j => by positivity
  set χ : ℝ × ℝ → ℝ := fun p =>
    (∑ j ∈ Finset.range n, profile (distSq c p / ρ j ^ 2)) / n with hχ
  have hn' : (0 : ℝ) < n := by positivity
  have hdist : ∀ p ρ, HasFDerivAt (fun p => distSq c p / ρ) (ρ⁻¹ •
      ((2 * (p.1 - c.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * (p.2 - c.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := fun p ρ => by
    have h₁ := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const c.1).pow 2
    have h₂ := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const c.2).pow 2
    refine ((h₁.add h₂).const_mul ρ⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun q => by simp [distSq, div_eq_inv_mul]) |>.congr_fderiv ?_
    simp
  have hcd : ContDiff ℝ 1 χ := by
    refine ContDiff.div_const (ContDiff.sum fun j _ => contDiff_profile.comp ?_) _
    refine ContDiff.div_const ?_ _
    unfold distSq
    fun_prop
  have hvanish : ∀ p, (2 ^ n * r) ^ 2 ≤ distSq c p → χ p = 0 := fun p hp => by
    simp only [hχ]
    rw [Finset.sum_eq_zero, zero_div]
    intro j hj
    refine profile_eq_zero ((le_div_iff₀ (by positivity)).2 (le_trans ?_ hp))
    have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ n :=
      pow_le_pow_right₀ one_le_two (Finset.mem_range.1 hj)
    calc 4 * ρ j ^ 2 = (2 ^ (j + 1) * r) ^ 2 := by simp [hρ, pow_succ]; ring
      _ ≤ (2 ^ n * r) ^ 2 := by gcongr
  have hsupp : tsupport χ ⊆ {p | distSq c p ≤ (2 ^ n * r) ^ 2} :=
    closure_minimal (fun p hp => (le_of_not_ge fun h => hp (hvanish p h)))
      (isClosed_le (continuous_distSq c) continuous_const)
  refine ⟨χ, hcd, ?_, fun p => ⟨?_, ?_⟩, fun p hp => ?_, hsupp, ?_⟩
  · exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport χ)
      fun p hp => mem_Icc_of_distSq_le (by positivity) (hsupp hp)
  · exact div_nonneg (Finset.sum_nonneg fun j _ => (profile_mem _).1) hn'.le
  · rw [hχ, div_le_one hn']
    refine (Finset.sum_le_sum fun j _ => (profile_mem _).2).trans ?_
    simp
  · simp only [hχ]
    rw [Finset.sum_eq_card_nsmul (b := 1) fun j _ => profile_eq_one
      ((div_le_one (by positivity)).2 (hp.trans ?_))]
    · simp [hn]
    · gcongr
      exact le_mul_of_one_le_right hr.le (one_le_pow₀ one_le_two)
  set B : ℕ → Set (ℝ × ℝ) := fun j => Icc (c.1 - 2 * ρ j, c.2 - 2 * ρ j)
    (c.1 + 2 * ρ j, c.2 + 2 * ρ j) with hB
  have hgrad : ∀ p, gradSq χ p ≤
      ∑ j ∈ Finset.range n, (B j).indicator (fun _ => M ^ 2 * 16 / ρ j ^ 2 / n ^ 2) p := by
    intro p
    have hpos : ∀ j ∈ Finset.range n,
        0 ≤ (B j).indicator (fun _ => M ^ 2 * 16 / ρ j ^ 2 / (n : ℝ) ^ 2) p :=
      fun j _ => indicator_nonneg (fun _ _ => by positivity) p
    have hsum : ∀ v : ℝ × ℝ, fderiv ℝ χ p v = (∑ j ∈ Finset.range n,
        deriv profile (distSq c p / ρ j ^ 2) *
          ((ρ j ^ 2)⁻¹ * (2 * (p.1 - c.1) * v.1 + 2 * (p.2 - c.2) * v.2))) / n := fun v => by
      have h := ((HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.range n) =>
        ((contDiff_profile.differentiable one_ne_zero).differentiableAt.hasDerivAt
          |>.comp_hasFDerivAt p (hdist p (ρ j ^ 2)))).mul_const (n : ℝ)⁻¹)
      have h' : HasFDerivAt χ _ p :=
        h.congr_of_eventuallyEq (Eventually.of_forall fun q => by simp [hχ, div_eq_mul_inv])
      rw [h'.fderiv]
      simp [div_eq_inv_mul, mul_add]
    by_cases hex : ∃ j ∈ Finset.range n, deriv profile (distSq c p / ρ j ^ 2) ≠ 0
    · obtain ⟨i, hi, hne⟩ := hex
      have hint : ∀ j, deriv profile (distSq c p / ρ j ^ 2) ≠ 0 →
          ρ j ^ 2 < distSq c p ∧ distSq c p < 4 * ρ j ^ 2 := fun j hj => by
        have := mt deriv_profile_eq_zero hj
        rw [not_or, not_le, not_le, one_lt_div (by positivity), div_lt_iff₀ (by positivity)]
          at this
        exact this
      obtain ⟨hi₁, hi₂⟩ := hint i hne
      have hone : ∀ j ∈ Finset.range n, j ≠ i → deriv profile (distSq c p / ρ j ^ 2) = 0 := by
        intro j _ hji
        by_contra hj
        obtain ⟨hj₁, hj₂⟩ := hint j hj
        have key : ∀ a b : ℕ, a < b → 4 * ρ a ^ 2 ≤ ρ b ^ 2 := fun a b hab => by
          have : (2 : ℝ) ^ (a + 1) ≤ 2 ^ b := pow_le_pow_right₀ one_le_two hab
          calc 4 * ρ a ^ 2 = (r * 2 ^ (a + 1)) ^ 2 := by simp [hρ, pow_succ]; ring
            _ ≤ ρ b ^ 2 := by simp only [hρ]; gcongr
        rcases lt_or_gt_of_ne hji with h | h
        · linarith [key j i h]
        · linarith [key i j h]
      have hpB : p ∈ B i := mem_Icc_of_distSq_le (ρ := 2 * ρ i) (by positivity) (by nlinarith)
      refine le_trans (le_of_le_of_eq ?_ (indicator_of_mem hpB _).symm)
        (Finset.single_le_sum hpos hi)
      rw [gradSq, hsum, hsum, Finset.sum_eq_single_of_mem i hi (fun j hj hji => by
          simp [hone j hj hji]),
        Finset.sum_eq_single_of_mem i hi (fun j hj hji => by simp [hone j hj hji])]
      set D := deriv profile (distSq c p / ρ i ^ 2)
      have hD : D ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 (hM _)).1 (abs_le.1 (hM _)).2
      calc (D * ((ρ i ^ 2)⁻¹ * (2 * (p.1 - c.1) * 1 + 2 * (p.2 - c.2) * 0)) / n) ^ 2 +
            (D * ((ρ i ^ 2)⁻¹ * (2 * (p.1 - c.1) * 0 + 2 * (p.2 - c.2) * 1)) / n) ^ 2
          = D ^ 2 * (4 * distSq c p) / (ρ i ^ 2) ^ 2 / n ^ 2 := by
            simp only [distSq]; field_simp; ring
        _ ≤ M ^ 2 * (4 * (4 * ρ i ^ 2)) / (ρ i ^ 2) ^ 2 / n ^ 2 := by
            gcongr
            · unfold distSq; positivity
        _ = M ^ 2 * 16 / ρ i ^ 2 / n ^ 2 := by field_simp; ring
    · push Not at hex
      rw [gradSq, hsum, hsum, Finset.sum_eq_zero (fun j hj => by simp [hex j hj]),
        Finset.sum_eq_zero (fun j hj => by simp [hex j hj])]
      simpa using Finset.sum_nonneg hpos
  have hind : ∀ j ∈ Finset.range n,
      Integrable ((B j).indicator fun _ => M ^ 2 * 16 / ρ j ^ 2 / (n : ℝ) ^ 2) := fun j _ =>
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  calc ∫ p, gradSq χ p
      ≤ ∫ p, ∑ j ∈ Finset.range n,
          (B j).indicator (fun _ => M ^ 2 * 16 / ρ j ^ 2 / (n : ℝ) ^ 2) p :=
        integral_mono_of_nonneg (Eventually.of_forall (gradSq_nonneg χ))
          (integrable_finsetSum _ hind) (Eventually.of_forall hgrad)
    _ = ∑ _j ∈ Finset.range n, 256 * M ^ 2 / (n : ℝ) ^ 2 := by
        rw [integral_finsetSum _ hind]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : volume.real (B j) = 16 * ρ j ^ 2 := by
          rw [hB, Measure.real]; beta_reduce; rw [← Icc_prod_Icc, Measure.volume_eq_prod, Measure.prod_prod,
            Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by linarith [hρ0 j]), ENNReal.toReal_ofReal (by linarith [hρ0 j])]
          ring
        rw [integral_indicator measurableSet_Icc, setIntegral_const, this, smul_eq_mul]
        have := hρ0 j
        field_simp
        ring
    _ = 256 * M ^ 2 / n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- The gradient square of a product of functions with values in `[0, 1]` is at most twice the
sum of their gradient squares. -/
theorem gradSq_mul_le {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf₁ : ∀ p, f p ∈ Icc (0 : ℝ) 1) (hg₁ : ∀ p, g p ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ) :
    gradSq (f * g) p ≤ 2 * gradSq f p + 2 * gradSq g p := by
  have key : ∀ v, fderiv ℝ (f * g) p v ^ 2 ≤ 2 * fderiv ℝ f p v ^ 2 + 2 * fderiv ℝ g p v ^ 2 := by
    intro v
    rw [fderiv_mul (hf p) (hg p)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hf2 : f p ^ 2 ≤ 1 := pow_le_one₀ (hf₁ p).1 (hf₁ p).2
    have hg2 : g p ^ 2 ≤ 1 := pow_le_one₀ (hg₁ p).1 (hg₁ p).2
    nlinarith [sq_nonneg (f p * fderiv ℝ g p v - g p * fderiv ℝ f p v),
      mul_le_mul_of_nonneg_right hf2 (sq_nonneg (fderiv ℝ g p v)),
      mul_le_mul_of_nonneg_right hg2 (sq_nonneg (fderiv ℝ f p v))]
  have h₁ := key (1, 0)
  have h₂ := key (0, 1)
  simp only [gradSq]
  linarith

/-- The bound for the product of small cut-offs at the points of a finite set: a function with
values in `[0, 1]` that is `0` near each point and `1` off the discs of radius `δ`, with small
Dirichlet integral. -/
theorem exists_puncture (Z : Finset (ℝ × ℝ)) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ ω : ℝ × ℝ → ℝ, ContDiff ℝ 1 ω ∧ (∀ p, ω p ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ Z, z ∉ tsupport ω) ∧ (∀ p, (∀ z ∈ Z, δ ^ 2 < distSq z p) → ω p = 1) ∧
      Integrable (gradSq ω) ∧ ∫ p, gradSq ω p ≤ ε := by
  obtain ⟨K, hK, hcut⟩ := exists_cutoff
  induction Z using Finset.induction_on generalizing ε with
  | empty =>
    have h0 : gradSq (1 : ℝ × ℝ → ℝ) = 0 := funext fun p => by simp [gradSq, Pi.one_def]
    exact ⟨1, contDiff_const, fun p => ⟨zero_le_one, le_rfl⟩, by simp, by simp,
      by simp [h0], by simp [h0, hε.le]⟩
  | insert z Z _ ih =>
    obtain ⟨ω, hω, hω₁, hωz, hω1, hωi, hωe⟩ := ih (ε := ε / 4) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_gt (4 * K / ε)
    have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
    obtain ⟨η, hη, hηs, hη₁, hη1, hηt, hηe⟩ :=
      hcut z (r := δ / 2 ^ m) (by positivity) (n := m) (by exact_mod_cast hm0.ne')
    have hsub : ContDiff ℝ 1 fun p => 1 - η p := contDiff_const.sub hη
    have hsub₁ : ∀ p, 1 - η p ∈ Icc (0 : ℝ) 1 := fun p =>
      ⟨by linarith [(hη₁ p).2], by linarith [(hη₁ p).1]⟩
    have hgs : gradSq (fun p => 1 - η p) = gradSq η := funext fun p => by
      simp [gradSq, fderiv_const_sub]
    have hηi : Integrable (gradSq η) :=
      (continuous_gradSq hη).integrable_of_hasCompactSupport (hasCompactSupport_gradSq hηs)
    have hle := gradSq_mul_le (hω.differentiable one_ne_zero)
      (hsub.differentiable one_ne_zero) hω₁ hsub₁
    have hi : Integrable fun p => 2 * gradSq ω p + 2 * gradSq η p :=
      (hωi.const_mul _).add (hηi.const_mul _)
    refine ⟨ω * fun p => 1 - η p, hω.mul hsub,
      fun p => ⟨mul_nonneg (hω₁ p).1 (hsub₁ p).1,
        mul_le_one₀ (hω₁ p).2 (hsub₁ p).1 (hsub₁ p).2⟩, ?_, ?_, ?_, ?_⟩
    · intro y hy h
      rcases Finset.mem_insert.1 hy with rfl | hy
      · have hnear : ∀ᶠ p in 𝓝 y, (ω * fun p => 1 - η p) p = 0 := by
          filter_upwards [(continuous_distSq y).continuousAt.eventually_lt continuousAt_const
            (show distSq y y < (δ / 2 ^ m) ^ 2 by simp [distSq]; positivity)] with p hp
          simp [hη1 p hp.le]
        exact notMem_tsupport_iff_eventuallyEq.2 hnear h
      · exact hωz y hy (tsupport_mul_subset_left h)
    · intro p hp
      have h₁ := hω1 p fun y hy => hp y (Finset.mem_insert_of_mem hy)
      have h₂ : η p = 0 := by
        by_contra hne
        have := hηt p (subset_tsupport η hne)
        rw [mul_div_cancel₀ _ (by positivity)] at this
        exact absurd this (not_le.2 (hp z (Finset.mem_insert_self z Z)))
      simp [h₁, h₂]
    · refine hi.mono' ((continuous_gradSq (hω.mul hsub)).aestronglyMeasurable)
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (gradSq_nonneg _ _), ← hgs]
      exact hle p
    · calc ∫ p, gradSq (ω * fun p => 1 - η p) p ≤ ∫ p, 2 * gradSq ω p + 2 * gradSq η p := by
            refine integral_mono_of_nonneg (Eventually.of_forall (gradSq_nonneg _)) hi
              (Eventually.of_forall fun p => ?_)
            rw [← hgs]
            exact hle p
        _ = 2 * (∫ p, gradSq ω p) + 2 * ∫ p, gradSq η p := by
            rw [integral_add (hωi.const_mul _) (hηi.const_mul _), integral_const_mul,
              integral_const_mul]
        _ ≤ 2 * (ε / 4) + 2 * (ε / 4) := by
            have : K / m ≤ ε / 4 := by
              rw [div_le_iff₀ hm0]
              rw [div_lt_iff₀ hε] at hm
              linarith
            linarith
        _ = ε := by ring

/-- The part in the half plane `{a ≤ x}` of the closed disc of radius `r` about `c`. -/
def halfDisc (a : ℝ) (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.1 ∧ distSq c p ≤ r ^ 2}

/-- **The bound on small discs.**  There is a universal `K` such that, if on the part in
`{a ≤ x}` of the disc of radius `2 ^ n * r`, finitely many points excepted,
`e = ∂Q/∂x - ∂P/∂y`, `P², Q² ≤ C e`, and `Q = 0` on the line `x = a`, then the integral of `e`
over the part in `{a ≤ x}` of the disc of radius `r` is at most `K C / n`. -/
theorem exists_lintegral_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a C r : ℝ} {c : ℝ × ℝ} {n : ℕ}
    {e P Q : ℝ × ℝ → ℝ} {Z : Set (ℝ × ℝ)}, 0 < C → 0 < r → n ≠ 0 → Z.Finite →
    ContinuousOn P (halfDisc a c (2 ^ n * r) \ Z) →
    ContinuousOn Q (halfDisc a c (2 ^ n * r) \ Z) →
    ContinuousOn e (halfDisc a c (2 ^ n * r) \ Z) →
    (∀ p ∈ halfDisc a c (2 ^ n * r) \ Z, a < p.1 → DifferentiableAt ℝ P p ∧
      DifferentiableAt ℝ Q p ∧ e p = fderiv ℝ Q p (1, 0) - fderiv ℝ P p (0, 1)) →
    (∀ p ∈ halfDisc a c (2 ^ n * r) \ Z, P p ^ 2 ≤ C * e p ∧ Q p ^ 2 ≤ C * e p) →
    (∀ p ∈ halfDisc a c (2 ^ n * r) \ Z, p.1 = a → Q p = 0) →
    ∫⁻ p in halfDisc a c r, ENNReal.ofReal (e p) ≤ ENNReal.ofReal (K * C / n) := by
  obtain ⟨K, hK, hcut⟩ := exists_cutoff
  refine ⟨32 * K + 32, by positivity,
    fun {a C r c n e P Q Z} hC hr hn hZ hP hQ he hd hb h0 => ?_⟩
  obtain ⟨χ, hχ, hχs, hχ₁, hχ1, hχt, hχe⟩ := hcut c hr hn
  have hn' : (0 : ℝ) < n := by positivity
  set A : ℕ → Set (ℝ × ℝ) := fun m =>
    halfDisc a c r ∩ {p | ∀ z ∈ hZ.toFinset, (1 / ((m : ℝ) + 1)) ^ 2 < distSq z p} with hA
  have hmono : Monotone A := fun i j hij p hp => ⟨hp.1, fun z hz =>
    lt_of_le_of_lt (by gcongr) (hp.2 z hz)⟩
  have hbd : ∀ m, ∫⁻ p in A m, ENNReal.ofReal (e p) ≤
      ENNReal.ofReal ((32 * K + 32) * C / n) := fun m => by
    obtain ⟨ω, hω, hω₁, hωz, hω1, hωi, hωe⟩ := exists_puncture hZ.toFinset
      (δ := 1 / ((m : ℝ) + 1)) (ε := 1 / n) (by positivity) (by positivity)
    have hsub : ∀ p ∈ tsupport (χ * ω), a ≤ p.1 → p ∈ halfDisc a c (2 ^ n * r) \ Z :=
      fun p hp hpa => ⟨⟨hpa, hχt p (tsupport_mul_subset_left hp)⟩,
        fun hz => hωz p (hZ.mem_toFinset.2 hz) (tsupport_mul_subset_right hp)⟩
    have hsub' : tsupport (χ * ω) ∩ {p | a ≤ p.1} ⊆ halfDisc a c (2 ^ n * r) \ Z :=
      fun p hp => hsub p hp.1 hp.2
    have hmain := lintegral_sq_mul_le (hχ.mul hω) hχs.mul_right hC (hP.mono hsub')
      (hQ.mono hsub') (he.mono hsub') (fun p hp hpa => hd p (hsub p hp hpa.le) hpa)
      (fun p hp hpa => (hb p (hsub p hp hpa)).1) (fun p hp hpa => (hb p (hsub p hp hpa)).2)
      (fun p hp hpa => h0 p (hsub p hp hpa.ge) hpa)
    have hχi : Integrable (gradSq χ) :=
      (continuous_gradSq hχ).integrable_of_hasCompactSupport (hasCompactSupport_gradSq hχs)
    have hdir : ∫ p, gradSq (χ * ω) p ≤ (2 * K + 2) / n := by
      calc ∫ p, gradSq (χ * ω) p ≤ ∫ p, 2 * gradSq χ p + 2 * gradSq ω p :=
            integral_mono_of_nonneg (Eventually.of_forall (gradSq_nonneg _))
              ((hχi.const_mul _).add (hωi.const_mul _)) (Eventually.of_forall
                (gradSq_mul_le (hχ.differentiable one_ne_zero) (hω.differentiable one_ne_zero)
                  hχ₁ hω₁))
        _ = 2 * (∫ p, gradSq χ p) + 2 * ∫ p, gradSq ω p := by
            rw [integral_add (hχi.const_mul _) (hωi.const_mul _), integral_const_mul,
              integral_const_mul]
        _ ≤ 2 * (K / n) + 2 * (1 / n) := by linarith
        _ = (2 * K + 2) / n := by ring
    have hmeas : MeasurableSet (A m) := by
      refine ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le (continuous_distSq c).measurable measurable_const)).inter ?_
      simp only [ofPred_forall]
      exact MeasurableSet.biInter hZ.toFinset.countable_toSet fun z _ =>
        measurableSet_lt measurable_const (continuous_distSq z).measurable
    calc ∫⁻ p in A m, ENNReal.ofReal (e p)
        = ∫⁻ p in A m, ENNReal.ofReal ((χ * ω) p ^ 2 * e p) :=
          setLIntegral_congr_fun hmeas fun p hp => by simp [hχ1 p hp.1.2, hω1 p hp.2]
      _ ≤ ∫⁻ p in {p | a ≤ p.1}, ENNReal.ofReal ((χ * ω) p ^ 2 * e p) :=
          lintegral_mono_set fun p hp => hp.1.1
      _ ≤ ENNReal.ofReal (8 * C * ∫ p, gradSq (χ * ω) p) := hmain
      _ ≤ ENNReal.ofReal ((32 * K + 32) * C / n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc 8 * C * ∫ p, gradSq (χ * ω) p ≤ 8 * C * ((2 * K + 2) / n) := by gcongr
            _ = (16 * K + 16) * C / n := by ring
            _ ≤ (32 * K + 32) * C / n := by gcongr <;> linarith
  have hae : (halfDisc a c r : Set (ℝ × ℝ)) =ᵐ[volume] ⋃ m, A m := by
    refine (ae_eq_set.2 ⟨measure_mono_null ?_ (by rw [Measure.volume_eq_prod]; exact hZ.measure_zero _), ?_⟩)
    · rintro p ⟨hp, hpA⟩
      by_contra hpZ
      apply hpA
      have hpos : ∀ z ∈ hZ.toFinset, 0 < distSq z p := fun z hz => by
        have hne : p ≠ z := fun h => hpZ (h ▸ hZ.mem_toFinset.1 hz)
        simp only [distSq]
        rcases not_and_or.1 (mt (fun h : p.1 = z.1 ∧ p.2 = z.2 => Prod.ext h.1 h.2) hne)
          with h | h <;> positivity [sub_ne_zero.2 h]
      obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ z ∈ hZ.toFinset, δ ≤ distSq z p := by
        by_cases hemp : hZ.toFinset.Nonempty
        · exact ⟨hZ.toFinset.inf' hemp (distSq · p), (Finset.lt_inf'_iff hemp).2 hpos,
            fun z hz => Finset.inf'_le _ hz⟩
        · exact ⟨1, one_pos, fun z hz => absurd ⟨z, hz⟩ hemp⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      refine mem_iUnion.2 ⟨m, hp, fun z hz => lt_of_le_of_lt ?_ (hm.trans_le (hδ' z hz))⟩
      exact pow_le_of_le_one (by positivity)
        (div_le_one (by positivity) |>.2 (by linarith [m.cast_nonneg (α := ℝ)])) two_ne_zero
    · rw [sdiff_eq_empty.2 (iUnion_subset fun m => inter_subset_left)]
      exact measure_empty
  rw [setLIntegral_congr hae, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  exact iSup_le hbd

end FloerAnalysis.Cutoff
