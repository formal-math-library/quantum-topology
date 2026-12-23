/-
An a priori bound for `∂ₛ u + i ∂ₜ u + a ū` on the cylinder.
-/
import Canon.Lemmas.FloerApplications.Taubes.CylinderCauchy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Canon.Lemmas.FloerApplications.Taubes.CylinderEstimate.Basic
import Canon.Lemmas.FloerApplications.Taubes.PeriodicFields

/-!
# The bound on the cylinder

Let `u` be bounded on the cylinder, tend to an imaginary constant at the bottom and to zero at the
top, and let `a ≥ 0` be bounded, of finite mass below some height and bounded below above it.  The
real part of the mean of `u²` changes by minus twice the integral of `a |u|²` up to the integral of
`u` against `∂ₛ u + i ∂ₜ u + a ū`; this bounds the mean of `u` on every circle, and Cauchy's
formula bounds the rest.

## Main results

* `FarFloer.Taubes.exists_cylinder_bound`: the supremum of `u` is at most a constant times the
  integral and the supremum of `∂ₛ u + i ∂ₜ u + a ū`.
-/

open scoped ContDiff Topology ComplexConjugate
open Set Filter MeasureTheory

noncomputable section

namespace FarFloer.Taubes

theorem dbarField_sq {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u) (s t : ℝ) :
    dbarField (fun s t => u s t ^ 2) s t = 2 * u s t * dbarField u s t := by
  have h1 := ((hu.hasDerivAt_fst s t).differentiableAt.hasDerivAt).pow 2
  have h2 := ((hu.hasDerivAt_snd s t).differentiableAt.hasDerivAt).pow 2
  simp only [dbarField, timeDerivative, circleDerivative]
  rw [show deriv (fun s' => u s' t ^ 2) s = _ from h1.deriv,
    show deriv (fun t' => u s t' ^ 2) t = _ from h2.deriv]
  push_cast
  ring

theorem IsPeriodicField.sq {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u) :
    IsPeriodicField fun s t => u s t ^ 2 :=
  ⟨hu.smooth.pow 2, fun s t => congrArg (· ^ 2) (hu.periodic s t)⟩

theorem continuous_dbarField {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u) :
    Continuous fun q : ℝ × ℝ => dbarField u q.1 q.2 :=
  hu.timeDerivative.continuous.add (continuous_const.mul hu.circleDerivative.continuous)

/-- The derivative of the mean. -/
theorem hasDerivAt_mode_zero {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u) (s : ℝ) :
    HasDerivAt (mode u 0) (∫ t in (0 : ℝ)..1, dbarField u s t) s := by
  refine (hasDerivAt_mode hu 0 s).congr_deriv ?_
  have h := mode_circleDerivative hu 0 s
  rw [mode_zero, show ((2 * Real.pi * ((0 : ℤ) : ℝ) : ℝ) : ℂ) = 0 by simp, zero_mul, zero_mul]
    at h
  have h1 : IntervalIntegrable (timeDerivative u s) volume 0 1 :=
    (hu.timeDerivative.continuous_right s).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t => Complex.I * circleDerivative u s t) volume 0 1 :=
    (continuous_const.mul (hu.circleDerivative.continuous_right s)).intervalIntegrable _ _
  unfold dbarField
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul, h, mul_zero,
    add_zero, mode_zero]

theorem continuous_circleIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} (hg : Continuous fun q : ℝ × ℝ => g q.1 q.2) :
    Continuous fun s => ∫ t in (0 : ℝ)..1, g s t :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1

/-- The hypotheses of the bound. -/
structure CylinderBoundData (L B c R f₁ f₂ M : ℝ) (u : ℝ → ℝ → ℂ) (a : ℝ → ℝ → ℝ) : Prop where
  smooth : IsPeriodicField u
  continuous_coef : Continuous fun q : ℝ × ℝ => a q.1 q.2
  coef_nonneg : ∀ s t, 0 ≤ a s t
  coef_le : ∀ s t, a s t ≤ L
  mass_le : ∀ τ s₀ s₁, s₀ ≤ s₁ → s₁ ≤ R → (∫ s in s₀..s₁, ∫ t in (0 : ℝ)..1, a s (t + τ)) ≤ B
  le_coef : ∀ s t, R ≤ s → c ≤ a s t
  exists_source : ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ s, φ s ≤ f₂) ∧
    (∀ s₀ s₁, s₀ ≤ s₁ → ∫ s in s₀..s₁, φ s ≤ f₁) ∧
    ∀ s t, ‖dbarField u s t + a s t * conj (u s t)‖ ≤ φ s
  tendsto_bot : ∃ k₀ : ℂ, k₀.re = 0 ∧
    Tendsto (fun q : ℝ × ℝ => u q.1 q.2) (atBot ×ˢ ⊤) (𝓝 k₀)
  tendsto_top : Tendsto (fun q : ℝ × ℝ => u q.1 q.2) (atTop ×ˢ ⊤) (𝓝 0)
  norm_le : ∀ s t, ‖u s t‖ ≤ M

namespace CylinderBoundData

variable {L B c R f₁ f₂ M : ℝ} {u : ℝ → ℝ → ℂ} {a : ℝ → ℝ → ℝ}
  (H : CylinderBoundData L B c R f₁ f₂ M u a)

include H

theorem translate (τ : ℝ) :
    CylinderBoundData L B c R f₁ f₂ M (fun s t => u s (t + τ)) fun s t => a s (t + τ) := by
  have hu := H.smooth
  have hd : ∀ s t, dbarField (fun s t => u s (t + τ)) s t = dbarField u s (t + τ) := fun s t => by
    simp only [dbarField, timeDerivative, circleDerivative, deriv_comp_add_const]
  have hshift : ∀ l : Filter ℝ,
      Tendsto (fun q : ℝ × ℝ => (q.1, q.2 + τ)) (l ×ˢ ⊤) (l ×ˢ ⊤) := fun l =>
    tendsto_fst.prodMk Filter.tendsto_top
  obtain ⟨φ, h1, h2, h3, h4⟩ := H.exists_source
  obtain ⟨k₀, hk, hk'⟩ := H.tendsto_bot
  refine ⟨⟨hu.smooth.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)), fun s t => ?_⟩,
    H.continuous_coef.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)),
    fun s t => H.coef_nonneg s _, fun s t => H.coef_le s _, fun τ' s₀ s₁ h h' => ?_,
    fun s t h => H.le_coef s _ h, ⟨φ, h1, h2, h3, fun s t => by rw [hd]; exact h4 s _⟩,
    ⟨k₀, hk, hk'.comp (hshift _)⟩, H.tendsto_top.comp (hshift _), fun s t => H.norm_le s _⟩
  · show u s (t + 1 + τ) = u s (t + τ)
    rw [add_right_comm]
    exact hu.periodic s _
  · simpa only [add_assoc] using H.mass_le (τ' + τ) s₀ s₁ h h'

/-- The mean of `u²` and the integral of `a |u|²`. -/
theorem energy_le : ∃ k₀ : ℂ, Tendsto (mode u 0) atBot (𝓝 k₀) ∧ ‖k₀‖ ^ 2 ≤ 2 * f₁ * M ∧
    ∀ s₀ s₁, s₀ ≤ s₁ → (∫ s in s₀..s₁, ∫ t in (0 : ℝ)..1, a s t * ‖u s t‖ ^ 2) ≤ f₁ * M := by
  have hu := H.smooth
  obtain ⟨φ, hφ, -, hφ1, hφu⟩ := H.exists_source
  obtain ⟨k₀, hk₀, hbot⟩ := H.tendsto_bot
  have hlim : ∀ {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] {g : ℝ → ℝ → ℂ} {k : ℂ},
      Tendsto (fun q : ℝ × ℝ => g q.1 q.2) (l ×ˢ ⊤) (𝓝 k) → (∀ s, Continuous (g s)) →
      Tendsto (mode g 0) l (𝓝 k) := by
    intro l _ _ g k h hg
    rw [Metric.tendsto_nhds] at h ⊢
    intro ε hε
    have h' := Filter.mem_prod_top.1 (h (ε / 2) (half_pos hε))
    filter_upwards [h'] with s hs
    have hk : mode g 0 s - k = ∫ t in (0 : ℝ)..1, g s t - k := by
      rw [intervalIntegral.integral_sub ((hg s).intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, mode_zero]
      simp
    rw [dist_eq_norm, hk]
    refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
      fun t _ => ?_) (by simpa using half_lt_self hε)
    rw [← dist_eq_norm]
    exact (hs t).le
  set A := fun s => ∫ t in (0 : ℝ)..1, a s t * ‖u s t‖ ^ 2
  have hcA : Continuous fun q : ℝ × ℝ => a q.1 q.2 * ‖u q.1 q.2‖ ^ 2 :=
    H.continuous_coef.mul (hu.continuous.norm.pow 2)
  set E := fun s => (mode (fun s t => u s t ^ 2) 0 s).re
  have hE : ∀ s, HasDerivAt E (∫ t in (0 : ℝ)..1, dbarField (fun s t => u s t ^ 2) s t).re s :=
    fun s => Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_mode_zero hu.sq s)
  have hE' : ∀ s, (∫ t in (0 : ℝ)..1, dbarField (fun s t => u s t ^ 2) s t).re ≤
      2 * (M * φ s) - 2 * A s := fun s => by
    have hd : Continuous fun t => dbarField (fun s t => u s t ^ 2) s t :=
      (continuous_dbarField hu.sq).comp (Continuous.prodMk_right s)
    have hi := hd.intervalIntegrable (μ := volume) 0 1
    have hA : Continuous fun t => 2 * (a s t * ‖u s t‖ ^ 2) :=
      continuous_const.mul (hcA.comp (Continuous.prodMk_right s))
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hi]
    refine (intervalIntegral.integral_mono_on zero_le_one
      (g := fun t => 2 * (M * φ s) - 2 * (a s t * ‖u s t‖ ^ 2))
      ((Complex.reCLM.continuous.comp hd).intervalIntegrable _ _)
      ((continuous_const.sub hA).intervalIntegrable _ _) fun t _ => ?_).trans_eq ?_
    · rw [Function.comp_apply, Complex.reCLM_apply, dbarField_sq hu,
        show dbarField u s t = (dbarField u s t + a s t * conj (u s t)) - a s t * conj (u s t) by
          ring, mul_sub, Complex.sub_re]
      refine sub_le_sub ((Complex.re_le_norm _).trans ?_) (le_of_eq ?_)
      · rw [norm_mul, norm_mul, Complex.norm_two, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (H.norm_le s t) (hφu s t) (norm_nonneg _)
          ((norm_nonneg _).trans (H.norm_le s t))) zero_le_two
      · rw [show 2 * u s t * ((a s t : ℂ) * conj (u s t)) = ((2 * a s t : ℝ) : ℂ) *
          (u s t * conj (u s t)) by push_cast; ring, Complex.mul_conj, ← Complex.ofReal_mul,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        ring
    · rw [intervalIntegral.integral_sub intervalIntegrable_const (hA.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp [A]
  have hM : 0 ≤ M := (norm_nonneg _).trans (H.norm_le 0 0)
  have hAc : Continuous A := continuous_circleIntegral hcA
  have key : ∀ s₀ s₁, s₀ ≤ s₁ → E s₁ - E s₀ ≤ 2 * (f₁ * M) - 2 * ∫ s in s₀..s₁, A s :=
    fun s₀ s₁ h => by
    have hc : Continuous fun s => (∫ t in (0 : ℝ)..1, dbarField (fun s t => u s t ^ 2) s t).re :=
      Complex.continuous_re.comp (continuous_circleIntegral (continuous_dbarField hu.sq))
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hE s)
      (hc.intervalIntegrable _ _)]
    have i1 : IntervalIntegrable (fun s => 2 * (M * φ s)) volume s₀ s₁ :=
      (by fun_prop : Continuous fun s => 2 * (M * φ s)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => 2 * A s) volume s₀ s₁ :=
      (by fun_prop : Continuous fun s => 2 * A s).intervalIntegrable _ _
    refine (intervalIntegral.integral_mono_on h (hc.intervalIntegrable _ _) (i1.sub i2)
      fun s _ => hE' s).trans ?_
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_comm f₁ M]
    linarith [mul_le_mul_of_nonneg_left (hφ1 s₀ s₁ h) hM]
  have hA0 : ∀ s, 0 ≤ A s := fun s => intervalIntegral.integral_nonneg zero_le_one fun t _ =>
    mul_nonneg (H.coef_nonneg s t) (sq_nonneg _)
  have hmain : ∀ s₀ s₁, s₀ ≤ s₁ → 2 * (∫ s in s₀..s₁, A s) + ‖k₀‖ ^ 2 ≤ 2 * (f₁ * M) :=
    fun s₀ s₁ h => by
    have hb : Tendsto E atBot (𝓝 (k₀ ^ 2).re) :=
      (Complex.continuous_re.tendsto _).comp (hlim (hbot.pow 2) hu.sq.continuous_right)
    have ht : Tendsto E atTop (𝓝 0) := by
      have e : ((0 : ℂ) ^ 2).re = 0 := by simp
      exact e ▸ (Complex.continuous_re.tendsto _).comp
        (hlim (H.tendsto_top.pow 2) hu.sq.continuous_right)
    have hre : (k₀ ^ 2).re = -‖k₀‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, Complex.mul_re, hk₀]
      ring
    have hn : Tendsto (fun n : ℝ => E n - E (-n)) atTop (𝓝 (0 - (k₀ ^ 2).re)) :=
      ht.sub (hb.comp tendsto_neg_atTop_atBot)
    have := le_of_tendsto hn (b := 2 * (f₁ * M) - 2 * ∫ s in s₀..s₁, A s) (by
      filter_upwards [eventually_ge_atTop (max (-s₀) s₁)] with n hn
      have h1 : -n ≤ s₀ := by linarith [le_max_left (-s₀) s₁]
      have h2 : s₁ ≤ n := (le_max_right _ _).trans hn
      refine (key (-n) n (h1.trans (h.trans h2))).trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_left ?_ zero_le_two) _)
      exact intervalIntegral.integral_mono_interval h1 h h2 (Eventually.of_forall hA0)
        (hAc.intervalIntegrable _ _))
    linarith
  refine ⟨k₀, hlim hbot hu.continuous_right, ?_, fun s₀ s₁ h => ?_⟩
  · have := hmain 0 0 le_rfl
    rw [intervalIntegral.integral_same] at this
    linarith
  · linarith [hmain s₀ s₁ h, sq_nonneg ‖k₀‖]

/-- The integral of `a |u|` against a weight, by the inequality of means. -/
theorem integral_norm_dbarField_le {w : ℝ → ℝ} {l : ℝ} (hl : 0 < l) {s₀ s₁ : ℝ} (h : s₀ ≤ s₁)
    (hw : ContinuousOn w (Icc s₀ s₁)) (hw' : ∀ s ∈ Icc s₀ s₁, 0 ≤ w s ∧ w s ≤ 1) :
    ∫ s in s₀..s₁, w s * ∫ t in (0 : ℝ)..1, ‖dbarField u s t‖ ≤
      l / 2 * (∫ s in s₀..s₁, w s * ∫ t in (0 : ℝ)..1, a s t) + (f₁ * M / (2 * l) + f₁) := by
  have hu := H.smooth
  obtain ⟨φ, hφ, -, hφ1, hφu⟩ := H.exists_source
  obtain ⟨-, -, -, hA⟩ := H.energy_le
  have hcA : Continuous fun q : ℝ × ℝ => a q.1 q.2 * ‖u q.1 q.2‖ ^ 2 :=
    H.continuous_coef.mul (hu.continuous.norm.pow 2)
  have hca := continuous_circleIntegral (g := a) H.continuous_coef
  have hcA' := continuous_circleIntegral (g := fun s t => a s t * ‖u s t‖ ^ 2) hcA
  have hcd := continuous_circleIntegral (g := fun s t => ‖dbarField u s t‖)
    (continuous_dbarField hu).norm
  have hpt : ∀ s t, ‖dbarField u s t‖ ≤
      l / 2 * a s t + (a s t * ‖u s t‖ ^ 2 / (2 * l) + φ s) := fun s t => by
    have h1 := norm_sub_le (dbarField u s t + a s t * conj (u s t)) (a s t * conj (u s t))
    rw [add_sub_cancel_right, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (H.coef_nonneg s t)] at h1
    have h2 : a s t * ‖u s t‖ ≤ l / 2 * a s t + a s t * ‖u s t‖ ^ 2 / (2 * l) := by
      have : l / 2 * a s t + a s t * ‖u s t‖ ^ 2 / (2 * l) - a s t * ‖u s t‖ =
          a s t * (‖u s t‖ - l) ^ 2 / (2 * l) := by field_simp; ring
      have : 0 ≤ a s t * (‖u s t‖ - l) ^ 2 / (2 * l) := by
        have := H.coef_nonneg s t; positivity
      linarith
    linarith [hφu s t]
  have hpt' : ∀ s ∈ Icc s₀ s₁, w s * ∫ t in (0 : ℝ)..1, ‖dbarField u s t‖ ≤
      l / 2 * (w s * ∫ t in (0 : ℝ)..1, a s t) +
        ((∫ t in (0 : ℝ)..1, a s t * ‖u s t‖ ^ 2) / (2 * l) + φ s) := fun s hs => by
    have i1 : IntervalIntegrable (fun t => l / 2 * a s t) volume 0 1 :=
      (continuous_const.mul (H.continuous_coef.comp
        (Continuous.prodMk_right s))).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => a s t * ‖u s t‖ ^ 2 / (2 * l)) volume 0 1 :=
      ((hcA.comp (Continuous.prodMk_right s)).div_const _).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun t => a s t * ‖u s t‖ ^ 2 / (2 * l) + φ s) volume 0 1 :=
      i2.add intervalIntegrable_const
    have hint : ∫ t in (0 : ℝ)..1, ‖dbarField u s t‖ ≤ l / 2 * (∫ t in (0 : ℝ)..1, a s t) +
        ((∫ t in (0 : ℝ)..1, a s t * ‖u s t‖ ^ 2) / (2 * l) + φ s) := by
      refine (intervalIntegral.integral_mono_on zero_le_one
        (((continuous_dbarField hu).comp
          (Continuous.prodMk_right s)).norm.intervalIntegrable _ _)
        (i1.add i3) fun t _ => hpt s t).trans_eq ?_
      rw [intervalIntegral.integral_add i1 i3, intervalIntegral.integral_add i2
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div, intervalIntegral.integral_const]
      simp
    obtain ⟨hw0, hw1⟩ := hw' s hs
    refine (mul_le_mul_of_nonneg_left hint hw0).trans ?_
    rw [mul_add, ← mul_assoc, mul_comm (w s) (l / 2), mul_assoc]
    refine add_le_add le_rfl (mul_le_of_le_one_left (add_nonneg (div_nonneg
      (intervalIntegral.integral_nonneg zero_le_one fun t _ =>
        mul_nonneg (H.coef_nonneg s t) (sq_nonneg _)) (by positivity)) ?_) hw1)
    exact (norm_nonneg _).trans (hφu s 0)
  have hwi : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable (fun s => w s * g s) volume s₀ s₁ :=
    fun hg => (hw.mul hg.continuousOn).intervalIntegrable_of_Icc h
  have i4 : IntervalIntegrable (fun s => l / 2 * (w s * ∫ t in (0 : ℝ)..1, a s t))
      volume s₀ s₁ := (hwi hca).const_mul _
  have i5 : IntervalIntegrable (fun s => (∫ t in (0 : ℝ)..1, a s t * ‖u s t‖ ^ 2) / (2 * l))
      volume s₀ s₁ := (hcA'.div_const _).intervalIntegrable _ _
  refine (intervalIntegral.integral_mono_on h (hwi hcd)
    (i4.add (i5.add (hφ.intervalIntegrable _ _))) hpt').trans ?_
  rw [intervalIntegral.integral_add i4 (i5.add (hφ.intervalIntegrable _ _)),
    intervalIntegral.integral_add i5 (hφ.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
  gcongr
  · exact hA s₀ s₁ h
  · exact hφ1 s₀ s₁ h

/-- The mean of `u`. -/
theorem norm_mode_zero_le (hB : 0 < B) (hc : 0 < c) (hM : 0 < M) (σ : ℝ) :
    ‖mode u 0 σ‖ ≤ M / 8 + (4 * B + 4 * (2 * L / c + 2) + 9) * f₁ := by
  have hu := H.smooth
  obtain ⟨φ, hφ, -, hφ1, hφu⟩ := H.exists_source
  obtain ⟨k₀, hk₀, hk, hA⟩ := H.energy_le
  have hf : 0 ≤ f₁ := le_trans (by simp) (hφ1 0 0 le_rfl)
  have hL : 0 ≤ L := (H.coef_nonneg 0 0).trans (H.coef_le 0 0)
  have amgm : ∀ {x K : ℝ}, 0 ≤ x → 0 ≤ K → x ^ 2 ≤ K * (f₁ * M) → x ≤ M / 16 + 4 * K * f₁ := by
    intro x K hx hK h
    refine le_of_sq_le_sq (h.trans ?_) (by positivity)
    nlinarith [sq_nonneg (M / 16 - 4 * K * f₁)]
  have hKc : 0 ≤ 2 * L / c + 2 := by positivity
  rcases le_total σ R with hσ | hσ
  · have h0 : ‖k₀‖ ≤ M / 16 + 4 * 2 * f₁ :=
      amgm (norm_nonneg _) zero_le_two (by linarith)
    refine le_trans (le_of_tendsto (tendsto_const_nhds.sub hk₀).norm
      (b := M / 16 + (4 * B + 1) * f₁) ?_ |> fun h => (norm_le_norm_sub_add _ k₀).trans
        (add_le_add h h0)) (by nlinarith)
    filter_upwards [eventually_le_atBot σ] with s hs
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_mode_zero hu r)
      ((continuous_circleIntegral (continuous_dbarField hu)).intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
    have hd := continuous_circleIntegral (g := fun s t => ‖dbarField u s t‖)
      (continuous_dbarField hu).norm
    refine (intervalIntegral.integral_mono_on hs
      ((continuous_circleIntegral (continuous_dbarField hu)).norm.intervalIntegrable _ _)
      ((continuous_const.mul hd).intervalIntegrable _ _) (g := fun r =>
        (1 : ℝ) * ∫ t in (0 : ℝ)..1, ‖dbarField u r t‖) fun r _ => ?_).trans ?_
    · rw [one_mul]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    refine (H.integral_norm_dbarField_le (w := fun _ => (1 : ℝ)) (l := M / (8 * B)) (by positivity)
      hs continuousOn_const fun _ _ => ⟨zero_le_one, le_rfl⟩).trans ?_
    have hm := H.mass_le 0 s σ hs hσ
    simp only [add_zero] at hm
    simp only [one_mul]
    have e : f₁ * M / (2 * (M / (8 * B))) = 4 * B * f₁ := by field_simp; ring
    have e' : M / (8 * B) / 2 * B = M / 16 := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ M / (8 * B) / 2 by positivity)]
  · refine le_trans (amgm (norm_nonneg _) hKc ?_) (by nlinarith)
    set A := fun s => ∫ t in (0 : ℝ)..1, a s t * ‖u s t‖ ^ 2
    have hcA : Continuous A :=
      continuous_circleIntegral (H.continuous_coef.mul (hu.continuous.norm.pow 2))
    have htop : Tendsto (fun s => ‖mode u 0 s‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Filter.mem_prod_top.1
        (Metric.tendsto_nhds.1 H.tendsto_top (ε / 2) (half_pos hε))] with s hs
      rw [Real.dist_eq, sub_zero, abs_norm]
      exact lt_of_le_of_lt (norm_mode_le (fun t => by
        simpa using (hs t).le) 0) (half_lt_self hε)
    have hlim : Tendsto (fun s => ‖mode u 0 σ‖ ^ 2 - ‖mode u 0 s‖ ^ 2) atTop
        (𝓝 (‖mode u 0 σ‖ ^ 2 - 0 ^ 2)) := tendsto_const_nhds.sub (htop.pow 2)
    refine le_of_tendsto (by simpa using hlim) ?_
    filter_upwards [eventually_ge_atTop σ] with s hs
    have hder : ∀ r, HasDerivAt (fun r => ‖mode u 0 r‖ ^ 2)
        (2 * inner ℝ (mode u 0 r) (∫ t in (0 : ℝ)..1, dbarField u r t)) r :=
      fun r => (hasDerivAt_mode_zero hu r).norm_sq
    have hcm : Continuous (mode u 0) := (contDiff_mode hu 0).continuous
    have hci : Continuous fun r => 2 * inner ℝ (mode u 0 r)
        (∫ t in (0 : ℝ)..1, dbarField u r t) :=
      continuous_const.mul (hcm.inner (continuous_circleIntegral (continuous_dbarField hu)))
    have hle : ∀ r ∈ Icc σ s, -(2 * inner ℝ (mode u 0 r) (∫ t in (0 : ℝ)..1, dbarField u r t)) ≤
        2 * L / c * A r + 2 * M * φ r := fun r hr => by
      have hcu : Continuous fun t => ‖u r t‖ := (hu.continuous_right r).norm
      set x := ∫ t in (0 : ℝ)..1, ‖u r t‖ with hx
      have hx0 : 0 ≤ x := intervalIntegral.integral_nonneg zero_le_one fun t _ => norm_nonneg _
      have hm : ‖mode u 0 r‖ ≤ x := by
        rw [mode_zero]
        exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
      have hxM : x ≤ M := by
        refine (intervalIntegral.integral_mono_on zero_le_one (hcu.intervalIntegrable _ _)
          intervalIntegrable_const fun t _ => H.norm_le r t).trans_eq (by simp)
      have hd : ‖∫ t in (0 : ℝ)..1, dbarField u r t‖ ≤ L * x + φ r := by
        refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
        have hdr : Continuous fun t => ‖dbarField u r t‖ :=
          ((continuous_dbarField hu).comp (Continuous.prodMk_right r)).norm
        have hLu : IntervalIntegrable (fun t => L * ‖u r t‖) volume 0 1 :=
          (hcu.intervalIntegrable _ _).const_mul L
        refine (intervalIntegral.integral_mono_on zero_le_one (hdr.intervalIntegrable _ _)
          (hLu.add intervalIntegrable_const)
          (g := fun t => L * ‖u r t‖ + φ r) fun t _ => ?_).trans_eq ?_
        · have h1 := norm_sub_le (dbarField u r t + a r t * conj (u r t)) (a r t * conj (u r t))
          rw [add_sub_cancel_right, norm_mul, Complex.norm_conj, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (H.coef_nonneg r t)] at h1
          linarith [hφu r t, mul_le_mul_of_nonneg_right (H.coef_le r t) (norm_nonneg (u r t))]
        · rw [intervalIntegral.integral_add hLu intervalIntegrable_const,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, ← hx]
          simp
      have hsq : c * x ^ 2 ≤ A r := by
        refine le_trans ?_ (intervalIntegral.integral_mono_on zero_le_one
          (f := fun t => c * (2 * x * ‖u r t‖ - x ^ 2))
          ((continuous_const.mul ((continuous_const.mul hcu).sub
            continuous_const)).intervalIntegrable _ _)
          (((H.continuous_coef.comp (Continuous.prodMk_right r)).mul
            (hcu.pow 2)).intervalIntegrable _ _) fun t _ => ?_)
        · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
            ((hcu.intervalIntegrable _ _).const_mul _) intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← hx]
          refine le_of_eq ?_
          simp only [sub_zero, one_smul]
          ring
        · refine (mul_le_mul_of_nonneg_left (show 2 * x * ‖u r t‖ - x ^ 2 ≤ ‖u r t‖ ^ 2 by
            nlinarith [sq_nonneg (‖u r t‖ - x)]) hc.le).trans ?_
          exact mul_le_mul_of_nonneg_right (H.le_coef r t (hσ.trans hr.1)) (sq_nonneg _)
      have hi := abs_real_inner_le_norm (mode u 0 r) (∫ t in (0 : ℝ)..1, dbarField u r t)
      have h1 : ‖mode u 0 r‖ * ‖∫ t in (0 : ℝ)..1, dbarField u r t‖ ≤ x * (L * x + φ r) :=
        mul_le_mul hm hd (norm_nonneg _) hx0
      have h2 : L * x ^ 2 ≤ L / c * A r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        nlinarith
      have h3 : x * φ r ≤ M * φ r :=
        mul_le_mul_of_nonneg_right hxM ((norm_nonneg _).trans (hφu r 0))
      rw [show 2 * L / c * A r = 2 * (L / c * A r) by ring]
      linarith [(abs_le.1 hi).1]
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r (_ : r ∈ uIcc σ s) => hder r)
      (hci.intervalIntegrable _ _)
    have i1 : IntervalIntegrable (fun r => 2 * L / c * A r) volume σ s :=
      (hcA.intervalIntegrable _ _).const_mul _
    have i2 : IntervalIntegrable (fun r => 2 * M * φ r) volume σ s :=
      (hφ.intervalIntegrable _ _).const_mul _
    have h1 := intervalIntegral.integral_mono_on hs (μ := volume)
      (hci.neg.intervalIntegrable _ _) (i1.add i2) hle
    simp only [Pi.neg_apply] at h1
    rw [intervalIntegral.integral_neg, e, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left (hA σ s hs) (show 0 ≤ 2 * L / c by positivity),
      mul_le_mul_of_nonneg_left (hφ1 σ s hs) (show 0 ≤ 2 * M by positivity)]

/-- The value at `(σ, 0)` against the mean. -/
theorem norm_sub_mode_le_data {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hM : 0 < M) (σ : ℝ) :
    ‖u σ 0 - mode u 0 σ‖ ≤ 96 * Real.exp (2 * Real.pi) * Real.sqrt η * (L * M + f₂) +
      M / 16 + (4 * (L + 1) * (Real.exp (2 * Real.pi) / η) ^ 2 +
        2 * (Real.exp (2 * Real.pi) / η)) * f₁ := by
  have hu := H.smooth
  obtain ⟨φ, hφ, hφ', hφ1, hφu⟩ := H.exists_source
  have hL : 0 ≤ L := (H.coef_nonneg 0 0).trans (H.coef_le 0 0)
  set C := Real.exp (2 * Real.pi) with hCdef
  have hC : 0 < C := Real.exp_pos _
  have hfi : 0 ≤ L * M + f₂ :=
    add_nonneg (mul_nonneg hL hM.le) (((norm_nonneg _).trans (hφu 0 0)).trans (hφ' 0))
  set w := fun s => Real.exp (-(2 * Real.pi * |s - σ|))
  have hw : Continuous w := by fun_prop
  set m := fun s => ∫ t in (0 : ℝ)..1, ‖dbarField u s t‖
  have hm : Continuous m := continuous_circleIntegral (continuous_dbarField hu).norm
  have hdb : ∀ s t, ‖dbarField u s t‖ ≤ L * M + f₂ := fun s t => by
    have h1 := norm_sub_le (dbarField u s t + a s t * conj (u s t)) (a s t * conj (u s t))
    rw [add_sub_cancel_right, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (H.coef_nonneg s t)] at h1
    linarith [hφu s t, hφ' s, mul_le_mul (H.coef_le s t) (H.norm_le s t) (norm_nonneg _) hL]
  set Φ := fun s => 48 * C * (L * M + f₂) * bandWeight η |s - σ| + C / η * (w s * m s)
  have hband : ContinuousOn (fun s => bandWeight η |s - σ|) {s | s ≠ σ} := by
    refine continuousOn_const.div (by fun_prop) fun s hs => ?_
    have : 0 < Real.sqrt |s - σ| := Real.sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 hs))
    positivity
  have hΦ : ContinuousOn Φ {s | s ≠ σ} :=
    (continuousOn_const.mul hband).add (continuous_const.mul (hw.mul hm)).continuousOn
  have hpos : ∀ s, 0 ≤ C / η * (w s * m s) := fun s => mul_nonneg (by positivity)
    (mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg zero_le_one
      fun t _ => norm_nonneg _))
  have hbound : ∀ s, s ≠ σ →
      ∫ t in (0 : ℝ)..1, ‖dbarField u s t‖ * ‖cauchyKernel (s - σ) t‖ ≤ Φ s := fun s hs => by
    have hk := continuous_cauchyKernel (sub_ne_zero.2 hs)
    have hi : IntervalIntegrable (fun t => ‖dbarField u s t‖ * ‖cauchyKernel (s - σ) t‖)
        volume 0 1 :=
      ((((continuous_dbarField hu).comp (Continuous.prodMk_right s)).norm).mul
        hk.norm).intervalIntegrable _ _
    have hy : 0 < |s - σ| := abs_pos.2 (sub_ne_zero.2 hs)
    rcases le_or_gt |s - σ| η with hle | hgt
    · refine le_trans ?_ (le_add_of_nonneg_right (hpos s))
      refine (intervalIntegral.integral_mono_on zero_le_one hi
        ((hk.norm.intervalIntegrable _ _).const_mul (L * M + f₂))
        fun t _ => mul_le_mul_of_nonneg_right (hdb s t) (norm_nonneg _)).trans ?_
      rw [intervalIntegral.integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (integral_norm_cauchyKernel_le (sub_ne_zero.2 hs))
        hfi).trans ?_
      rw [min_eq_left (hle.trans hη1), ← hCdef]
      have he : Real.exp (-(2 * Real.pi * |s - σ|)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
      have hb : 1 / Real.sqrt |s - σ| ≤ 8 * bandWeight η |s - σ| := by
        have h1 : Real.sqrt (|s - σ| / η) ≤ 1 :=
          Real.sqrt_le_one.2 ((div_le_one hη).2 hle)
        have h2 : 0 < Real.sqrt |s - σ| := Real.sqrt_pos.2 hy
        rw [bandWeight, mul_one_div, div_le_div_iff₀ h2 (by positivity)]
        have h3 : (1 + Real.sqrt (|s - σ| / η)) ^ 2 ≤ 4 := by
          nlinarith [Real.sqrt_nonneg (|s - σ| / η)]
        nlinarith
      calc (L * M + f₂) * (4 * C * Real.exp (-(2 * Real.pi * |s - σ|)) / Real.sqrt |s - σ|)
          ≤ (L * M + f₂) * (4 * C * (1 / Real.sqrt |s - σ|)) := by
            rw [← mul_one_div]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right (by positivity) he) (by positivity)) hfi
        _ ≤ (L * M + f₂) * (4 * C * (8 * bandWeight η |s - σ|)) := by gcongr
        _ ≤ _ := by
            have : 0 ≤ bandWeight η |s - σ| := by rw [bandWeight]; positivity
            nlinarith [mul_nonneg (mul_nonneg hC.le hfi) this]
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) (by
        rw [bandWeight]; positivity)))
      refine (intervalIntegral.integral_mono_on zero_le_one hi
        ((((continuous_dbarField hu).comp (Continuous.prodMk_right s)).norm.intervalIntegrable
          _ _).mul_const (C / η * w s)) fun t ht => mul_le_mul_of_nonneg_left
            (norm_cauchyKernel_le_of_le hη hη1 hgt.le ht) (norm_nonneg _)).trans_eq ?_
      rw [intervalIntegral.integral_mul_const]
      simp only [m, Function.comp_apply]
      ring
  set l := M * η / (4 * C * (L + 1)) with hl
  have hl0 : 0 < l := by positivity
  set N := 48 * C * Real.sqrt η * (L * M + f₂) +
    C / η * (l / 2 * (L / (2 * Real.pi)) + (f₁ * M / (2 * l) + f₁))
  have hN : ∀ c d, c ≤ d → σ ∉ Icc c d → ∫ s in c..d, Φ s ≤ N := fun c d hcd hσ => by
    have hsub : Icc c d ⊆ {s | s ≠ σ} := fun s hs h => hσ (h ▸ hs)
    have i1 : IntervalIntegrable (fun s => 48 * C * (L * M + f₂) * bandWeight η |s - σ|)
        volume c d := ((continuousOn_const.mul hband).mono hsub).intervalIntegrable_of_Icc hcd
    have i2 : IntervalIntegrable (fun s => C / η * (w s * m s)) volume c d :=
      ((hw.mul hm).intervalIntegrable _ _).const_mul _
    show ∫ s in c..d, 48 * C * (L * M + f₂) * bandWeight η |s - σ| + C / η * (w s * m s) ≤ N
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · rw [show 48 * C * Real.sqrt η * (L * M + f₂) = 48 * C * (L * M + f₂) * Real.sqrt η by ring]
      exact mul_le_mul_of_nonneg_left (integral_bandWeight_le hη hcd hσ) (by positivity)
    refine (H.integral_norm_dbarField_le hl0 hcd hw.continuousOn fun s _ =>
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by
        nlinarith [Real.pi_pos, abs_nonneg (s - σ)])⟩).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
    have hca := continuous_circleIntegral (g := a) H.continuous_coef
    refine (intervalIntegral.integral_mono_on hcd ((hw.mul hca).intervalIntegrable _ _)
      ((hw.mul continuous_const).intervalIntegrable _ _) (g := fun s => w s * L) fun s _ =>
      mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans ?_
    · exact (intervalIntegral.integral_mono_on zero_le_one
        ((H.continuous_coef.comp (Continuous.prodMk_right s)).intervalIntegrable _ _)
        intervalIntegrable_const fun t _ => H.coef_le s t).trans_eq (by simp)
    rw [intervalIntegral.integral_mul_const, mul_comm, div_eq_mul_one_div L]
    refine mul_le_mul_of_nonneg_left ?_ hL
    refine integral_abs_sub_le (g := fun y => Real.exp (-(2 * Real.pi * y)))
      (G := fun y => -Real.exp (-(2 * Real.pi * y)) / (2 * Real.pi)) (fun y _ => ?_)
      (by fun_prop) (fun x y hx _ => ?_) hcd hσ
    · refine ((((hasDerivAt_id' y).const_mul (2 * Real.pi)).fun_neg.exp.fun_neg).div_const
        _).congr_deriv ?_
      field_simp
    · rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ Real.two_pi_pos.le
      linarith [Real.exp_pos (-(2 * Real.pi * y)),
        Real.exp_le_one_iff.2 (show -(2 * Real.pi * x) ≤ 0 by nlinarith [Real.pi_pos])]
  have hmain : ‖u σ 0 - mode u 0 σ‖ ≤ 2 * N := by
    have h1 : Tendsto (fun n : ℝ => M * (4 * C * Real.exp (-(2 * Real.pi * n))) * 2 + 2 * N) atTop
        (𝓝 (0 + 2 * N)) := by
      refine Tendsto.add_const _ ?_
      have := ((Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop
          Real.two_pi_pos))).const_mul (M * (4 * C))).mul_const 2
      simpa [Function.comp_def, mul_assoc] using this
    rw [zero_add] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (norm_sub_mode_le hu (a := σ - n) (b := σ + n) (by linarith) (by linarith) hΦ
      (fun s _ hs => hbound s hs) (fun c d _ hcd _ hσ => hN c d hcd hσ)).trans ?_
    have hp : ∀ s, |s - σ| = n → ‖cauchyPairing u σ s‖ ≤
        M * (4 * C * Real.exp (-(2 * Real.pi * n))) := fun s hs => by
      have hne : s ≠ σ := by
        rintro rfl
        simp at hs
        linarith
      have := norm_cauchyPairing_le hu (σ := σ) hne (H.norm_le s)
      rwa [hs, min_eq_right hn, Real.sqrt_one, div_one, ← hCdef] at this
    linarith [hp (σ - n) (by simp [abs_of_pos (lt_of_lt_of_le one_pos hn)]),
      hp (σ + n) (by simp [abs_of_pos (lt_of_lt_of_le one_pos hn)])]
  refine hmain.trans ?_
  have e1 : 2 * (C / η * (l / 2 * (L / (2 * Real.pi)))) ≤ M / 16 := by
    have e : 2 * (C / η * (l / 2 * (L / (2 * Real.pi)))) =
        M * (L / (L + 1)) / (8 * Real.pi) := by rw [hl]; field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : L / (L + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith [Real.pi_gt_three]
  have e2 : 2 * (C / η * (f₁ * M / (2 * l))) = 4 * (L + 1) * (C / η) ^ 2 * f₁ := by
    rw [hl]; field_simp
  rw [show 2 * N = 96 * C * Real.sqrt η * (L * M + f₂) +
    (2 * (C / η * (l / 2 * (L / (2 * Real.pi)))) + 2 * (C / η * (f₁ * M / (2 * l))) +
      2 * (C / η) * f₁) by simp only [N]; ring, e2]
  linarith

end CylinderBoundData

/-- **The bound on the cylinder**, with a constant depending on the bounds of `a` alone. -/
theorem exists_cylinder_bound (L : ℝ) {B c : ℝ} (hB : 0 < B) (hc : 0 < c) : ∃ K : ℝ,
    0 ≤ K ∧ ∀ {R f₁ f₂ M : ℝ} {u : ℝ → ℝ → ℂ} {a : ℝ → ℝ → ℝ},
      CylinderBoundData L B c R f₁ f₂ M u a → ∀ s t, ‖u s t‖ ≤ K * (f₁ + f₂) := by
  set C := Real.exp (2 * Real.pi)
  have hC : 0 < C := Real.exp_pos _
  set η := min 1 ((1 / (384 * C * (|L| + 1))) ^ 2)
  have hη : 0 < η := lt_min one_pos (by positivity)
  set K₁ := 4 * B + 4 * (2 * |L| / c + 2) + 9 + (4 * (|L| + 1) * (C / η) ^ 2 + 2 * (C / η))
  refine ⟨2 * (K₁ + 1), by positivity, @fun R f₁ f₂ M u a H => ?_⟩
  obtain ⟨φ, -, hφ', hφ1, hφu⟩ := H.exists_source
  have hf : 0 ≤ f₁ := le_trans (by simp) (hφ1 0 0 le_rfl)
  have hf' : 0 ≤ f₂ := ((norm_nonneg _).trans (hφu 0 0)).trans (hφ' 0)
  have hL : 0 ≤ L := (H.coef_nonneg 0 0).trans (H.coef_le 0 0)
  have hLe : |L| = L := abs_of_nonneg hL
  have hK₁ : 0 ≤ K₁ := by positivity
  set Mₛ := sSup (range fun q : ℝ × ℝ => ‖u q.1 q.2‖)
  have hbdd : BddAbove (range fun q : ℝ × ℝ => ‖u q.1 q.2‖) :=
    ⟨M, by rintro _ ⟨q, rfl⟩; exact H.norm_le q.1 q.2⟩
  have hle : ∀ s t, ‖u s t‖ ≤ Mₛ := fun s t => le_csSup hbdd ⟨(s, t), rfl⟩
  rcases le_or_gt Mₛ 0 with h0 | h0
  · exact fun s t => ((hle s t).trans h0).trans (by positivity)
  suffices ∀ s t, ‖u s t‖ ≤ (K₁ + 1) * (f₁ + f₂) + Mₛ / 2 by
    have h : Mₛ ≤ (K₁ + 1) * (f₁ + f₂) + Mₛ / 2 := csSup_le (range_nonempty _) (by
      rintro x ⟨q, rfl⟩
      exact this q.1 q.2)
    exact fun s t => (hle s t).trans (by linarith)
  intro s τ
  have H' : CylinderBoundData L B c R f₁ f₂ Mₛ u a :=
    ⟨H.smooth, H.continuous_coef, H.coef_nonneg, H.coef_le, H.mass_le, H.le_coef, H.exists_source,
      H.tendsto_bot, H.tendsto_top, hle⟩
  have h1 := (H'.translate τ).norm_mode_zero_le hB hc h0 s
  have h2 := (H'.translate τ).norm_sub_mode_le_data hη (min_le_left _ _) h0 s
  simp only [zero_add] at h2
  have h3 : 96 * C * Real.sqrt η ≤ 1 / (4 * (L + 1)) := by
    have : Real.sqrt η ≤ 1 / (384 * C * (L + 1)) := by
      rw [Real.sqrt_le_left (by positivity), ← hLe]
      exact min_le_right _ _
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    field_simp
    ring
  have h4 : 96 * C * Real.sqrt η * (L * Mₛ + f₂) ≤ Mₛ / 4 + f₂ := by
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h5 : ‖u s τ‖ ≤ ‖u s τ - mode (fun s t => u s (t + τ)) 0 s‖ +
      ‖mode (fun s t => u s (t + τ)) 0 s‖ := norm_le_norm_sub_add _ _
  simp only [K₁, hLe]
  have h6 : 0 ≤ (4 * B + 4 * (2 * L / c + 2) + 9 +
      (4 * (L + 1) * (C / η) ^ 2 + 2 * (C / η))) * f₂ := by positivity
  nlinarith

end FarFloer.Taubes
