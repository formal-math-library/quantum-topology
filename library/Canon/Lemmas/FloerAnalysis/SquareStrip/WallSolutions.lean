/-
Approximate solutions of equations behind high walls.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.BarrierCutoff
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Equations behind high walls

A wall is a large real multiple of the conjugation in an equation of Cauchy-Riemann type on the
plane. If it is high on a vertical strip, then the equation has approximate solutions in the strip.
They are small, and cutting them off at the two edges of the strip leaves over two terms that are
zero away from the edges.

## Main result

* `FloerAnalysis.exists_wall_solution`: the approximate solutions.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FloerAnalysis

open SeibergWitten.DiscSurface

/-- A test function is orthogonal to its derivatives for the complex bilinear pairing. -/
private theorem integral_mul_fderiv_eq_zero {w : ℂ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (e : ℂ) :
    Integrable (fun z => w z * fderiv ℝ w z e) ∧ ∫ z, w z * fderiv ℝ w z e = 0 := by
  have hd : Continuous fun z => fderiv ℝ w z e :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Integrable fun z => w z * fderiv ℝ w z e :=
    (hw.continuous.mul hd).integrable_of_hasCompactSupport hc.mul_right
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := w) (g := w)
    (v := e) (h1.congr (.of_forall fun z => mul_comm _ _)) h1
    ((hw.continuous.mul hw.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun z _ => hw.differentiable (by simp) z) fun z _ => hw.differentiable (by simp) z
  simp only [mul_comm (fderiv ℝ w _ e)] at h2
  exact ⟨h1, self_eq_neg.1 h2⟩

variable {r x₀ x₁ σ : ℝ} {m : ℝ → ℝ} {A B Q : ℂ → ℂ →L[ℝ] ℂ}

/-- The coefficients of an operator with a smooth wall. -/
private theorem exists_coefficients (hm : ContDiff ℝ ∞ m) : ∃ A B Q : ℂ → ℂ →L[ℝ] ℂ,
    (∀ z b, A z b = -(I * b) ∧ B z b = b ∧ Q z b = I * (m z.re * conj b)) ∧ ContDiff ℝ ∞ A ∧
      ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ Q ∧ ∀ z, ‖A z‖ ≤ 1 ∧ ‖B z‖ ≤ 1 :=
  ⟨fun _ => -ContinuousLinearMap.mul ℝ ℂ I, fun _ => .id ℝ ℂ, fun z =>
    m z.re • (ContinuousLinearMap.mul ℝ ℂ I).comp (conjCLE : ℂ →L[ℝ] ℂ),
    fun z b => by simp [mul_left_comm], contDiff_const, contDiff_const,
    (hm.comp reCLM.contDiff).smul contDiff_const, fun z => by simp⟩

/-- The adjoint of an operator with a wall. -/
private theorem planeAdjoint_eq
    (hA : ∀ z b, A z b = -(I * b) ∧ B z b = b ∧ Q z b = I * (m z.re * conj b)) {w : ℂ → ℂ} {z : ℂ}
    (hw : DifferentiableAt ℝ w z) : planeAdjoint A B Q w z =
      I * (m z.re * conj (w z)) - I * fderiv ℝ w z 1 - fderiv ℝ w z I := by
  have h1 (x : ℂ) : (A x).adjoint (w x) = I * w x := by
    refine ext_inner_right ℝ fun b => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, (hA x b).1, Complex.inner, Complex.inner]
    simp
    ring
  have h2 (x : ℂ) : (B x).adjoint (w x) = w x := by
    refine ext_inner_right ℝ fun b => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, (hA x b).2.1]
  have h3 : (Q z).adjoint (w z) = I * (m z.re * conj (w z)) := by
    refine ext_inner_right ℝ fun b => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, (hA z b).2.2, Complex.inner, Complex.inner]
    simp
    ring
  simp only [planeAdjoint, h1, h2, h3, fderiv_const_mul hw]
  simp

/-- Behind a wall test functions are bounded by their images under the adjoint. -/
private theorem integral_norm_sq_le (hr : 0 < r) (hσ : σ = 1 ∨ σ = -1) (hm : Continuous m)
    (hm₁ : ∀ s ∈ Ioo x₀ x₁, r⁻¹ ≤ σ * m s)
    (hA : ∀ z b, A z b = -(I * b) ∧ B z b = b ∧ Q z b = I * (m z.re * conj b)) {w : ℂ → ℂ}
    (hw : IsPlaneTest (re ⁻¹' Ioo x₀ x₁) w) :
    ∫ z, ‖w z‖ ^ 2 ≤ r ^ 2 * ∫ z, ‖planeAdjoint A B Q w z‖ ^ 2 := by
  have hd (e : ℂ) : Continuous fun z => fderiv ℝ w z e :=
    (hw.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have h0 : Continuous w := hw.contDiff.continuous
  simp only [planeAdjoint_eq hA (hw.contDiff.differentiable (by simp) _)]
  obtain ⟨h1, h1'⟩ := integral_mul_fderiv_eq_zero hw.contDiff hw.hasCompactSupport 1
  obtain ⟨h2, h2'⟩ := integral_mul_fderiv_eq_zero hw.contDiff hw.hasCompactSupport I
  have h3 := h1.sub (h2.const_mul I)
  have h4 : ∫ z, (w z * fderiv ℝ w z 1 - I * (w z * fderiv ℝ w z I)).re = 0 := by
    have h4 := reCLM.integral_comp_comm h3
    simp only [Pi.sub_apply, reCLM_apply] at h4
    rw [h4, integral_sub h1 (h2.const_mul I), integral_const_mul, h1', h2', mul_zero, sub_zero,
      zero_re]
  have h5 : Integrable fun z =>
      ‖I * (m z.re * conj (w z)) - I * fderiv ℝ w z 1 - fderiv ℝ w z I‖ ^ 2 :=
    integrable_norm_sq (by fun_prop) (HasCompactSupport.intro hw.hasCompactSupport.isCompact
      fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz])
  have h6 := integral_mono (integrable_norm_sq h0 hw.hasCompactSupport)
    ((h5.const_mul (r ^ 2)).add ((reCLM.integrable_comp h3).const_mul (2 * r * σ))) fun z => ?_
  · rw [integral_add' (h5.const_mul _) ((reCLM.integrable_comp h3).const_mul _),
      integral_const_mul, integral_const_mul] at h6
    simpa only [Pi.sub_apply, reCLM_apply, h4, mul_zero, add_zero] using h6
  · simp only [Pi.add_apply, Pi.sub_apply, reCLM_apply]
    by_cases hz : w z = 0
    · simp [hz]
      positivity
    have h7 := hm₁ _ (hw.tsupport_subset (subset_tsupport _ hz))
    rw [inv_le_iff_one_le_mul₀' hr] at h7
    have h8 := mul_nonneg (sub_nonneg.2 h7) (normSq_nonneg (w z))
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply] at h8 ⊢
    simp
    generalize fderiv ℝ w z 1 = p at *
    generalize fderiv ℝ w z I = q at *
    have h9 := add_nonneg (sq_nonneg (r * (m z.re * (w z).im + p.im - q.re) - σ * (w z).im))
      (sq_nonneg (r * (m z.re * (w z).re - p.re - q.im) - σ * (w z).re))
    have h10 : σ ^ 2 = 1 := sq_eq_one_iff.2 hσ
    nlinarith

/-- **Cut-offs** of an interval. The derivative is the sum of two terms near the ends. -/
private theorem exists_cutoff : ∃ C : ℝ, 0 ≤ C ∧ ∀ {r x₀ x₁ : ℝ}, 0 < r → ∃ χ ρ₀ ρ₁ : ℝ → ℝ,
    ContDiff ℝ ∞ χ ∧ (∀ s, χ s ∈ Icc 0 1) ∧ (∀ s ∈ Icc (x₀ + r) (x₁ - r), χ s = 1) ∧
      (∀ s ∉ Icc (x₀ + r / 2) (x₁ - r / 2), χ s = 0) ∧ (∀ s, deriv χ s = -(ρ₀ s + ρ₁ s)) ∧
        (ContDiff ℝ ∞ ρ₀ ∧ (∀ s, |ρ₀ s| ≤ C / r) ∧ ∀ s, ρ₀ s ≠ 0 → s ∈ Ioo x₀ (x₀ + r)) ∧
          ContDiff ℝ ∞ ρ₁ ∧ (∀ s, |ρ₁ s| ≤ C / r) ∧ ∀ s, ρ₁ s ≠ 0 → s ∈ Ioo (x₁ - r) x₁ := by
  obtain ⟨c, hc, hstep⟩ := exists_smoothStep
  refine ⟨2 * c, by positivity, fun {r x₀ x₁} hr => ?_⟩
  obtain ⟨χ₁, hχ₁, hχ₁01, hχ₁1, hχ₁0, hχ₁c, hχ₁d⟩ := hstep (x₀ + r) (half_pos hr)
  obtain ⟨χ₂, hχ₂, hχ₂01, hχ₂1, hχ₂0, hχ₂c, hχ₂d⟩ := hstep (r - x₁) (half_pos hr)
  have hd₁ (s : ℝ) (hs : deriv χ₁ s ≠ 0) : s ∈ Ioo x₀ (x₀ + r) := by
    refine ⟨not_le.1 fun h => hs (IsLocalMin.deriv_eq_zero (.of_forall fun y => ?_)),
      not_le.1 fun h => hs (hχ₁d s h)⟩
    exact (hχ₁0 s (by linarith)).trans_le (hχ₁01 y).1
  have hd₂ (s : ℝ) (hs : deriv χ₂ (-s) ≠ 0) : s ∈ Ioo (x₁ - r) x₁ := by
    refine ⟨not_le.1 fun h => hs (hχ₂d _ (by linarith)), not_le.1 fun h => hs
      (IsLocalMin.deriv_eq_zero (.of_forall fun y => ?_))⟩
    exact (hχ₂0 _ (by linarith)).trans_le (hχ₂01 y).1
  have hc {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (deriv χ) :=
    (contDiff_infty_iff_deriv.1 hχ).2
  have he : c / (r / 2) = 2 * c / r := by field_simp
  refine ⟨fun s => χ₁ s * χ₂ (-s), fun s => -(deriv χ₁ s * χ₂ (-s)),
    fun s => χ₁ s * deriv χ₂ (-s), hχ₁.mul (hχ₂.comp contDiff_neg), fun s =>
      ⟨mul_nonneg (hχ₁01 s).1 (hχ₂01 _).1, mul_le_one₀ (hχ₁01 s).2 (hχ₂01 _).1 (hχ₂01 _).2⟩,
    fun s hs => ?_, fun s hs => ?_, fun s => ?_, ⟨((hc hχ₁).mul (hχ₂.comp contDiff_neg)).neg,
      fun s => ?_, fun s hs => hd₁ s fun h => ?_⟩, hχ₁.mul ((hc hχ₂).comp contDiff_neg),
    fun s => ?_, fun s hs => hd₂ s fun h => ?_⟩
  · beta_reduce
    rw [hχ₁1 s hs.1, hχ₂1 _ (by linarith [hs.2]), one_mul]
  · by_cases h : x₀ + r / 2 ≤ s
    · have h1 := hχ₂0 (-s) (by linarith [not_le.1 fun h' => hs ⟨h, h'⟩])
      simp [h1]
    · have h1 := hχ₁0 s (by linarith)
      simp [h1]
  · have h1 := (hχ₁.differentiable (by simp) s).hasDerivAt.fun_mul
      ((hχ₂.differentiable (by simp) (-s)).hasDerivAt.comp s (hasDerivAt_neg s))
    exact h1.deriv.trans (by simp [add_comm])
  · rw [abs_neg, abs_mul, abs_of_nonneg (hχ₂01 _).1, ← he]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hχ₂01 _).2).trans (hχ₁c s)
  · exact hs (by simp [h])
  · rw [abs_mul, abs_of_nonneg (hχ₁01 _).1, ← he]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₁01 _).2).trans (hχ₂c _)
  · exact hs (by simp [h])

/-- What a cut-off leaves over. -/
private theorem contDiff_smul_I_mul {ρ : ℝ → ℝ} {M : ℝ} {S : Set ℝ}
    (hρ : ContDiff ℝ ∞ ρ ∧ (∀ s, |ρ s| ≤ M) ∧ ∀ s, ρ s ≠ 0 → s ∈ S) {g : ℂ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    (ContDiff ℝ ∞ (fun z => ρ z.re • (I * g z)) ∧
      HasCompactSupport (fun z => ρ z.re • (I * g z)) ∧ ∀ z, ρ z.re • (I * g z) ≠ 0 → z.re ∈ S) ∧
        ∫ z, ‖ρ z.re • (I * g z)‖ ^ 2 ≤ M ^ 2 * ∫ z, ‖g z‖ ^ 2 := by
  refine ⟨⟨(hρ.1.comp reCLM.contDiff).smul (contDiff_const.mul hg),
    hgc.mono fun z hz h => hz ?_, fun z hz => hρ.2.2 _ fun h => hz ?_⟩, ?_⟩
  · simp [h]
  · simp [h]
  · rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
      ((integrable_norm_sq hg.continuous hgc).const_mul _) (.of_forall fun z => ?_)
    beta_reduce
    rw [norm_smul, norm_mul, norm_I, one_mul, mul_pow]
    gcongr
    exact hρ.2.1 _

/-- **Equations behind high walls** have approximate solutions. These are small, and they are zero
off the part of the plane where the wall is high. -/
theorem exists_wall_solution : ∃ C : ℝ, 0 < C ∧
    ∀ {r x₀ x₁ σ : ℝ} {m : ℝ → ℝ} {f : ℂ → ℂ}, 0 < r → σ = 1 ∨ σ = -1 →
      ContinuousOn m (Icc x₀ x₁) → (∀ s ∈ Icc x₀ x₁, r⁻¹ ≤ σ * m s) → Continuous f →
      HasCompactSupport f → (∀ z, f z ≠ 0 → z.re ∈ Icc (x₀ + r) (x₁ - r)) → ∀ ε > 0,
      ∃ a h₀ h₁ : ℂ → ℂ, (ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ re ⁻¹' Ioo x₀ x₁) ∧
        (ContDiff ℝ ∞ h₀ ∧ HasCompactSupport h₀ ∧ ∀ z, h₀ z ≠ 0 → z.re ∈ Ioo x₀ (x₀ + r)) ∧
        (ContDiff ℝ ∞ h₁ ∧ HasCompactSupport h₁ ∧ ∀ z, h₁ z ≠ 0 → z.re ∈ Ioo (x₁ - r) x₁) ∧
        ∫ z, ‖a z‖ ^ 2 ≤ C * r ^ 2 * ∫ z, ‖f z‖ ^ 2 ∧ ∫ z, ‖h₀ z‖ ^ 2 ≤ C * ∫ z, ‖f z‖ ^ 2 ∧
        ∫ z, ‖h₁ z‖ ^ 2 ≤ C * ∫ z, ‖f z‖ ^ 2 ∧
        ∫ z, ‖fderiv ℝ a z I - I * fderiv ℝ a z 1 + I * (m z.re * conj (a z)) -
          (f z + h₀ z + h₁ z)‖ ^ 2 ≤ ε := by
  obtain ⟨c, hc, hcut⟩ := exists_cutoff
  refine ⟨4 + 4 * c ^ 2, by positivity, fun {r x₀ x₁ σ m f} hr hσ hm hm₁ hf hfc hfs ε hε => ?_⟩
  set N := ∫ z, ‖f z‖ ^ 2
  have hN : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  -- a smooth wall
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ (2 * r)⁻¹ ∧
      η ^ 2 * ((2 * r) ^ 2 * N) ≤ ε / 9 := by
    obtain ⟨η, hη, hηε⟩ := exists_pos_mul_lt (show 0 < ε / 9 by positivity) (2 * r * N)
    refine ⟨min (2 * r)⁻¹ η, lt_min (by positivity) hη, min_le_left _ _, le_trans ?_ hηε.le⟩
    have h1 : 2 * r * min (2 * r)⁻¹ η ≤ 1 := by
      rw [← le_inv_mul_iff₀ (by positivity), mul_one]
      exact min_le_left _ _
    have h2 : 2 * r * N * min (2 * r)⁻¹ η ≤ 2 * r * N * η :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have h3 := mul_le_mul h1 h2 (by positivity) zero_le_one
    linarith
  obtain ⟨q, hq, hqm⟩ : ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ ∀ s ∈ Ioo x₀ x₁, |q s - m s| < η := by
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn x₀ x₁ m hm η hη
    exact ⟨_, p.contDiff_aeval _, fun s hs => hp s (Ioo_subset_Icc_self hs)⟩
  have hq₁ (s : ℝ) (hs : s ∈ Ioo x₀ x₁) : (2 * r)⁻¹ ≤ σ * q s := by
    have h1 := hm₁ s (Ioo_subset_Icc_self hs)
    have h2 := abs_lt.1 (hqm s hs)
    have h3 : r⁻¹ = (2 * r)⁻¹ + (2 * r)⁻¹ := by
      field_simp
      norm_num
    rcases hσ with rfl | rfl
    · linarith
    · linarith
  -- a smooth function
  have hU : IsOpen (re ⁻¹' Ioo x₀ x₁) := isOpen_Ioo.preimage continuous_re
  have hfU : tsupport f ⊆ re ⁻¹' Ioo x₀ x₁ := (closure_minimal (fun z hz => hfs z hz)
    (isClosed_Icc.preimage continuous_re)).trans fun z hz =>
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨k, hk, hkc, hkU, hkN, hkf, -⟩ := DiracSystem.exists_contDiff_of_weak_image
    (μ := volume) (ι := Empty) (v := Empty.elim) (a := fun i _ => (i.elim : ℂ →L[ℝ] ℂ)) (w := f)
    (f := fun _ => 0) hfc hU hfU (fun i => i.elim) (hf.memLp_of_hasCompactSupport hfc)
    (fun z hz => image_eq_zero_of_notMem_tsupport hz) MemLp.zero' (fun ψ _ _ => by simp)
    (show 0 < ε / 9 by positivity)
  -- a solution
  obtain ⟨A, B, Q, hA, hAc, hBc, hQc, hAB⟩ := exists_coefficients hq
  have hX : IsClosed (re ⁻¹' Icc (x₀ + r / 2) (x₁ - r / 2)) := isClosed_Icc.preimage continuous_re
  obtain ⟨g, hg, hgk, hgX⟩ := exists_integral_planeOperator_sub_le_of_isClosed hU hAc.contDiffOn
    hBc.contDiffOn hQc.contDiffOn (sq_nonneg (2 * r)) (fun w hw => integral_norm_sq_le
      (by positivity) hσ hq.continuous hq₁ hA hw) ⟨hk, hkc, hkU⟩ hX
    (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩) (fun z _ => hAB z)
    (show 0 < ε / 9 by positivity)
  have hgN := hgk.trans (mul_le_mul_of_nonneg_left hkN (sq_nonneg (2 * r)))
  -- the cut-off
  obtain ⟨χ, ρ₀, ρ₁, hχ, hχ01, hχ1, hχ0, hχd, hρ₀, hρ₁⟩ := hcut (x₀ := x₀) (x₁ := x₁) hr
  have hψ : ContDiff ℝ ∞ fun z : ℂ => χ z.re := hχ.comp reCLM.contDiff
  have ha := hg.smul hψ
  obtain ⟨h₀, h₀N⟩ := contDiff_smul_I_mul hρ₀ hg.contDiff hg.hasCompactSupport
  obtain ⟨h₁, h₁N⟩ := contDiff_smul_I_mul hρ₁ hg.contDiff hg.hasCompactSupport
  have hcN : (c / r) ^ 2 * ∫ z, ‖g z‖ ^ 2 ≤ (4 + 4 * c ^ 2) * N := by
    refine (mul_le_mul_of_nonneg_left hgN (sq_nonneg _)).trans ?_
    have h1 : (c / r) ^ 2 * ((2 * r) ^ 2 * N) = 4 * c ^ 2 * N := by
      field_simp
      ring
    rw [h1]
    linarith
  have hχle (z b : ℂ) : ‖χ z.re • b‖ ^ 2 ≤ ‖b‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (hχ01 _).1]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ01 _).1 (hχ01 _).2)
  have hg2 := integrable_norm_sq hg.contDiff.continuous hg.hasCompactSupport
  refine ⟨fun z => χ z.re • g z, fun z => ρ₀ z.re • (I * g z), fun z => ρ₁ z.re • (I * g z),
    ⟨ha.contDiff, ha.hasCompactSupport, ha.tsupport_subset⟩, h₀, h₁, ?_, h₀N.trans hcN,
    h₁N.trans hcN, ?_⟩
  · refine (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) hg2
      (.of_forall fun z => hχle z _)).trans (hgN.trans ?_)
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg c) (sq_nonneg r)) hN]
  obtain ⟨hD, hDc⟩ := hg.continuous_planeOperator hU hAc.continuous.continuousOn
    hBc.continuous.continuousOn hQc.continuous.continuousOn
  have h1 := (integrable_norm_sq (hD.sub hk.continuous) (hDc.sub hkc)).indicator hX.measurableSet
  have h2 := integrable_norm_sq (hk.continuous.sub hf) (hkc.sub hfc)
  refine (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
    (((h1.add h2).add (hg2.const_mul (η ^ 2))).const_mul 3) (.of_forall fun z => ?_)).trans ?_
  · have h3 : fderiv ℝ (fun z : ℂ => χ z.re) z = deriv χ z.re • reCLM :=
      ((hχ.differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z reCLM.hasFDerivAt).fderiv
    have h4 := planeOperator_smul (A := A) (B := B) (C := Q) (hψ.differentiable (by simp) z)
      (hg.contDiff.differentiable (by simp) z)
    rw [h3, (hA _ _).1, hχd, planeOperator, (hA _ _).1, (hA _ _).2.1, (hA _ _).2.2] at h4
    have h5 : χ z.re • f z = f z := by
      by_cases hz : f z = 0
      · rw [hz, smul_zero]
      · rw [hχ1 _ (hfs z hz), one_smul]
    have h6 : fderiv ℝ (fun z => χ z.re • g z) z I - I * fderiv ℝ (fun z => χ z.re • g z) z 1 +
        I * (m z.re * conj (χ z.re • g z)) -
          (f z + ρ₀ z.re • (I * g z) + ρ₁ z.re • (I * g z)) =
        χ z.re • (planeOperator A B Q g z - k z) + χ z.re • (k z - f z) +
          (m z.re - q z.re : ℝ) • (I * conj (χ z.re • g z)) := by
      simp at h4 h5 ⊢
      linear_combination h4 + h5
    have h7 : ‖χ z.re • (planeOperator A B Q g z - k z)‖ ^ 2 ≤
        (re ⁻¹' Icc (x₀ + r / 2) (x₁ - r / 2)).indicator
          (fun z => ‖(planeOperator A B Q g - k) z‖ ^ 2) z := by
      by_cases hz : z ∈ re ⁻¹' Icc (x₀ + r / 2) (x₁ - r / 2)
      · rw [indicator_of_mem hz]
        exact hχle z _
      · rw [indicator_of_notMem hz, hχ0 _ hz, zero_smul, norm_zero, zero_pow two_ne_zero]
    have h8 : ‖(m z.re - q z.re) • (I * conj (χ z.re • g z))‖ ^ 2 ≤ η ^ 2 * ‖g z‖ ^ 2 := by
      by_cases hz : g z = 0
      · simp [hz]
      · rw [norm_smul, mul_pow, norm_mul, norm_I, one_mul, RCLike.norm_conj, norm_sub_rev]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hqm _ (hg.tsupport_subset
          (subset_tsupport _ hz))).le 2) (hχle z _) (sq_nonneg _) (sq_nonneg _)
    have h9 := hχle z (k z - f z)
    beta_reduce
    rw [h6]
    refine (pow_le_pow_left₀ (norm_nonneg _) norm_add₃_le 2).trans ?_
    simp only [Pi.add_apply, Pi.sub_apply] at h7 ⊢
    have h10 (x y w : ℝ) : (x + y + w) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + w ^ 2) := by
      linarith [sq_nonneg (x - y), sq_nonneg (y - w), sq_nonneg (x - w)]
    exact (h10 _ _ _).trans (by linarith)
  · rw [integral_const_mul, integral_add' (h1.add h2) (hg2.const_mul _), integral_add' h1 h2,
      integral_const_mul, integral_indicator hX.measurableSet]
    have h3 := mul_le_mul_of_nonneg_left hgN (sq_nonneg η)
    simp only [Pi.sub_apply]
    linarith

end FloerAnalysis
