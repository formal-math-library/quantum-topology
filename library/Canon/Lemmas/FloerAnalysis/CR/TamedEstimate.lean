/-
The `Lᵖ` bound of a section by a tamed Cauchy-Riemann operator on the strip.
-/
import Canon.Lemmas.FloerAnalysis.CR.ModelEstimate
import Canon.Lemmas.FloerAnalysis.LP.Ehrling
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The `Lᵖ` bound for tamed operators

For `2 < p` the `Lᵖ` norm of a continuously differentiable section of compact support, with values
in two transverse isotropic subspaces on the edges, is at most an arbitrarily small multiple of
that of its differential plus a multiple of that of `∂ξ/∂s + J ∂ξ/∂t`: Ehrling's inequality on the
windows of length one, and the `L²` bound summed over the windows.

## Main result

* `FloerAnalysis.exists_integral_rpow_le_tamed`.
-/

open MeasureTheory Set Module
open scoped ENNReal NNReal

noncomputable section

namespace FloerAnalysis

/-- The `Lᵖ` norm of a continuous map of compact support on a window, as a power of an integral. -/
theorem eLpNorm_window_eq {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E} (hf : Continuous f)
    (hc : HasCompactSupport f) {p : ℝ} (hp : 0 < p) (S : Set (ℝ × ℝ)) :
    eLpNorm f (ENNReal.ofReal p) (volume.restrict S) =
      ENNReal.ofReal ((∫ x in S, ‖f x‖ ^ p) ^ p⁻¹) := by
  have h := ((hf.memLp_of_hasCompactSupport (μ := volume) (p := ENNReal.ofReal p) hc).restrict S)
    |>.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hp.le] at h

/-- A power of a sum is at most a multiple of the sum of the powers. -/
theorem add_rpow_le_two_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have ha' := Real.rpow_nonneg ha p
  have hb' := Real.rpow_nonneg hb p
  rcases le_total a b with h | h
  · calc (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2 ^ p * b ^ p := Real.mul_rpow zero_le_two hb
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha') (by positivity)
  · calc (a + b) ^ p ≤ (2 * a) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2 ^ p * a ^ p := Real.mul_rpow zero_le_two ha
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb') (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ω : E →L[ℝ] E →L[ℝ] ℝ} {F₀ F₁ : Submodule ℝ E} {J : ℝ × ℝ → E →L[ℝ] E} {M c : ℝ}

/-- **The `Lᵖ` bound.** With boundary values in two transverse isotropic subspaces and a taming
field `J`, the integral of `‖ξ‖ ^ p` is at most a small multiple of that of the differential plus a
multiple of that of `∂ξ/∂s + J ∂ξ/∂t`. -/
theorem exists_integral_rpow_le_tamed (hω : ∀ v w, ω v w = -ω w v)
    (h₀ : ∀ v ∈ F₀, ∀ w ∈ F₀, ω v w = 0) (h₁ : ∀ v ∈ F₁, ∀ w ∈ F₁, ω v w = 0) (hF : F₀ ⊓ F₁ = ⊥)
    (hJ : Continuous J) (hM : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖J x‖ ≤ M) (hc : 0 < c)
    (htame : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J x v)) {p : ℝ} (hp : 2 < p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ ξ : ℝ × ℝ → E, ContDiff ℝ 1 ξ → HasCompactSupport ξ → (∀ t, ξ (0, t) ∈ F₀) →
      (∀ t, ξ (1, t) ∈ F₁) →
      ∫ x in Icc (0 : ℝ) 1 ×ˢ univ, ‖ξ x‖ ^ p ≤
        ε * (∫ x in Icc (0 : ℝ) 1 ×ˢ univ, ‖fderiv ℝ ξ x‖ ^ p) +
          C * ∫ x in Icc (0 : ℝ) 1 ×ˢ univ,
            ‖fderiv ℝ ξ x (1, 0) + J x (fderiv ℝ ξ x (0, 1))‖ ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₂, hC₂, hsum⟩ :=
    exists_sum_window_rpow_le_tamed hω h₀ h₁ hF hJ hM hc htame (q := p / 2) (by linarith)
  set η : ℝ := (ε / 2 ^ p) ^ p⁻¹
  have hη : 0 < η := by positivity
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨K, hK⟩ := exists_eLpNorm_le_ehrling (E := ℝ × ℝ) (V := E) (μ := volume) (R := 1)
    (p := ENNReal.ofReal p) (m := 1)
    (by simpa using (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp)
    ENNReal.ofReal_ne_top (by simpa [ENNReal.toReal_ofReal hp0.le] using hp) one_ne_zero
    (ε := η.toNNReal) (Real.toNNReal_pos.2 hη)
  refine ⟨2 ^ p * (K : ℝ) ^ p * C₂, by positivity, fun ξ hξ hξc hb₀ hb₁ => ?_⟩
  have hd : Continuous (fderiv ℝ ξ) := hξ.continuous_fderiv one_ne_zero
  have hdc : HasCompactSupport (fderiv ℝ ξ) := hξc.fderiv ℝ
  obtain ⟨R, hR0, hR⟩ := exists_band_of_hasCompactSupport hξc
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hzero : ∀ x : ℝ × ℝ, (N : ℝ) ≤ |x.2| → ξ x = 0 ∧ fderiv ℝ ξ x = 0 := fun x hx => by
    have hev : ξ =ᶠ[nhds x] fun _ => 0 :=
      Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_snd.abs).mem_nhds
        (hN.trans_le hx)) fun y hy => hR y hy.le
    exact ⟨hR x (hN.le.trans hx), by rw [hev.fderiv_eq, fderiv_fun_const]; rfl⟩
  set W : ℤ → Set (ℝ × ℝ) := fun j => Icc (0 : ℝ) 1 ×ˢ Ico (j : ℝ) (j + 1)
  have hwin : ∀ j : ℤ, ∫ x in W j, ‖ξ x‖ ^ p ≤ ε * (∫ x in W j, ‖fderiv ℝ ξ x‖ ^ p) +
      2 ^ p * (K : ℝ) ^ p * (∫ x in W j, ‖ξ x‖ ^ 2) ^ (p / 2) := fun j => by
    have h := hK (W j) ((convex_Icc _ _).prod (convex_Ico _ _))
      (measurableSet_Icc.prod measurableSet_Ico) (fun x hx y hy => by
        rw [Prod.norm_def]
        simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
        exact max_le (abs_le.2 ⟨by linarith [hx.1.2, hy.1.1], by linarith [hx.1.1, hy.1.2]⟩)
          (abs_le.2 ⟨by linarith [hx.2.2, hy.2.1], by linarith [hx.2.1, hy.2.2]⟩))
      (volume_window _) ξ (fderiv ℝ ξ)
      (fun z _ => ((hξ.differentiable one_ne_zero) z).hasFDerivAt.hasFDerivWithinAt)
      hd.continuousOn
      (by rw [eLpNorm_window_eq hξ.continuous hξc hp0]; exact ENNReal.ofReal_ne_top)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, eLpNorm_window_eq hξ.continuous hξc hp0,
      eLpNorm_window_eq hd hdc hp0, eLpNorm_window_eq hξ.continuous hξc two_pos,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal η hη.le,
      ← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_mul K.coe_nonneg,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    simp only [Real.rpow_two] at h
    have hA : 0 ≤ ∫ x in W j, ‖fderiv ℝ ξ x‖ ^ p := integral_nonneg fun x => by positivity
    have hB : 0 ≤ ∫ x in W j, ‖ξ x‖ ^ p := integral_nonneg fun x => by positivity
    have hE : 0 ≤ ∫ x in W j, ‖ξ x‖ ^ 2 := integral_nonneg fun x => by positivity
    have h2 := (Real.rpow_le_rpow (by positivity) h hp0.le).trans
      (add_rpow_le_two_rpow (by positivity) (by positivity) hp0.le)
    rw [Real.rpow_inv_rpow hB hp0.ne', Real.mul_rpow hη.le (by positivity),
      Real.rpow_inv_rpow hA hp0.ne', Real.mul_rpow K.coe_nonneg (by positivity),
      ← Real.rpow_mul hE, show (2 : ℝ)⁻¹ * p = p / 2 by ring,
      Real.rpow_inv_rpow (by positivity) hp0.ne'] at h2
    refine h2.trans (le_of_eq ?_)
    field_simp
  have hint : ∀ {G : Type _} [NormedAddCommGroup G] {f : ℝ × ℝ → G}, Continuous f →
      HasCompactSupport f → IntegrableOn (fun x => ‖f x‖ ^ p) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun hf hfc => ((hf.norm.rpow_const fun _ => Or.inr hp0.le).integrable_of_hasCompactSupport
      (hfc.comp_left (g := fun z => ‖z‖ ^ p) (by simp [Real.zero_rpow hp0.ne']))).integrableOn
  rw [← sum_setIntegral_window_eq N (hint hξ.continuous hξc) fun x hx => by
      simp [(hzero x hx).1, Real.zero_rpow hp0.ne'],
    ← sum_setIntegral_window_eq N (hint hd hdc) fun x hx => by
      simp [(hzero x hx).2, Real.zero_rpow hp0.ne']]
  refine (Finset.sum_le_sum fun j _ => hwin j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add le_rfl ?_
  rw [mul_assoc _ C₂]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := hsum ξ hξ hξc hb₀ hb₁ N fun x hx => (hzero x hx).1
  rwa [show 2 * (p / 2) = p by ring] at h

end FloerAnalysis
