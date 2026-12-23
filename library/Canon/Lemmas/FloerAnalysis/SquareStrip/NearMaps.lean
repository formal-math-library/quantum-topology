/-
Functions on the plane, composed with maps that are near each other.
-/
import Canon.Lemmas.Analysis.DiracSystem.Mollify
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Functions on the plane, composed with near maps

A function on the plane with a derivative in square mean need not be bounded, so its values at two
near points may be far from each other. But it is near in square mean to a function that changes
slowly. So if linear maps turn functions of the points `h p` and of the points `h' p` into square
integrable functions of `p`, and are near each other, then the two functions are near in square
mean, if the maps `h` and `h'` are.

## Main results

* `FloerAnalysis.exists_lintegral_comp_sub_le`: the two functions are near each other.
-/

open DiracSystem MeasureTheory Metric Set
open scoped Convolution ENNReal NNReal

noncomputable section

namespace FloerAnalysis

/-- A bound in square mean, for integrals with values in `[0, ∞]`. -/
private theorem lintegral_enorm_sq_le {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E']
    {f : ℂ → E} {g : ℂ → E'} (hf : Continuous f ∧ HasCompactSupport f)
    (hg : Continuous g ∧ HasCompactSupport g) {c : ℝ≥0}
    (h : ∫ z, ‖f z‖ ^ 2 ≤ c * ∫ z, ‖g z‖ ^ 2) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 ≤ c * ∫⁻ z, ‖g z‖ₑ ^ 2 := by
  have h1 {u : ℂ → ℝ} (hu : Continuous u) (huc : HasCompactSupport u) :
      ∫⁻ z, ‖u z‖ₑ ^ 2 = ENNReal.ofReal (∫ z, u z ^ 2) := by
    have h2 : Continuous fun z => u z ^ 2 := hu.pow 2
    rw [ofReal_integral_eq_lintegral_ofReal (h2.integrable_of_hasCompactSupport
      (huc.comp_left (g := fun x => x ^ 2) (by simp))) (ae_of_all _ fun z => sq_nonneg _)]
    exact lintegral_congr fun z => by rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
      Real.enorm_eq_ofReal_abs]
  have h2 := h1 hf.1.norm hf.2.norm
  have h3 := h1 hg.1.norm hg.2.norm
  simp only [enorm_norm] at h2 h3
  rw [h2, h3, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h

/-- A function with a derivative in square mean is near to a continuous function that changes
slowly. -/
private theorem exists_slow (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {δ η : ℝ≥0} (hδ : 0 < δ) (hη : 0 < η) : ∃ τ > 0, ∀ a : ℂ → E, ContDiff ℝ 1 a →
      HasCompactSupport a → ∃ (b : ℂ → E) (β : ℂ → ℝ), (Continuous b ∧ HasCompactSupport b) ∧
        (Continuous β ∧ HasCompactSupport β) ∧ ∫⁻ z, ‖b z‖ₑ ^ 2 ≤ ∫⁻ z, ‖a z‖ₑ ^ 2 ∧
        ∫⁻ z, ‖a z - b z‖ₑ ^ 2 ≤ δ * ∫⁻ z, ‖fderiv ℝ a z‖ₑ ^ 2 ∧
        ∫⁻ z, ‖β z‖ₑ ^ 2 ≤ η * ∫⁻ z, ‖a z‖ₑ ^ 2 ∧
        ∀ z z', ‖z - z'‖ ≤ τ → ‖b z - b z'‖ ≤ β z' := by
  set r : ℝ := √δ
  have hr : 0 < r := Real.sqrt_pos.2 hδ
  set ρ : ℂ → ℝ := mollifier volume r
  have hρ : Continuous ρ := (contDiff_mollifier r).continuous
  have hρc : HasCompactSupport ρ := hasCompactSupport_mollifier hr
  let κ (z : ℂ) : ℝ := max 0 (r + 2 - ‖z‖)
  have hκ0 (z : ℂ) : 0 ≤ κ z := le_max_left _ _
  set J : ℝ := ∫ z, κ z
  have hJ : 0 ≤ J := integral_nonneg hκ0
  set ω : ℝ := √η / (J + 1)
  have hω : 0 < ω := div_pos (Real.sqrt_pos.2 hη) (by linarith)
  let k (z : ℂ) : ℝ := ω * κ z
  have hk : Continuous k := by fun_prop
  have hkc : HasCompactSupport k := .intro (isCompact_closedBall 0 (r + 2)) fun z hz => by
    simp only [mem_closedBall_zero_iff, not_le] at hz
    simp only [k, κ, max_eq_left (by linarith : r + 2 - ‖z‖ ≤ 0), mul_zero]
  obtain ⟨τ, hτ, hτω⟩ := Metric.uniformContinuous_iff.1
    (hρc.uniformContinuous_of_continuous hρ) ω hω
  -- the change of the mollifier
  have hρk (z z' : ℂ) (h : ‖z - z'‖ ≤ min (τ / 2) 1) : |ρ z - ρ z'| ≤ k z' := by
    obtain h1 | h1 := le_or_gt ‖z'‖ (r + 1)
    · have h2 : 1 ≤ κ z' := le_max_of_le_right (by linarith)
      refine (hτω ?_).le.trans (le_mul_of_one_le_right hω.le h2)
      rw [dist_eq_norm]
      linarith [h.trans (min_le_left _ _)]
    · have h2 : r ≤ ‖z‖ := by
        have h3 := norm_sub_norm_le z' z
        rw [norm_sub_rev] at h3
        linarith [h.trans (min_le_right _ _)]
      simp only [ρ, mollifier_eq_zero hr h2, mollifier_eq_zero hr (by linarith : r ≤ ‖z'‖),
        sub_self, abs_zero]
      exact mul_nonneg hω.le (hκ0 z')
  refine ⟨min (τ / 2) 1, by positivity, fun a ha hac => ?_⟩
  have hb := (contDiff_mollify (μ := volume) hr ha.continuous.locallyIntegrable).continuous
  have hbc : HasCompactSupport (mollify volume r a) := hρc.convolution _ hac
  have hβ : Continuous (k ⋆[ContinuousLinearMap.mul ℝ ℝ] fun z => ‖a z‖) :=
    hac.norm.continuous_convolution_right _ hk.locallyIntegrable ha.continuous.norm
  have hβc : HasCompactSupport (k ⋆[ContinuousLinearMap.mul ℝ ℝ] fun z => ‖a z‖) :=
    hkc.convolution _ hac.norm
  refine ⟨mollify volume r a, k ⋆[ContinuousLinearMap.mul ℝ ℝ] fun z => ‖a z‖, ⟨hb, hbc⟩,
    ⟨hβ, hβc⟩, ?_, lintegral_enorm_sq_le ⟨ha.continuous.sub hb, hac.sub hbc⟩
      ⟨ha.continuous_fderiv one_ne_zero, hac.fderiv ℝ⟩ ?_,
    lintegral_enorm_sq_le ⟨hβ, hβc⟩ ⟨ha.continuous, hac⟩ ?_, fun z z' h => ?_⟩
  · simpa using lintegral_enorm_sq_le (c := 1) ⟨hb, hbc⟩ ⟨ha.continuous, hac⟩
      (by simpa using (memLp_mollify hr (ha.continuous.memLp_of_hasCompactSupport hac)).2)
  · have h2 := integral_norm_sq_mollify_sub_le (μ := volume) hr ha hac
    simpa only [Pi.sub_apply, norm_sub_rev, r, Real.sq_sqrt δ.coe_nonneg] using h2
  · have h2 := (integral_norm_sq_le_of_kernel (μ := volume) hk hkc
      (fun z => mul_nonneg hω.le (hκ0 z)) (ha.continuous.memLp_of_hasCompactSupport hac).norm
      hβ.aestronglyMeasurable fun z => ?_).2
    · refine h2.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun z => sq_nonneg _))
      have h3 : ∫ z, k z = √η * (J / (J + 1)) :=
        (integral_const_mul ω κ).trans (by simp only [ω, J]; ring)
      rw [h3, mul_pow, Real.sq_sqrt η.coe_nonneg]
      refine mul_le_of_le_one_right η.coe_nonneg (pow_le_one₀ (by positivity) ?_)
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    · exact (Real.norm_of_nonneg (integral_nonneg fun t =>
        mul_nonneg (mul_nonneg hω.le (hκ0 t)) (norm_nonneg _))).le
  · have h1 (x : ℂ) : Integrable fun t => ρ (x - t) • a t :=
      ((hρ.comp (continuous_const.sub continuous_id)).smul
        ha.continuous).integrable_of_hasCompactSupport hac.smul_left
    have h2 : Integrable fun t => k (z' - t) * ‖a t‖ :=
      ((hk.comp (continuous_const.sub continuous_id)).mul
        ha.continuous.norm).integrable_of_hasCompactSupport hac.norm.mul_left
    rw [convolution_eq_swap, mollify, convolution_eq_swap, convolution_eq_swap]
    refine (congrArg norm (integral_sub (h1 z) (h1 z')).symm).trans_le
      (norm_integral_le_of_norm_le h2 (ae_of_all _ fun t => ?_))
    rw [← sub_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right (hρk _ _ (by rwa [sub_sub_sub_cancel_right])) (norm_nonneg _)

private theorem enorm_add_sq_le {F : Type*} [NormedAddCommGroup F] (x y : F) :
    ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  have h : ‖x + y‖₊ ^ 2 ≤ 2 * ‖x‖₊ ^ 2 + 2 * ‖y‖₊ ^ 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [norm_add_le x y, norm_nonneg (x + y), sq_nonneg (‖x‖ - ‖y‖)]
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h

/-- **Functions on the plane, composed with near maps.** The linear maps `M p` and `M' p` turn
functions of the points `h p` and `h' p` into functions that are bounded in square mean, and are
near each other. If the points are near each other, too, then so are the functions that belong to a
function `a` with a derivative in square mean. -/
theorem exists_lintegral_comp_sub_le (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (C : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ τ > 0, ∀ {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
      [NormedSpace ℝ F] {h h' : X → ℂ} {M M' : X → E →L[ℝ] F},
      (∀ b : ℂ → E, Continuous b → HasCompactSupport b →
        AEStronglyMeasurable (fun p => M p (b (h p))) μ ∧
        AEStronglyMeasurable (fun p => M' p (b (h p))) μ ∧
        AEStronglyMeasurable (fun p => M' p (b (h' p))) μ ∧
        ∫⁻ p, ‖M p (b (h p))‖ₑ ^ 2 ∂μ ≤ C * ∫⁻ z, ‖b z‖ₑ ^ 2 ∧
        ∫⁻ p, ‖M' p (b (h' p))‖ₑ ^ 2 ∂μ ≤ C * ∫⁻ z, ‖b z‖ₑ ^ 2 ∧
        ∫⁻ p, ‖(M p - M' p) (b (h p))‖ₑ ^ 2 ∂μ ≤ ε * ∫⁻ z, ‖b z‖ₑ ^ 2) →
      (∀ p, M' p ≠ 0 → ‖h p - h' p‖ ≤ τ) → ∀ a : ℂ → E, ContDiff ℝ 1 a → HasCompactSupport a →
        ∫⁻ p, ‖M p (a (h p)) - M' p (a (h' p))‖ₑ ^ 2 ∂μ ≤
          ε * (4 * (∫⁻ z, ‖a z‖ₑ ^ 2) + ∫⁻ z, ‖fderiv ℝ a z‖ₑ ^ 2) := by
  let n : ℕ := Module.finrank ℝ E
  set δ : ℝ≥0 := ε / (12 * (C + 1))
  set η : ℝ≥0 := ε / (4 * (n ^ 2 + 1) * (C + 1))
  obtain ⟨τ, hτ, H⟩ := exists_slow E (δ := δ) (η := η) (by positivity) (by positivity)
  refine ⟨τ, hτ, fun {X F _ μ _ _ h h' M M'} hM hh a ha hac => ?_⟩
  obtain ⟨b, β, ⟨hb, hbc⟩, ⟨hβ, hβc⟩, h1, h2, h3, h4⟩ := H a ha hac
  let e := stdOrthonormalBasis ℝ E
  obtain ⟨m1, m2, -, -, -, i1⟩ := hM b hb hbc
  obtain ⟨m3, -, m4, i3, i4, -⟩ := hM (fun z => a z - b z) (ha.continuous.sub hb) (hac.sub hbc)
  have hk (k : Fin n) := hM (fun z => β z • e k) (hβ.smul continuous_const) hβc.smul_right
  -- the change of the slow function
  have h5 (p : X) : ‖M' p (b (h p) - b (h' p))‖ₑ ^ 2 ≤ n * ∑ k, ‖M' p (β (h' p) • e k)‖ₑ ^ 2 := by
    obtain h5 | h5 := eq_or_ne (M' p) 0
    · simp [h5]
    have h6 := h4 _ _ (hh p h5)
    set v := b (h p) - b (h' p)
    have h7 : ‖M' p v‖ ≤ ∑ k, ‖M' p (β (h' p) • e k)‖ := by
      conv_lhs => rw [← e.sum_repr' v, map_sum]
      refine norm_sum_le_of_le _ fun k _ => ?_
      rw [map_smul, map_smul, norm_smul, norm_smul]
      refine mul_le_mul_of_nonneg_right (((norm_inner_le_norm _ _).trans_eq ?_).trans
        (h6.trans (le_abs_self _))) (norm_nonneg _)
      rw [e.norm_eq_one, one_mul]
    have h8 := (pow_le_pow_left₀ (norm_nonneg _) h7 2).trans sq_sum_le_card_mul_sum_sq
    rw [Finset.card_univ, Fintype.card_fin] at h8
    have h9 : ‖M' p v‖₊ ^ 2 ≤ n * ∑ k, ‖M' p (β (h' p) • e k)‖₊ ^ 2 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      exact h8
    simp only [enorm_eq_nnnorm]
    exact_mod_cast h9
  have h6 (p : X) : ‖M p (a (h p)) - M' p (a (h' p))‖ₑ ^ 2 ≤
      2 * ‖(M p - M' p) (b (h p))‖ₑ ^ 2 + (4 * ‖M p (a (h p) - b (h p))‖ₑ ^ 2 +
        (8 * ‖M' p (a (h' p) - b (h' p))‖ₑ ^ 2 + 8 * (n * ∑ k, ‖M' p (β (h' p) • e k)‖ₑ ^ 2))) := by
    have h7 : M p (a (h p)) - M' p (a (h' p)) = (M p - M' p) (b (h p)) +
        (M p (a (h p) - b (h p)) + (-M' p (a (h' p) - b (h' p)) + M' p (b (h p) - b (h' p)))) := by
      simp only [sub_apply, map_sub]
      abel
    have h8 := enorm_add_sq_le (-M' p (a (h' p) - b (h' p))) (M' p (b (h p) - b (h' p)))
    have h9 := enorm_add_sq_le (M p (a (h p) - b (h p)))
      (-M' p (a (h' p) - b (h' p)) + M' p (b (h p) - b (h' p)))
    rw [enorm_neg] at h8
    rw [h7]
    calc _ ≤ _ := enorm_add_sq_le _ _
      _ ≤ 2 * ‖(M p - M' p) (b (h p))‖ₑ ^ 2 + 2 * (2 * ‖M p (a (h p) - b (h p))‖ₑ ^ 2 +
          2 * (2 * ‖M' p (a (h' p) - b (h' p))‖ₑ ^ 2 +
            2 * (n * ∑ k, ‖M' p (β (h' p) • e k)‖ₑ ^ 2))) := by
        gcongr
        exact h9.trans (by gcongr; exact h8.trans (by gcongr; exact h5 p))
      _ = _ := by ring
  have m0 : AEStronglyMeasurable (fun p => (M p - M' p) (b (h p))) μ := m1.sub m2
  refine (lintegral_mono h6).trans ?_
  rw [lintegral_add_left' ((m0.enorm.pow_const 2).const_mul 2),
    lintegral_add_left' ((m3.enorm.pow_const 2).const_mul 4),
    lintegral_add_left' ((m4.enorm.pow_const 2).const_mul 8),
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n),
    lintegral_finsetSum' _ fun k _ => ((hk k).2.2.1.enorm.pow_const 2)]
  have h7 (k : Fin n) : ∫⁻ p, ‖M' p (β (h' p) • e k)‖ₑ ^ 2 ∂μ ≤ C * (η * ∫⁻ z, ‖a z‖ₑ ^ 2) := by
    refine (hk k).2.2.2.2.1.trans (mul_le_mul_right (le_of_eq_of_le ?_ h3) _)
    refine lintegral_congr fun z => ?_
    rw [← enorm_norm, norm_smul, e.norm_eq_one, mul_one, enorm_norm]
  set A := ∫⁻ z, ‖a z‖ₑ ^ 2
  set A' := ∫⁻ z, ‖fderiv ℝ a z‖ₑ ^ 2
  have h8 : 8 * n ^ 2 * C * η ≤ 2 * ε := by
    have h8 : 8 * n ^ 2 * C * η = 2 * ε * (n ^ 2 / (n ^ 2 + 1) * (C / (C + 1))) := by
      simp only [η]
      field_simp
      ring
    rw [h8]
    exact mul_le_of_le_one_right' (mul_le_one' (div_le_one_of_le₀ (by simp) (by simp))
      (div_le_one_of_le₀ (by simp) (by simp)))
  have h9 : 12 * C * δ ≤ ε := by
    have h9 : 12 * C * δ = ε * (C / (C + 1)) := by
      simp only [δ]
      field_simp
    rw [h9]
    exact mul_le_of_le_one_right' (div_le_one_of_le₀ (by simp) (by simp))
  calc _ ≤ 2 * (ε * A) + (4 * (C * (δ * A')) + (8 * (C * (δ * A')) +
        8 * (n * ∑ _ : Fin n, C * (η * A)))) := by
        gcongr
        · exact i1.trans (by gcongr)
        · exact i3.trans (by gcongr)
        · exact i4.trans (by gcongr)
        · exact h7 _
    _ = (2 * ε + 8 * n ^ 2 * C * η : ℝ≥0) * A + (12 * C * δ : ℝ≥0) * A' := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (2 * ε + 2 * ε : ℝ≥0) * A + ε * A' := by gcongr
    _ = _ := by
        push_cast
        ring

end FloerAnalysis
