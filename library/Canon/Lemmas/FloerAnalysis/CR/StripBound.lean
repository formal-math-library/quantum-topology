/-
The estimate of the strip with real edge values, in integrals, for a bounded term of order zero.
-/
import Canon.Lemmas.FloerAnalysis.CR.TamedEnd
import Canon.Lemmas.FloerAnalysis.LP.HalfPlaneWeakEstimate
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FloerAnalysis.LP.StripEstimate

/-!
# The estimate of the strip in integrals

The integral of a power of the differential of a continuously differentiable map of compact
support into `ℂ^d`, real on both edges, is bounded by those of `∂u/∂s + i ∂u/∂t + S u` and of the
map, uniformly in the continuous terms `S` with a given bound.

## Main result

* `FloerAnalysis.exists_integral_rpow_fderiv_le_strip`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace FloerAnalysis

/-- **The estimate of the strip in integrals.** For continuous terms of order zero bounded by `a`
the integral of `‖du‖ ^ p` is bounded by those of `‖∂u/∂s + i ∂u/∂t + S u‖ ^ p` and `‖u‖ ^ p`. -/
theorem exists_integral_rpow_fderiv_le_strip (d : ℕ) {p : ℝ} (hp : 2 ≤ p) {a : ℝ} (ha : 0 ≤ a) :
    ∃ L ≥ 0, ∀ (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (u : ℝ × ℝ → Fin d → ℂ),
      Continuous S → (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖S x‖ ≤ a) → ContDiff ℝ 1 u →
      HasCompactSupport u → (∀ t k, (u (0, t) k).im = 0 ∧ (u (1, t) k).im = 0) →
      ∫ x in Icc (0 : ℝ) 1 ×ˢ univ, ‖fderiv ℝ u x‖ ^ p ≤
        L * ((∫ x in Icc (0 : ℝ) 1 ×ˢ univ,
            ‖fderiv ℝ u x (1, 0) + Complex.I • fderiv ℝ u x (0, 1) + S x (u x)‖ ^ p) +
          ∫ x in Icc (0 : ℝ) 1 ×ˢ univ, ‖u x‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  obtain ⟨C₀, hC₀⟩ := LP.exists_eLpNorm_weakPartials_halfPlane_le (p := ENNReal.ofReal p)
    (by simpa using ENNReal.ofReal_le_ofReal hp) ENNReal.ofReal_ne_top d
  obtain ⟨K₀, hK₀⟩ := LP.strip_estimate (N := fun _ _ => ContinuousLinearMap.id ℝ (Fin d → ℂ))
    (M := fun _ _ => ContinuousLinearMap.id ℝ (Fin d → ℂ)) (b := 1) hp1 hC₀
    (fun _ => contDiff_const) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    fun _ _ => ⟨ContinuousLinearMap.norm_id_le, by simp, ContinuousLinearMap.norm_id_le⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ u : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ 1 u → HasCompactSupport u →
      (∀ t, (∀ k, (u (0, t) k).im = 0) ∧ ∀ k, (u (1, t) k).im = 0) →
      eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) (volume.restrict (Icc 0 1 ×ˢ univ)) ≤
        K * (eLpNorm (fun x => fderiv ℝ u x (1, 0) + Complex.I • fderiv ℝ u x (0, 1))
            (ENNReal.ofReal p) (volume.restrict (Icc 0 1 ×ˢ univ)) +
          eLpNorm u (ENNReal.ofReal p) (volume.restrict (Icc 0 1 ×ˢ univ))) := by
    refine ⟨2 * K₀, fun u hu huc hb => ?_⟩
    have hd : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
    have hmem : ∀ v, MemLp (fun x => fderiv ℝ u x v) (ENNReal.ofReal p)
        (volume.restrict (Icc 0 1 ×ˢ univ)) := fun v =>
      ((hd.clm_apply continuous_const).memLp_of_hasCompactSupport (huc.fderiv_apply ℝ v)).restrict _
    have h := hK₀ u (fun x => fderiv ℝ u x (1, 0)) (fun x => fderiv ℝ u x (0, 1))
      hu.continuous.continuousOn ((hu.continuous.memLp_of_hasCompactSupport huc).restrict _)
      (hmem _) (hmem _) (hasWeakPartial_fderiv hu.contDiffOn) (hasWeakPartial_fderiv hu.contDiffOn)
      fun t => ⟨(hb t).1, (hb t).2⟩
    rw [ENNReal.coe_mul, mul_assoc]
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := 2) (.of_forall fun x => ?_) _).trans
      ((ENNReal.smul_def _ _).le.trans (mul_le_mul_right h _))
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_mul, coe_nnnorm, NNReal.coe_ofNat]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    calc ‖fderiv ℝ u x v‖
        = ‖v.1 • fderiv ℝ u x (1, 0) + v.2 • fderiv ℝ u x (0, 1)‖ := by
          conv_lhs => rw [hv]
          simp only [map_add, map_smul]
      _ ≤ ‖v‖ * ‖fderiv ℝ u x (1, 0)‖ + ‖v‖ * ‖fderiv ℝ u x (0, 1)‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul] <;>
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exacts [norm_fst_le v, norm_snd_le v]
      _ ≤ _ := by
          have h1 := mul_le_mul_of_nonneg_left
            (norm_fst_le (fderiv ℝ u x (1, 0), fderiv ℝ u x (0, 1))) (norm_nonneg v)
          have h2 := mul_le_mul_of_nonneg_left
            (norm_snd_le (fderiv ℝ u x (1, 0), fderiv ℝ u x (0, 1))) (norm_nonneg v)
          linarith
  refine ⟨(K : ℝ) ^ p * 2 ^ p * (2 ^ p * (1 + a ^ p) + 1), by positivity,
    fun S u hS hSa hu huc hb => ?_⟩
  set Ω : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  set g : ℝ × ℝ → Fin d → ℂ := fun x => fderiv ℝ u x (1, 0) + Complex.I • fderiv ℝ u x (0, 1)
  set Du : ℝ × ℝ → Fin d → ℂ := fun x => g x + S x (u x)
  have hd : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hdc : HasCompactSupport (fderiv ℝ u) := huc.fderiv ℝ
  have hgc : Continuous g := by fun_prop
  have hgs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hdc.isCompact
    fun x hx => subset_tsupport _ fun h => hx (by simp [g, h])
  have hDc : Continuous Du := hgc.add (hS.clm_apply hu.continuous)
  have hDs : HasCompactSupport Du := hgs.add
    (HasCompactSupport.of_support_subset_isCompact huc.isCompact fun x hx =>
      subset_tsupport _ fun h => hx (by simp [h]))
  set U := ∫ x in Ω, ‖u x‖ ^ p
  set U' := ∫ x in Ω, ‖fderiv ℝ u x‖ ^ p
  set D := ∫ x in Ω, ‖Du x‖ ^ p
  have hU : 0 ≤ U := integral_nonneg fun x => by positivity
  have hU' : 0 ≤ U' := integral_nonneg fun x => by positivity
  have hD : 0 ≤ D := integral_nonneg fun x => by positivity
  have h := hK u hu huc fun t => ⟨fun k => (hb t k).1, fun k => (hb t k).2⟩
  rw [eLpNorm_window_eq hd hdc hp0, eLpNorm_window_eq hgc hgs hp0,
    eLpNorm_window_eq hu.continuous huc hp0, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hG : 0 ≤ ∫ x in Ω, ‖g x‖ ^ p := integral_nonneg fun x => by positivity
  have h2 := Real.rpow_le_rpow (by positivity) h hp0.le
  rw [Real.rpow_inv_rpow hU' hp0.ne', Real.mul_rpow K.coe_nonneg (by positivity)] at h2
  have h3 := add_rpow_le_two_rpow (a := (∫ x in Ω, ‖g x‖ ^ p) ^ p⁻¹) (b := U ^ p⁻¹)
    (by positivity) (by positivity) hp0.le
  rw [Real.rpow_inv_rpow hG hp0.ne', Real.rpow_inv_rpow hU hp0.ne'] at h3
  have hg : ∫ x in Ω, ‖g x‖ ^ p ≤ 2 ^ p * ((1 : ℝ) ^ p * D + a ^ p * U) :=
    integral_rpow_le_of_norm_le hgc hgs hDc hDs hu.continuous huc zero_le_one ha hp0 fun x hx => by
      calc ‖g x‖ = ‖Du x - S x (u x)‖ := by simp [Du]
        _ ≤ ‖Du x‖ + ‖S x (u x)‖ := norm_sub_le _ _
        _ ≤ 1 * ‖Du x‖ + a * ‖u x‖ := by
          rw [one_mul]
          exact add_le_add le_rfl ((S x).le_of_opNorm_le (hSa x hx) _)
  rw [Real.one_rpow, one_mul] at hg
  have hk : 0 ≤ (K : ℝ) ^ p := by positivity
  have ha' : 0 ≤ a ^ p := by positivity
  have ht : 0 ≤ (2 : ℝ) ^ p := by positivity
  calc U' ≤ (K : ℝ) ^ p * (2 ^ p * (2 ^ p * (D + a ^ p * U) + U)) :=
        h2.trans (mul_le_mul_of_nonneg_left (h3.trans (by gcongr)) hk)
    _ ≤ (K : ℝ) ^ p * (2 ^ p * ((2 ^ p * (1 + a ^ p) + 1) * (D + U))) := by
        gcongr
        nlinarith [mul_nonneg ht (mul_nonneg ha' hD), mul_nonneg ht hU]
    _ = _ := by simp only [Du, g, D, U, mul_assoc]

end FloerAnalysis
