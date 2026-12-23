/-
Test functions whose Cauchy-Riemann derivative is close to a given map.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.PlaneSupport
import Canon.Lemmas.MeasurableRiemannMapping.CauchyTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Approximation by Cauchy-Riemann derivatives of test functions

Every map of the plane in `L²` and `L⁴` with compact support is, in both norms, close to
`∂_s φ + i ∂_t φ` for a test function `φ`: a cut-off of the Cauchy transform of a test function.

## Main results

* `EmbeddedContact.exists_test_dbar_near`: this statement.
-/

open Complex MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open MeasurableRiemann StableMappingClass.Moduli FloerAnalysis FloerAnalysis.GLUA
open scoped ContDiff ENNReal NNReal Convolution

noncomputable section

namespace EmbeddedContact

/-- A small function on a large disc. -/
theorem eLpNorm_le_of_norm_le {f : ℂ → ℂ} {C r : ℝ} (hr : 1 ≤ r) (hf : ∀ z, ‖f z‖ ≤ C / r ^ 2)
    (h0 : ∀ z, 2 * r < ‖z‖ → f z = 0) {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) :
    eLpNorm f p volume ≤ ENNReal.ofReal (4 * C / r) := by
  have hsupp : f.support ⊆ closedBall 0 (2 * r) := fun z hz => by
    rw [mem_closedBall_zero_iff]
    exact not_lt.1 fun h => hz (h0 z h)
  have h2 : (2 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hvol : volume (closedBall (0 : ℂ) (2 * r)) ≤ ENNReal.ofReal (4 * r) ^ (2 : ℝ) := by
    rw [_root_.Complex.volume_closedBall, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (NNReal.pi : ℝ) ≤ 4 := Real.pi_le_four
    nlinarith [sq_nonneg r]
  rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
  refine (eLpNorm_le_of_ae_bound (ae_of_all _ hf)).trans ?_
  rw [Measure.restrict_apply_univ]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 * r) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc volume (closedBall (0 : ℂ) (2 * r)) ^ p.toReal⁻¹ * ENNReal.ofReal (C / r ^ 2)
      ≤ ENNReal.ofReal (4 * r) * ENNReal.ofReal (C / r ^ 2) := by
        gcongr
        refine (ENNReal.rpow_le_rpow hvol (by positivity)).trans ?_
        rw [← ENNReal.rpow_mul]
        refine (ENNReal.rpow_le_rpow_of_exponent_le h1 (z := 1) ?_).trans_eq (ENNReal.rpow_one _)
        rw [← div_eq_mul_inv, div_le_one (by linarith)]
        exact h2
    _ = ENNReal.ofReal (4 * C / r) := by
        rw [← ENNReal.ofReal_mul (by linarith)]
        congr 1
        field_simp

/-- Every test function is nearly `∂_s + i ∂_t` of another one. -/
theorem exists_tendsto_dbar {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hc : HasCompactSupport σ) :
    ∃ φ : ℕ → ℂ → ℂ, (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n)) ∧
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ⊤ → Tendsto (fun n => eLpNorm (fun z =>
        fderiv ℝ (φ n) z 1 + I * fderiv ℝ (φ n) z I - σ z) p volume) atTop (𝓝 0) := by
  obtain ⟨R, hR, hsupp⟩ := hc.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  have hs : ∀ x, R < ‖x‖ → σ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => not_lt.2 (mem_closedBall_zero_iff.1 (hsupp h)) hx
  obtain ⟨hu, hub⟩ := contDiff_cauchyTransform hσ hc
  set u := cauchyTransform σ
  set M := Real.pi⁻¹ * ∫ x, ‖σ x‖
  have hM : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨K, hK⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (b.contDiff.continuous_fderiv one_ne_zero)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set χ : ℕ → ℂ → ℂ := fun n z => (b (((n : ℝ) + 1)⁻¹ • z) : ℂ)
  have hn : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hχ : ∀ n, ContDiff ℝ ∞ (χ n) := fun n =>
    ofRealCLM.contDiff.comp (b.contDiff.comp (contDiff_const_smul _))
  have hχc : ∀ n, HasCompactSupport (χ n) := fun n =>
    (b.hasCompactSupport.comp_smul (inv_ne_zero (hn n).ne')).comp_left ofReal_zero
  have hχd : ∀ n z, HasFDerivAt (χ n) (ofRealCLM.comp ((fderiv ℝ b (((n : ℝ) + 1)⁻¹ • z)).comp
      (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ ℂ))) z := fun n z =>
    ofRealCLM.hasFDerivAt.comp z ((b.contDiff.differentiable one_ne_zero _).hasFDerivAt.comp z
      (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt)
  have hχ' : ∀ n z v, ‖fderiv ℝ (χ n) z v‖ ≤ K / (n + 1) * ‖v‖ := fun n z v => by
    rw [(hχd n z).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, norm_real, smul_apply,
      ContinuousLinearMap.id_apply]
    refine ((fderiv ℝ b _).le_of_opNorm_le (hK _) _).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hn n).le)]
    ring
  refine ⟨fun n z => χ n z * (2⁻¹ * u z), fun n => ⟨(hχ n).mul (contDiff_const.mul hu),
    (hχc n).mul_right⟩, fun p hp hp' => ?_⟩
  have key : ∀ n : ℕ, 2 * R ≤ n + 1 → eLpNorm (fun z =>
      fderiv ℝ (fun z => χ n z * (2⁻¹ * u z)) z 1 +
        I * fderiv ℝ (fun z => χ n z * (2⁻¹ * u z)) z I - σ z) p volume ≤
          ENNReal.ofReal (4 * (2 * K * M) / (n + 1)) := fun n hnR => by
    have hd : ∀ z v, fderiv ℝ (fun z => χ n z * (2⁻¹ * u z)) z v =
        χ n z * (2⁻¹ * fderiv ℝ u z v) + 2⁻¹ * u z * fderiv ℝ (χ n) z v := fun z v => by
      have h1 : HasFDerivAt (fun z => χ n z * (2⁻¹ * u z)) _ z :=
        ((hχ n).differentiable (by simp) z).hasFDerivAt.mul
          ((hu.differentiable (by simp) z).hasFDerivAt.const_mul 2⁻¹)
      rw [h1.fderiv]
      simp
    have hin : ∀ z, ‖z‖ < n + 1 → χ n =ᶠ[𝓝 z] fun _ => 1 := fun z hz => by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
      simp only [χ]
      rw [b.one_of_mem_closedBall, ofReal_one]
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hn n).le),
        inv_mul_le_iff₀ (hn n), mul_one]
      exact hw.le
    have hout : ∀ z, 2 * ((n : ℝ) + 1) < ‖z‖ → χ n z = 0 := fun z hz => by
      simp only [χ]
      rw [b.zero_of_le_dist, ofReal_zero]
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hn n).le),
        le_inv_mul_iff₀ (hn n)]
      linarith
    have hσ' : ∀ z, fderiv ℝ u z 1 + I * fderiv ℝ u z I = 2 * σ z := fun z => by
      rw [← hub z, wirtingerBar]
      ring
    have hdb : ∀ z, fderiv ℝ (fun z => χ n z * (2⁻¹ * u z)) z 1 +
        I * fderiv ℝ (fun z => χ n z * (2⁻¹ * u z)) z I - σ z =
          2⁻¹ * u z * (fderiv ℝ (χ n) z 1 + I * fderiv ℝ (χ n) z I) := fun z => by
      have h1 : χ n z * σ z = σ z := by
        rcases lt_or_ge R ‖z‖ with h | h
        · simp [hs z h]
        · rw [(hin z (by linarith)).eq_of_nhds, one_mul]
      rw [hd, hd]
      linear_combination h1 + 2⁻¹ * χ n z * hσ' z
    refine eLpNorm_le_of_norm_le (by linarith [n.cast_nonneg (α := ℝ)]) (fun z => ?_)
      (fun z hz => ?_) hp hp'
    · rw [hdb]
      rcases lt_or_ge ‖z‖ (n + 1) with h | h
      · rw [(hin z h).fderiv_eq]
        simp only [fderiv_const_apply, zero_apply, mul_zero, add_zero, norm_zero]
        positivity
      · have h1 : ‖u z‖ ≤ M * 2 / (n + 1) := by
          refine (norm_cauchyTransform_le (hσ.continuous.integrable_of_hasCompactSupport hc)
            (ae_of_all _ hs) (by linarith)).trans ?_
          rw [div_le_div_iff₀ (by linarith) (hn n)]
          nlinarith
        have h2 : ‖fderiv ℝ (χ n) z 1 + I * fderiv ℝ (χ n) z I‖ ≤ 2 * (K / (n + 1)) := by
          refine (norm_add_le _ _).trans ?_
          have h3 := hχ' n z 1
          have h4 := hχ' n z I
          rw [norm_mul, norm_I, one_mul]
          rw [norm_one, mul_one] at h3
          rw [norm_I, mul_one] at h4
          linarith
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_two]
        calc 2⁻¹ * ‖u z‖ * ‖fderiv ℝ (χ n) z 1 + I * fderiv ℝ (χ n) z I‖
            ≤ 2⁻¹ * (M * 2 / (n + 1)) * (2 * (K / (n + 1))) := by gcongr
          _ = _ := by field_simp
    · rw [hdb, (eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
        fun w hw => hout w hw : χ n =ᶠ[𝓝 z] fun _ => 0).fderiv_eq]
      simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (.of_forall fun _ => zero_le) ((eventually_ge_atTop ⌈2 * R⌉₊).mono fun n hn' => key n ?_)
  · rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 * (2 * K * M))
  · have := Nat.le_ceil (2 * R)
    have : (⌈2 * R⌉₊ : ℝ) ≤ n := by exact_mod_cast hn'
    linarith

/-- Every test function of the plane with values in `ℂ^d` is nearly `∂_s + i ∂_t` of another
one. -/
theorem exists_tendsto_dbar_prod {d : ℕ} {σ : ℝ × ℝ → Fin d → ℂ} (hσ : ContDiff ℝ ∞ σ)
    (hc : HasCompactSupport σ) : ∃ φ : ℕ → ℝ × ℝ → Fin d → ℂ,
      (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n)) ∧ ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ⊤ →
        Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (φ n) x (1, 0) +
          I • fderiv ℝ (φ n) x (0, 1) - σ x) p volume) atTop (𝓝 0) := by
  set e : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  have hmp : MeasurePreserving e (volume : Measure ℂ) volume := volume_preserving_equiv_real_prod
  choose ψ hψ hψt using fun j => exists_tendsto_dbar (σ := fun z => σ (e z) j)
    ((contDiff_pi.1 hσ j).comp e.contDiff)
    ((hc.comp_homeomorph e.toHomeomorph).comp_left (g := fun w : Fin d → ℂ => w j) rfl)
  have hφ : ∀ n, ContDiff ℝ ∞ fun (x : ℝ × ℝ) j => ψ j n (e.symm x) := fun n =>
    contDiff_pi.2 fun j => (hψ j n).1.comp e.symm.contDiff
  refine ⟨fun n x j => ψ j n (e.symm x), fun n => ⟨hφ n, ?_⟩, fun p hp hp' => ?_⟩
  · refine HasCompactSupport.intro (isCompact_iUnion fun j =>
      (hψ j n).2.isCompact.image e.continuous) fun x hx => funext fun j => ?_
    refine image_eq_zero_of_notMem_tsupport fun h => hx (mem_iUnion.2 ⟨j, e.symm x, h, ?_⟩)
    simp
  · have hd : ∀ n x v j, fderiv ℝ (fun (x : ℝ × ℝ) j => ψ j n (e.symm x)) x v j =
        fderiv ℝ (ψ j n) (e.symm x) (e.symm v) := fun n x v j => by
      have h1 : HasFDerivAt (fun (x : ℝ × ℝ) j => ψ j n (e.symm x)) _ x :=
        hasFDerivAt_pi.2 fun j => ((hψ j n).1.differentiable (by simp) _).hasFDerivAt.comp x
          e.symm.hasFDerivAt
      rw [h1.fderiv]
      simp
    set G : Fin d → ℕ → ℂ → ℂ := fun j n z =>
      fderiv ℝ (ψ j n) z 1 + I * fderiv ℝ (ψ j n) z I - σ (e z) j
    have hG : ∀ j n, Continuous (G j n) := fun j n => by
      have h1 := (hψ j n).1.continuous_fderiv (by simp)
      exact ((h1.clm_apply continuous_const).add (continuous_const.mul
        (h1.clm_apply continuous_const))).sub ((continuous_apply j).comp
          (hσ.continuous.comp e.continuous))
    have hle : ∀ n, eLpNorm (fun x => fderiv ℝ (fun (x : ℝ × ℝ) j => ψ j n (e.symm x)) x (1, 0) +
        I • fderiv ℝ (fun (x : ℝ × ℝ) j => ψ j n (e.symm x)) x (0, 1) - σ x) p volume ≤
          ∑ j, eLpNorm (G j n) p volume := fun n => by
      calc _ ≤ eLpNorm (∑ j, fun x => ‖G j n (e.symm x)‖) p volume := by
            refine eLpNorm_mono_real fun x => ?_
            rw [Finset.sum_apply]
            refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
            refine le_trans (le_of_eq ?_)
              (Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ j))
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hd, smul_eq_mul, G,
              ContinuousLinearEquiv.apply_symm_apply]
            congr 3
        _ ≤ ∑ j, eLpNorm (fun x => ‖G j n (e.symm x)‖) p volume := eLpNorm_sum_le (fun j _ =>
            ((hG j n).comp e.symm.continuous).norm.aestronglyMeasurable) (one_le_two.trans hp)
        _ = _ := Finset.sum_congr rfl fun j _ => by
            have h1 : AEStronglyMeasurable (fun x => G j n (e.symm x)) volume :=
              ((hG j n).comp e.symm.continuous).aestronglyMeasurable
            rw [eLpNorm_norm, ← eLpNorm_comp_measurePreserving h1 hmp]
            congr 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
    simpa using tendsto_finsetSum Finset.univ fun j _ => hψt j p hp hp'

/-- Every map of the plane in `L²` and `L⁴` with compact support is nearly `∂_s + i ∂_t` of a test
function. -/
theorem exists_test_dbar_near {d : ℕ} {a : ℝ × ℝ → Fin d → ℂ} (h2 : MemLp a 2 volume)
    (h4 : MemLp a 4 volume) (hs : HasCompactSupport a) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ φ : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      eLpNorm (fun x => fderiv ℝ φ x (1, 0) + I • fderiv ℝ φ x (0, 1) - a x) 2 volume ≤ δ ∧
      eLpNorm (fun x => fderiv ℝ φ x (1, 0) + I • fderiv ℝ φ x (0, 1) - a x) 4 volume ≤ δ := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := isAddHaarMeasure_plane
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ
  have h42 : (2 : ℝ≥0∞) ≤ 4 := by norm_num
  set σ := fun n => (shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] a
  have hσ : ∀ n, ContDiff ℝ ∞ (σ n) := fun n =>
    (shrinkingBump n).hasCompactSupport_normed.contDiff_convolution_left _
      (shrinkingBump n).contDiff_normed (h2.locallyIntegrable one_le_two)
  have hσc : ∀ n, HasCompactSupport (σ n) := fun n =>
    HasCompactSupport.convolution (lsmul ℝ ℝ) (shrinkingBump n).hasCompactSupport_normed hs
  have ht : ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ⊤ → MemLp a p volume →
      ∀ᶠ n in atTop, eLpNorm (σ n - a) p volume ≤ δ / 2 := fun p hp hp' hap =>
    (LP.tendsto_eLpNorm_normed_convolution_sub tendsto_shrinkingBump_rOut (one_le_two.trans hp) hp'
      hap).eventually (ge_mem_nhds hδ2)
  obtain ⟨n, hn2, hn4⟩ := ((ht 2 le_rfl (by simp) h2).and (ht 4 h42 (by simp) h4)).exists
  obtain ⟨φ, hφ, hφt⟩ := exists_tendsto_dbar_prod (hσ n) (hσc n)
  obtain ⟨m, hm2, hm4⟩ := (((hφt 2 le_rfl (by simp)).eventually (ge_mem_nhds hδ2)).and
    ((hφt 4 h42 (by simp)).eventually (ge_mem_nhds hδ2))).exists
  have hm : AEStronglyMeasurable (fun x => fderiv ℝ (φ m) x (1, 0) +
      I • fderiv ℝ (φ m) x (0, 1) - σ n x) volume := by
    have h1 := (hφ m).1.continuous_fderiv (by simp)
    exact (((h1.clm_apply continuous_const).add ((h1.clm_apply continuous_const).const_smul I)).sub
      (hσ n).continuous).aestronglyMeasurable
  have key : ∀ p : ℝ≥0∞, 2 ≤ p → eLpNorm (fun x => fderiv ℝ (φ m) x (1, 0) +
      I • fderiv ℝ (φ m) x (0, 1) - σ n x) p volume ≤ δ / 2 → eLpNorm (σ n - a) p volume ≤ δ / 2 →
      eLpNorm (fun x => fderiv ℝ (φ m) x (1, 0) + I • fderiv ℝ (φ m) x (0, 1) - a x) p volume ≤ δ :=
    fun p hp hp1 hp2 => by
      refine le_trans (le_of_eq ?_) ((eLpNorm_add_le hm
        ((hσ n).continuous.aestronglyMeasurable.sub h2.1) (one_le_two.trans hp)).trans
          ((add_le_add hp1 hp2).trans_eq (ENNReal.add_halves δ)))
      congr 1
      ext x : 1
      simp
  exact ⟨φ m, (hφ m).1, (hφ m).2, key 2 le_rfl hm2 hn2, key 4 h42 hm4 hn4⟩

end EmbeddedContact
