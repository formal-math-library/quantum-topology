/-
Coordinates of a punctured plane with a complex structure that extends over the puncture.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.BeltramiCoefficient
import Canon.Lemmas.MeasurableRiemannMapping.Rescaled
import Canon.Lemmas.MeasurableRiemannMapping.SmoothPart

/-!
# Coordinates of a punctured plane

A complex structure on the plane without zero, continuous at zero and near the standard one, has a
global holomorphic coordinate. Near zero it is nearly linear: otherwise its rescalings at a sequence
of points are solutions of the Beltrami equation whose coefficients tend to zero, so that they tend
to the identity.

## Main result

* `EmbeddedContact.Ends.exists_punctured_coordinate`: the coordinate.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff
open MeasurableRiemann StableMappingClass.Moduli

noncomputable section

namespace EmbeddedContact.Ends

/-- **Coordinates of a punctured plane** for a complex structure that is continuous at the puncture.
Near it they are nearly linear. -/
theorem exists_punctured_coordinate {A : ℂ → ℂ →L[ℝ] ℂ} (hA : ContDiffOn ℝ ∞ A {0}ᶜ)
    (h2 : ∀ z v, A z (A z v) = -v) (hb : ∀ z v, ‖A z v - I * v‖ ≤ ‖v‖ / 2)
    (h0 : ∀ ε > 0, ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ v, ‖A z v - I * v‖ ≤ ε * ‖v‖) :
    ∃ G : ℂ ≃ₜ ℂ, G 0 = 0 ∧ ContDiffOn ℝ ∞ G {0}ᶜ ∧ ContDiffOn ℝ ∞ G.symm {0}ᶜ ∧
      (∀ z, z ≠ 0 → ∀ v, fderiv ℝ G z (I * v) = A (G z) (fderiv ℝ G z v)) ∧
      ∀ M, ∀ ε > 0, ∀ᶠ r in 𝓝[≠] (0 : ℂ), ∀ z, ‖z‖ ≤ M → ‖G (r * z) - G r * z‖ ≤ ε * ‖G r‖ := by
  have hm (v : ℂ) : Measurable fun w => A w v :=
    measurable_of_continuousOn_compl_singleton 0 (hA.continuousOn.clm_apply continuousOn_const)
  have hpos (w v : ℂ) (hv : v ≠ 0) : 0 < (conj v * A w v).im := by
    have h3 : conj v * A w v = (‖v‖ ^ 2 : ℝ) * I + conj v * (A w v - I * v) := by
      push_cast
      rw [← conj_mul']
      ring
    have h4 := (abs_im_le_norm (conj v * (A w v - I * v))).trans (le_of_eq (norm_mul _ _))
    rw [norm_conj] at h4
    have h5 := norm_pos_iff.2 hv
    have h6 := (abs_le.1 (h4.trans (mul_le_mul_of_nonneg_left (hb w v) (norm_nonneg v)))).1
    rw [h3, add_im, im_ofReal_mul, I_im]
    nlinarith
  have hnorm (w : ℂ) : ‖A w‖ ≤ 3 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have h3 := norm_le_norm_add_norm_sub' (A w v) (I * v)
    rw [norm_mul, norm_I, one_mul] at h3
    linarith [hb w v]
  obtain ⟨μ, hμ, hμk, hμA⟩ := exists_beltramiCoefficient hm h2 hpos hnorm
  obtain ⟨k, hk, h₀, h₁⟩ : ∃ k : ℝ, (3 / 2 : ℝ) / (3 / 2 + 1) = k ∧ 0 ≤ k ∧ k < 1 :=
    ⟨_, rfl, by norm_num, by norm_num⟩
  rw [hk] at hμk
  have hden (w : ℂ) : 1 ≤ ‖conj (A w 1) - I‖ := by
    have h3 : conj (A w 1) - I = conj (A w 1 - I * 1) - 2 * I := by
      rw [map_sub, mul_one, conj_I]
      ring
    have h4 := norm_sub_norm_le (2 * I) (conj (A w 1 - I * 1))
    rw [norm_sub_rev (2 * I), ← h3, norm_conj, norm_mul, norm_I, norm_ofNat, mul_one] at h4
    have h5 := hb w 1
    rw [norm_one] at h5
    linarith
  have hμ' (w : ℂ) : μ w = (I - A w 1) / (conj (A w 1) - I) := by
    rw [eq_div_iff (norm_ne_zero_iff.1 (one_pos.trans_le (hden w)).ne')]
    have h3 := hμA w 1
    rw [map_one (starRingEnd ℂ)] at h3
    linear_combination h3
  have hμs : ContDiffOn ℝ ∞ μ {0}ᶜ := by
    have h3 : ContDiffOn ℝ ∞ (fun w => A w 1) {0}ᶜ := hA.clm_apply contDiffOn_const
    exact ((contDiffOn_const.sub h3).mul (((conjCLE.contDiff.comp_contDiffOn h3).sub
      contDiffOn_const).inv fun w _ => norm_ne_zero_iff.1 (one_pos.trans_le (hden w)).ne')).congr
        fun w _ => hμ' w
  have hμ0 : Tendsto μ (𝓝[≠] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => (h0 (ε / 2) (half_pos hε)).mono fun w hw => ?_
    have h3 := hw 1
    rw [mul_one, norm_one, mul_one, norm_sub_rev] at h3
    rw [dist_zero_right, hμ', norm_div]
    exact ((div_le_self (norm_nonneg _) (hden w)).trans h3).trans_lt (half_lt_self hε)
  obtain ⟨F, p, F0, F1, hF⟩ := Kleinian.Teichmueller.exists_solution h₀ h₁ hμ.aestronglyMeasurable
    (ae_of_all _ hμk)
  have G0 : F.symm 0 = 0 := F.symm_apply_eq.2 F0.symm
  have hGne (z : ℂ) (hz : z ≠ 0) : F.symm z ≠ 0 := G0 ▸ F.symm.injective.ne hz
  -- the derivative of the solution
  have hFs (y : ℂ) (hy : y ≠ 0) : ContDiffAt ℝ ∞ F y ∧
      ∃ D : ℂ ≃L[ℝ] ℂ, HasFDerivAt F (D : ℂ →L[ℝ] ℂ) y ∧ ∀ v, D (A y v) = I * D v := by
    obtain ⟨h3, h4, h5⟩ := contDiffAt_of_coefficient h₀ h₁ hμ.aestronglyMeasurable hμk F0 F1 hF
      isOpen_compl_singleton hμs hy
    have h6 : fderiv ℝ F y = beltramiMap (μ y) (wirtinger F y) := by
      ext1 v
      rw [fderiv_apply_eq, beltramiMap_apply, h5]
    refine ⟨h3, .equivOfInverse _ _ (beltramiInverse_beltramiMap (hμk y) h₁ h4)
      (beltramiMap_beltramiInverse (hμk y) h₁ h4), ?_, fun v => ?_⟩
    · have h7 := (h3.differentiableAt (by simp)).hasFDerivAt
      rw [h6] at h7
      exact h7
    · change beltramiMap _ _ _ = I * beltramiMap _ _ _
      rw [beltramiMap_apply, beltramiMap_apply]
      linear_combination wirtinger F y * hμA y v
  refine ⟨F.symm, G0, fun z hz => ?_, fun y hy => (hFs y hy).1.contDiffWithinAt, fun z hz v => ?_,
    fun M ε hε => ?_⟩
  · obtain ⟨h3, D, h4, -⟩ := hFs (F.symm z) (hGne z hz)
    exact (F.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ z) h4 h3).contDiffWithinAt
  · obtain ⟨h3, D, h4, h5⟩ := hFs (F.symm z) (hGne z hz)
    have h6 : HasFDerivAt F.symm (D.symm : ℂ →L[ℝ] ℂ) z :=
      F.toOpenPartialHomeomorph.hasFDerivAt_symm (mem_univ z) h4
    rw [h6.fderiv]
    refine D.injective ?_
    simp [h5]
  · by_contra hcon
    obtain ⟨r, hr, hr'⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 hcon).and_eventually self_mem_nhdsWithin)
    have hr0 (n : ℕ) : r n ≠ 0 := (hr' n).2
    choose K q K0 K1 hK hFK using fun n =>
      exists_rescaled h₀ h₁ hμ hμk F0 F1 hF (hGne (r n) (hr0 n))
    have hc : Tendsto (fun n => F.symm (r n)) atTop (𝓝 0) := by
      have h3 := (F.symm.continuous.tendsto 0).comp (hr.mono_right nhdsWithin_le_nhds)
      rwa [G0] at h3
    have hm' (n : ℕ) : AEStronglyMeasurable (fun z =>
        μ (F.symm (r n) * z) * (conj (F.symm (r n)) / F.symm (r n))) volume :=
      ((hμ.comp (measurable_const_mul _)).mul_const _).aestronglyMeasurable
    have hn (n : ℕ) (z : ℂ) : ‖μ (F.symm (r n) * z) * (conj (F.symm (r n)) / F.symm (r n))‖ =
        ‖μ (F.symm (r n) * z)‖ := by
      rw [norm_mul, norm_div, norm_conj, div_self (norm_ne_zero_iff.2 (hGne _ (hr0 n))), mul_one]
    have hb' (n : ℕ) := ae_of_all volume fun z => (hn n z).trans_le (hμk _)
    have hlim := tendsto_id_of_coefficients h₀ h₁ hm' hb' ?_ K0 K1 hK
    · have h3 (z : ℂ) (n : ℕ) : F.symm (r n * z) = F.symm (r n) * (K n).symm z := by
        have h4 := hFK n ((K n).symm z)
        rw [F.apply_symm_apply, (K n).apply_symm_apply] at h4
        rw [← h4, F.symm_apply_apply]
      have h4 (n : ℕ) : ∃ z, ‖z‖ ≤ M ∧ ε < ‖(K n).symm z - z‖ := by
        have h5 := (hr' n).1
        push Not at h5
        obtain ⟨z, hz, h6⟩ := h5
        rw [h3, ← mul_sub, norm_mul, mul_comm] at h6
        exact ⟨z, hz, lt_of_mul_lt_mul_left h6 (norm_nonneg _)⟩
      choose z hz hzε using h4
      obtain ⟨w, hw, φ, hφ, hφw⟩ := (isCompact_closedBall (0 : ℂ) M).tendsto_subseq
        fun n => mem_closedBall_zero_iff.2 (hz n)
      obtain ⟨δ, hδ, hδK⟩ := Kleinian.Teichmueller.exists_forall_norm_sub_le_of_isNormalisedQC h₀ h₁
        M (show 0 < ε / 3 by positivity)
      obtain ⟨n, hn1, hn2⟩ := ((Metric.tendsto_nhds.1 hφw (min δ (ε / 3)) (by positivity)).and
        (Metric.tendsto_nhds.1 ((hlim w).comp hφ.tendsto_atTop) (ε / 3) (by positivity))).exists
      rw [Function.comp_apply, dist_eq_norm] at hn1 hn2
      have h5 := hδK _ (IsNormalisedQC.symm ⟨K0 (φ n), K1 (φ n), _, q (φ n), hm' _, hb' _, hK _⟩
        h₀ h₁) (z (φ n)) w (hz _) (hn1.le.trans (min_le_left _ _))
      have h6 := norm_sub_le_norm_sub_add_norm_sub ((K (φ n)).symm (z (φ n))) ((K (φ n)).symm w)
        (z (φ n))
      have h7 := norm_sub_le_norm_sub_add_norm_sub ((K (φ n)).symm w) w (z (φ n))
      rw [norm_sub_rev w] at h7
      linarith [hzε (φ n), min_le_right δ (ε / 3)]
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℂ))] with w hw
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      simp only [hn]
      simpa using (hμ0.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using hc.mul_const w,
        .of_forall fun n => mul_ne_zero (hGne _ (hr0 n)) hw⟩)).norm

end EmbeddedContact.Ends
