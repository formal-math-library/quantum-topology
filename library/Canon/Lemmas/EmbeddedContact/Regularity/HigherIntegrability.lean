/-
Maps that are nearly holomorphic have derivatives in L⁴.
-/
import Canon.Lemmas.EmbeddedContact.Regularity.TestApproximation
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.LocalSolution
import Canon.Lemmas.FloerAnalysis.LP.WeakRegularity

/-!
# Higher integrability

Let `u` be a continuous map of the plane with weak derivatives in `L²`. If `∂_s u + i ∂_t u` is
bounded by a small multiple of `∂_t u` and a constant, the derivatives are locally in `L⁴`.

## Main results

* `EmbeddedContact.exists_memLp_four`: this statement.
-/

open Complex MeasureTheory Metric Set Filter Topology
open FloerAnalysis FloerAnalysis.GLUA
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace EmbeddedContact

variable {d : ℕ}

/-- A limit in `L²` of maps bounded in `L⁴` is in `L⁴`. -/
theorem memLp_four_of_tendsto {V : Type*} [NormedAddCommGroup V] {f : ℕ → ℝ × ℝ → V}
    {g : ℝ × ℝ → V} (hf : ∀ n, AEStronglyMeasurable (f n) volume)
    (hg : AEStronglyMeasurable g volume)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 volume) atTop (𝓝 0)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ n, eLpNorm (f n) 4 volume ≤ M) : MemLp g 4 volume := by
  obtain ⟨ns, -, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hf hg h).exists_seq_tendsto_ae
  refine ⟨hg, lt_of_le_of_lt ?_ hM.lt_top⟩
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => hf (ns n)) g hae).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => hb (ns n))

/-- **Higher integrability** on the plane. -/
theorem exists_memLp_four_univ (d : ℕ) : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ {v a b : ℝ × ℝ → Fin d → ℂ}
    {h : ℝ × ℝ → ℝ}, MemLp v 2 volume → MemLp a 2 volume → MemLp b 2 volume →
      HasWeakPartial univ (1, 0) v a → HasWeakPartial univ (0, 1) v b → MemLp h 2 volume →
      MemLp h 4 volume → HasCompactSupport (fun x => a x + I • b x) →
      (∀ᵐ x, ‖a x + I • b x‖ ≤ ε * ‖b x‖ + h x) → MemLp (fun x => (a x, b x)) 4 volume := by
  obtain ⟨C₂, hC₂⟩ := LP.exists_eLpNorm_weakPartials_le (p := 2) le_rfl (by simp) d
  obtain ⟨C₄, hC₄⟩ := LP.exists_eLpNorm_fderiv_le_prod (p := 4) (by norm_num) (by simp) d
  set ε : ℝ≥0 := (4 * (C₂ + C₄ + 1))⁻¹ with hε
  have hεC : ∀ C : ℝ≥0, C ≤ C₂ + C₄ → (ε : ℝ≥0∞) * C ≤ 2⁻¹ * 2⁻¹ := fun C hC => by
    have h1 : ε * C ≤ 2⁻¹ * 2⁻¹ := by
      rw [hε, inv_mul_le_iff₀ (by positivity)]
      calc C ≤ C₂ + C₄ + 1 := hC.trans le_self_add
        _ = _ := by ring
    have h2 : ((ε * C : ℝ≥0) : ℝ≥0∞) ≤ ((2⁻¹ * 2⁻¹ : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h1
    simpa using h2
  refine ⟨ε, by positivity, fun {v a b h} hv ha hb hva hvb h2 h4 hs hle => ?_⟩
  set D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ := fun φ x =>
    fderiv ℝ φ x (1, 0) + I • fderiv ℝ φ x (0, 1) with hD
  set w : ℝ × ℝ → Fin d → ℂ := fun x => a x + I • b x
  have hw : MemLp w 2 volume := ha.add (hb.const_smul I)
  have hφ' : ∀ φ : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ φ → ∀ v, Continuous fun x => fderiv ℝ φ x v :=
    fun φ hφ v => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDc : ∀ φ, ContDiff ℝ ∞ φ → Continuous (D φ) := fun φ hφ =>
    (hφ' φ hφ _).add ((hφ' φ hφ _).const_smul I)
  have hdiff : ∀ φ : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      eLpNorm (fun x => (fderiv ℝ φ x (1, 0) - a x, fderiv ℝ φ x (0, 1) - b x)) 2 volume ≤
        C₂ * eLpNorm (D φ - w) 2 volume := fun φ hφ hc => by
    have hm : ∀ v, MemLp (fun x => fderiv ℝ φ x v) 2 volume := fun v =>
      (hφ' φ hφ v).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)
    have hsub : ∀ {v' : ℝ × ℝ} {c : ℝ × ℝ → Fin d → ℂ}, HasWeakPartial univ v' v c →
        HasWeakPartial univ v' (φ - v) ((fun x => fderiv ℝ φ x v') - c) := fun {v' c} hc' => by
      have h1 := (hasWeakPartial_fderiv (U := univ) (v := v')
        (hφ.of_le (by simp)).contDiffOn).add (hc'.const_smul (-1))
      simpa [sub_eq_add_neg] using h1
    have h1 := hC₂ (φ - v) ((fun x => fderiv ℝ φ x (1, 0)) - a)
      ((fun x => fderiv ℝ φ x (0, 1)) - b)
      ((hφ.continuous.memLp_of_hasCompactSupport hc).sub hv) ((hm _).sub ha) ((hm _).sub hb)
      (hsub hva) (hsub hvb)
    refine h1.trans_eq ?_
    congr 2
    ext x : 1
    simp only [Pi.sub_apply, D, w, smul_sub]
    abel
  set P : ℝ≥0∞ → Prop := fun q => ∃ φ : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    eLpNorm (D φ - w) 2 volume ≤ q ∧ eLpNorm (D φ) 4 volume ≤ 4 * (1 + eLpNorm h 4 volume)
  have step : ∀ q : ℝ≥0∞, q ≠ 0 → q ≠ ⊤ → P q → P (q / 2) := by
    rintro q hq hqt ⟨φ, hφ, hφc, hφ2, hφ4⟩
    set t : ℝ × ℝ → ℝ := fun x => ε * ‖b x‖ + h x
    set m : ℝ × ℝ → Fin d → ℂ := fun x => (t x)⁻¹ • w x
    set r : ℝ × ℝ → Fin d → ℂ := fun x => (ε * ‖fderiv ℝ φ x (0, 1)‖ + h x) • m x
    have hm1 : ∀ᵐ x, ‖m x‖ ≤ 1 ∧ w x = t x • m x := by
      filter_upwards [hle] with x hx
      have h0 : 0 ≤ t x := (norm_nonneg _).trans hx
      rcases h0.eq_or_lt with h0 | h0
      · have h1 : w x = 0 := norm_le_zero_iff.1 (hx.trans_eq h0.symm)
        simp [m, h1]
      · refine ⟨?_, (smul_inv_smul₀ h0.ne' _).symm⟩
        rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0, mul_one]
        exact hx
    have hrm : AEStronglyMeasurable r volume :=
      ((((hφ' φ hφ _).norm.const_mul _).aestronglyMeasurable.add h2.1).smul
        (((hb.1.norm.const_mul _).add h2.1).aemeasurable.inv.aestronglyMeasurable.smul hw.1))
    have hr2 : eLpNorm (r - w) 2 volume ≤ q / 2 / 2 := by
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := ε) (g := fun x =>
        (fderiv ℝ φ x (1, 0) - a x, fderiv ℝ φ x (0, 1) - b x)) ?_ 2).trans ?_
      · filter_upwards [hm1] with x hx
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, Pi.sub_apply, hx.2,
          ← sub_smul, norm_smul]
        refine (mul_le_of_le_one_right (norm_nonneg _) hx.1).trans ?_
        rw [show ε * ‖fderiv ℝ φ x (0, 1)‖ + h x - t x =
          ε * (‖fderiv ℝ φ x (0, 1)‖ - ‖b x‖) by simp only [t]; ring, norm_mul,
          Real.norm_of_nonneg ε.coe_nonneg]
        exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans (le_max_right _ _))
          ε.coe_nonneg
      · rw [ENNReal.smul_def, smul_eq_mul]
        calc (ε : ℝ≥0∞) * eLpNorm (fun x => (fderiv ℝ φ x (1, 0) - a x,
              fderiv ℝ φ x (0, 1) - b x)) 2 volume ≤ ε * (C₂ * q) := by
              gcongr
              exact (hdiff φ hφ hφc).trans (by gcongr)
          _ = ε * C₂ * q := (mul_assoc _ _ _).symm
          _ ≤ 2⁻¹ * 2⁻¹ * q := mul_le_mul' (hεC C₂ le_self_add) le_rfl
          _ = q / 2 / 2 := by
              rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc]
    have hr4 : eLpNorm r 4 volume ≤ 1 + 2 * eLpNorm h 4 volume := by
      have h3 : eLpNorm (fun x => (ε : ℝ) * ‖fderiv ℝ φ x (0, 1)‖) 4 volume ≤
          1 + eLpNorm h 4 volume := by
        refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := ε) (g := fderiv ℝ φ)
          (.of_forall fun x => ?_) 4).trans ?_
        · rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, norm_mul, norm_norm,
            Real.norm_of_nonneg ε.coe_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ε.coe_nonneg
          simpa using (fderiv ℝ φ x).le_opNorm (0, 1)
        · rw [ENNReal.smul_def, smul_eq_mul]
          calc (ε : ℝ≥0∞) * eLpNorm (fderiv ℝ φ) 4 volume
              ≤ ε * (C₄ * (4 * (1 + eLpNorm h 4 volume))) := by
                gcongr
                exact (hC₄ φ hφ hφc).trans (by gcongr)
            _ = ε * C₄ * (4 * (1 + eLpNorm h 4 volume)) := (mul_assoc _ _ _).symm
            _ ≤ 2⁻¹ * 2⁻¹ * (4 * (1 + eLpNorm h 4 volume)) :=
                mul_le_mul' (hεC C₄ le_add_self) le_rfl
            _ = 1 + eLpNorm h 4 volume := by
                rw [← mul_assoc, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_mul_mul_comm,
                  ENNReal.inv_mul_cancel two_ne_zero (by simp), one_mul, one_mul]
      calc eLpNorm r 4 volume
          ≤ eLpNorm ((fun x => (ε : ℝ) * ‖fderiv ℝ φ x (0, 1)‖) + h) 4 volume := by
            refine eLpNorm_mono_ae ?_
            filter_upwards [hm1] with x hx
            rw [norm_smul]
            exact mul_le_of_le_one_right (norm_nonneg _) hx.1
        _ ≤ (1 + eLpNorm h 4 volume) + eLpNorm h 4 volume :=
            (eLpNorm_add_le ((hφ' φ hφ _).norm.const_mul _).aestronglyMeasurable h2.1
              (by norm_num)).trans (add_le_add h3 le_rfl)
        _ = _ := by rw [two_mul, add_assoc]
    have hrm2 : MemLp r 2 volume := by
      have h3 : MemLp (r - w) 2 volume := ⟨hrm.sub hw.1, hr2.trans_lt
        (ENNReal.div_lt_top (ENNReal.div_ne_top hqt two_ne_zero) two_ne_zero)⟩
      simpa using h3.add hw
    obtain ⟨φ₁, h5, h6, h7, h8⟩ := exists_test_dbar_near hrm2 ⟨hrm, hr4.trans_lt
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top (by simp) h4.2⟩)⟩
      (hs.mono fun x hx => right_ne_zero_of_smul (right_ne_zero_of_smul hx))
      (lt_min one_pos (ENNReal.half_pos (ENNReal.half_pos hq).ne')).ne'
    have h9 : AEStronglyMeasurable (fun x => D φ₁ x - r x) volume :=
      (hDc φ₁ h5).aestronglyMeasurable.sub hrm
    refine ⟨φ₁, h5, h6, ?_, ?_⟩
    · rw [show D φ₁ - w = (fun x => D φ₁ x - r x) + (r - w) by ext x : 1; simp]
      exact (eLpNorm_add_le h9 (hrm.sub hw.1) one_le_two).trans
        ((add_le_add (h7.trans (min_le_right _ _)) hr2).trans_eq (ENNReal.add_halves _))
    · rw [show D φ₁ = (fun x => D φ₁ x - r x) + r by ext x : 1; simp]
      refine (eLpNorm_add_le h9 hrm (by norm_num)).trans
        ((add_le_add (h8.trans (min_le_left _ _)) hr4).trans ?_)
      rw [← add_assoc, mul_add, mul_one]
      gcongr <;> norm_num
  have hq0 : eLpNorm w 2 volume + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hw.2.ne, ENNReal.one_ne_top⟩
  have hseq : ∀ n : ℕ, P ((eLpNorm w 2 volume + 1) * 2⁻¹ ^ n) := fun n => by
    induction n with
    | zero =>
      have h0 : D 0 = 0 := by
        ext x : 1
        simp [D]
      refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_⟩
      · rw [h0, zero_sub, eLpNorm_neg, pow_zero, mul_one]
        exact le_self_add
      · rw [h0, eLpNorm_zero]
        exact zero_le
    | succ n ih =>
      have h1 := step _ (mul_ne_zero (by simp) (pow_ne_zero n (by simp)))
        (ENNReal.mul_ne_top hq0 (ENNReal.pow_ne_top (by simp))) ih
      rwa [ENNReal.div_eq_inv_mul, mul_left_comm, ← pow_succ'] at h1
  choose φ hφ hφc hφ2 hφ4 using hseq
  refine memLp_four_of_tendsto (f := fun n x => (fderiv ℝ (φ n) x (1, 0), fderiv ℝ (φ n) x (0, 1)))
    (fun n => ((hφ' _ (hφ n) _).prodMk (hφ' _ (hφ n) _)).aestronglyMeasurable) (ha.1.prodMk hb.1)
    ?_ (M := C₄ * (4 * (1 + eLpNorm h 4 volume))) ?_ fun n => ?_
  · have h0 : Tendsto (fun n : ℕ => C₂ * ((eLpNorm w 2 volume + 1) * 2⁻¹ ^ n)) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul (a := C₂ * (eLpNorm w 2 volume + 1))
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
        (.inr (ENNReal.mul_ne_top (by simp) hq0))
      simpa [mul_assoc] using h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun n => (hdiff _ (hφ n) (hφc n)).trans (by gcongr; exact hφ2 n)
  · exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp)
      (ENNReal.add_ne_top.2 ⟨by simp, h4.2.ne⟩))
  · refine (eLpNorm_mono fun x => ?_).trans ((hC₄ _ (hφ n) (hφc n)).trans (by gcongr; exact hφ4 n))
    exact max_le (by simpa using (fderiv ℝ (φ n) x).le_opNorm (1, 0))
      (by simpa using (fderiv ℝ (φ n) x).le_opNorm (0, 1))

/-- **Higher integrability** on discs. -/
theorem exists_memLp_four (d : ℕ) : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ {u gs gt : ℝ × ℝ → Fin d → ℂ}
    {z₀ : ℝ × ℝ} {r M : ℝ}, 0 < r → ContinuousOn u (closedBall z₀ r) →
      MemLp gs 2 (volume.restrict (closedBall z₀ r)) →
      MemLp gt 2 (volume.restrict (closedBall z₀ r)) →
      HasWeakPartial (closedBall z₀ r) (1, 0) u gs → HasWeakPartial (closedBall z₀ r) (0, 1) u gt →
      (∀ᵐ z ∂volume.restrict (closedBall z₀ r), ‖gs z + I • gt z‖ ≤ ε * ‖gt z‖ + M) →
      MemLp (fun z => (gs z, gt z)) 4 (volume.restrict (closedBall z₀ (r / 2))) := by
  obtain ⟨ε, hε, H⟩ := exists_memLp_four_univ d
  refine ⟨ε, hε, fun {u gs gt z₀ r M} hr hu hgs hgt hs ht hle => ?_⟩
  let χ : ContDiffBump z₀ := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  have hχ : ContDiff ℝ ∞ (χ : ℝ × ℝ → ℝ) := χ.contDiff
  have hout : χ.rOut < r := show 3 * r / 4 < r by linarith
  have hmono : ∀ {g : ℝ × ℝ → Fin d → ℂ}, MemLp g 2 (volume.restrict (closedBall z₀ r)) →
      ∀ K, IsCompact K → K ⊆ closedBall z₀ r → MemLp g 2 (volume.restrict K) := fun hg K _ hK =>
    hg.mono_measure (Measure.restrict_mono hK le_rfl)
  obtain ⟨h1, h2⟩ := hasWeakPartial_bump_smul χ hout subset_rfl hu hs (hmono hgs)
  obtain ⟨h3, h4⟩ := hasWeakPartial_bump_smul χ hout subset_rfl hu ht (hmono hgt)
  have hsupp : tsupport (χ : ℝ × ℝ → ℝ) ⊆ ball z₀ r := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball hout
  have hv : Continuous fun x => χ x • u x := continuous_of_tsupport fun x hx =>
    χ.continuous.continuousAt.smul (hu.continuousAt (mem_of_superset (isOpen_ball.mem_nhds
      (hsupp (tsupport_smul_subset_left _ _ hx))) ball_subset_closedBall))
  obtain ⟨C₁, hC₁⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hu
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ z₀ (mem_closedBall_self hr.le))
  have hC : ∀ x ∈ closedBall z₀ r, ∀ v : ℝ × ℝ, ‖v‖ = 1 →
      ‖fderiv ℝ χ x v • u x‖ ≤ C₁ * C₂ := fun x hx v hv => by
    have h5 := (fderiv ℝ χ x).le_of_opNorm_le (hC₁ x) v
    rw [hv, mul_one] at h5
    rw [norm_smul]
    exact mul_le_mul h5 (hC₂ x hx) (norm_nonneg _) hC₁0
  have h0 : ∀ x ∉ closedBall z₀ r, χ x = 0 ∧ fderiv ℝ χ x = 0 := fun x hx => by
    have h5 : x ∉ tsupport (χ : ℝ × ℝ → ℝ) := fun h => hx (ball_subset_closedBall (hsupp h))
    exact ⟨image_eq_zero_of_notMem_tsupport h5, fderiv_of_notMem_tsupport ℝ h5⟩
  have hh : ∀ p : ℝ≥0∞, MemLp ((closedBall z₀ r).indicator fun _ : ℝ × ℝ =>
      (ε : ℝ) * (C₁ * C₂) + |M| + 2 * (C₁ * C₂)) p volume := fun p =>
    memLp_indicator_const p measurableSet_closedBall _ (.inr measure_closedBall_lt_top.ne)
  have key := H (hv.memLp_of_hasCompactSupport χ.hasCompactSupport.smul_right) h2 h4 h1 h3 (hh 2)
    (hh 4) (HasCompactSupport.intro (isCompact_closedBall z₀ r) fun x hx => by simp [h0 x hx]) ?_
  · refine (key.restrict _).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    have h5 : χ x = 1 := χ.one_of_mem_closedBall hx
    have h6 : fderiv ℝ χ x = 0 := IsLocalMax.fderiv_eq_zero
      (.of_forall fun y => χ.le_one.trans_eq h5.symm)
    simp [h5, h6]
  · rw [ae_restrict_iff' measurableSet_closedBall] at hle
    filter_upwards [hle] with x hx
    by_cases hxr : x ∈ closedBall z₀ r
    · have h5 := hC x hxr (1, 0) (by simp)
      have h6 := hC x hxr (0, 1) (by simp)
      rw [indicator_of_mem hxr]
      set P := fderiv ℝ χ x (1, 0) • u x
      set Q := fderiv ℝ χ x (0, 1) • u x
      have h7 : χ x * ‖gt x‖ ≤ ‖χ x • gt x + Q‖ + C₁ * C₂ := by
        have h8 := norm_sub_le (χ x • gt x + Q) Q
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg χ.nonneg] at h8
        linarith
      have h8 : χ x * M ≤ |M| := (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg χ.nonneg]
        exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one)
      calc ‖χ x • gs x + P + I • (χ x • gt x + Q)‖
          = ‖χ x • (gs x + I • gt x) + (P + I • Q)‖ := by
            congr 1
            rw [smul_add, smul_add, smul_comm I (χ x)]
            abel
        _ ≤ χ x * (ε * ‖gt x‖ + M) + (C₁ * C₂ + C₁ * C₂) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans
              (add_le_add h5 ?_)))
            · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
              exact mul_le_mul_of_nonneg_left (hx hxr) χ.nonneg
            · rwa [norm_smul, norm_I, one_mul]
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h7 ε.coe_nonneg]
    · simp [h0 x hxr, indicator_of_notMem hxr]

end EmbeddedContact
