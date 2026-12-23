/-
Cut-off functions at points of the page of a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.WeightedCutoff
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WideBounds

/-!
# Cut-off functions for operators on a wide strip

Finitely many points of `(0, 1) × ℝ` have cut-off functions whose gradients are small in the mean
against all functions `a`, where `a` is measured by an operator on a wide strip.

## Main result

* `FloerAnalysis.exists_cutoff_wideOperator`
-/

open Complex MeasureTheory Metric Set Topology
open FurtherProofs.InstantonKnot (wallField wallField_apply)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {f : ℂ → EuclideanSpace ℂ (Fin d)}

/-- Multiplication by `I` is antisymmetric. -/
private theorem inner_I_smul (a b : EuclideanSpace ℂ (Fin d)) : ⟪a, I • b⟫ = -⟪b, I • a⟫ := by
  simp [PiLp.inner_apply, Complex.inner, mul_comm, ← Finset.sum_neg_distrib]

private theorem integrable_norm_sq (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : ℂ) :
    Integrable (fun z => ‖f z‖ ^ 2) ∧ Integrable fun z => ‖fderiv ℝ f z v‖ ^ 2 := by
  have h {g : ℂ → EuclideanSpace ℂ (Fin d)} (hg : Continuous g) (hc : HasCompactSupport g) :
      Integrable fun z => ‖g z‖ ^ 2 :=
    (hg.norm.pow 2).integrable_of_hasCompactSupport (hc.mono fun z hz h => hz (by simp [h]))
  exact ⟨h hf.continuous hc, h ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hc.fderiv_apply ℝ v)⟩

/-- For functions with compact support the mean of `‖df‖²` is that of one half of the derivative. -/
private theorem integral_norm_fderiv_sq (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ z, (‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z I‖ ^ 2) =
      ∫ z, ‖fderiv ℝ f z I - I • fderiv ℝ f z 1‖ ^ 2 := by
  have h0 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have h1 (v : ℂ) : ContDiff ℝ ∞ fun z => fderiv ℝ f z v :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let h (v z : ℂ) : ℝ := ⟪f z, I • fderiv ℝ f z v⟫
  have h2 (v : ℂ) : ContDiff ℝ 1 (h v) := (hf.inner ℝ ((h1 v).const_smul I)).of_le (by simp)
  have h3 (v : ℂ) : HasCompactSupport (h v) := hc.mono fun z hz h' => hz (by simp [h, h'])
  have h4 (v w z : ℂ) : fderiv ℝ (h v) z w =
      ⟪f z, I • fderiv ℝ (fderiv ℝ f) z w v⟫ + ⟪fderiv ℝ f z w, I • fderiv ℝ f z v⟫ := by
    have h5 : HasFDerivAt (fun z => I • fderiv ℝ f z v) _ z :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin d)) v).hasFDerivAt.comp z
        ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt).const_smul I
    rw [fderiv_inner_apply ℝ (hf.differentiable (by simp) z) h5.differentiableAt, h5.fderiv]
    rfl
  have h5 (z : ℂ) : ‖fderiv ℝ f z I - I • fderiv ℝ f z 1‖ ^ 2 =
      ‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z I‖ ^ 2 - (fderiv ℝ (h 1) z I - fderiv ℝ (h I) z 1) := by
    rw [norm_sub_sq_real, norm_smul, norm_I, one_mul, h4, h4, inner_I_smul (fderiv ℝ f z 1),
      hf.contDiffAt.isSymmSndFDerivAt h0 (x := z) I 1]
    ring
  have h6 (v w : ℂ) : Integrable fun z => fderiv ℝ (h v) z w :=
    (((h2 v).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((h3 v).fderiv_apply ℝ w)
  have h7 (v : ℂ) := (integrable_norm_sq (hf.of_le (by simp)) hc v).2
  have h8 : Integrable fun z => fderiv ℝ (h 1) z I - fderiv ℝ (h I) z 1 := (h6 1 I).sub (h6 I 1)
  simp only [h5]
  rw [integral_sub ((h7 1).fun_add (h7 I)) h8, integral_sub (h6 1 I) (h6 I 1),
    AngularForm.integral_fderiv_apply_eq_zero (h2 1) (h3 1),
    AngularForm.integral_fderiv_apply_eq_zero (h2 I) (h3 I), sub_zero, sub_zero]

/-- Functions with one derivative in the mean have a small mean over thin strips. -/
private theorem exists_integral_strips_le (d : ℕ) {P : Set ℝ} (hP : P.Finite) {η : ℝ}
    (hη : 0 < η) : ∃ ρ > 0, ∀ w : ℂ → ℝ, (∀ z, w z ∈ Icc 0 1) →
      (∀ z, w z ≠ 0 → ∃ p ∈ P, |z.re - p| < ρ) → ∀ f : ℂ → EuclideanSpace ℂ (Fin d),
        ContDiff ℝ 1 f → HasCompactSupport f →
          ∫ z, w z * ‖f z‖ ^ 2 ≤ η * ∫ z, (‖f z‖ ^ 2 + ‖fderiv ℝ f z 1‖ ^ 2) := by
  lift P to Finset ℝ using hP
  have hρ : 0 < η / ((P.card + 1) * Real.pi) := by positivity
  refine ⟨η / ((P.card + 1) * Real.pi), hρ, fun w hw hwρ f hf hc => ?_⟩
  set ρ := η / ((P.card + 1) * Real.pi) with hρ'
  let G (z : ℂ) : ℝ := ∑ p ∈ P, 2 * ρ * Real.arctan ((z.re - p) / ρ)
  have hG (z : ℂ) : |G z| ≤ η := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (Real.pi * ρ)
      fun p _ => ?_).trans ?_)
    · rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ρ)]
      have h1 := Real.arctan_lt_pi_div_two ((z.re - p) / ρ)
      have h2 := Real.neg_pi_div_two_lt_arctan ((z.re - p) / ρ)
      nlinarith [abs_le.2 ⟨h2.le, h1.le⟩]
    · rw [nsmul_eq_mul, hρ']
      field_simp
      linarith
  have hG1 (z : ℂ) : HasFDerivAt G (∑ p ∈ P, (2 / (1 + ((z.re - p) / ρ) ^ 2)) • reCLM) z := by
    refine HasFDerivAt.fun_sum fun p _ => ?_
    have h1 := (((reCLM.hasFDerivAt (x := z)).sub_const p).mul_const ρ⁻¹).arctan.const_mul (2 * ρ)
    refine h1.congr_fderiv ?_
    ext v
    simp [div_eq_mul_inv]
    field_simp
  have hG2 : ContDiff ℝ 1 G := ContDiff.sum fun p _ => contDiff_const.mul
    (((reCLM.contDiff.sub contDiff_const).mul contDiff_const).arctan)
  let h (z : ℂ) : ℝ := G z * ‖f z‖ ^ 2
  have h1 : ContDiff ℝ 1 h := hG2.mul (hf.norm_sq ℝ)
  have h2 : HasCompactSupport h := hc.mono fun z hz h' => hz (by simp [h, h'])
  have h3 : Integrable fun z => fderiv ℝ h z 1 := ((h1.continuous_fderiv one_ne_zero).clm_apply
    continuous_const).integrable_of_hasCompactSupport (h2.fderiv_apply ℝ 1)
  have h4 : Integrable fun z => ‖f z‖ ^ 2 + ‖fderiv ℝ f z 1‖ ^ 2 :=
    (integrable_norm_sq hf hc 1).1.fun_add (integrable_norm_sq hf hc 1).2
  have h5 (z : ℂ) : w z * ‖f z‖ ^ 2 ≤
      fderiv ℝ h z 1 + η * (‖f z‖ ^ 2 + ‖fderiv ℝ f z 1‖ ^ 2) := by
    have h6 : fderiv ℝ h z 1 = G z * (2 * ⟪f z, fderiv ℝ f z 1⟫) +
        ‖f z‖ ^ 2 * ∑ p ∈ P, 2 / (1 + ((z.re - p) / ρ) ^ 2) := by
      have h7 : HasFDerivAt h _ z :=
        (hG1 z).mul (hf.differentiable one_ne_zero z).hasFDerivAt.norm_sq
      rw [h7.fderiv]
      simp
    have h7 : -(η * (‖f z‖ ^ 2 + ‖fderiv ℝ f z 1‖ ^ 2)) ≤ G z * (2 * ⟪f z, fderiv ℝ f z 1⟫) := by
      have h8 := abs_real_inner_le_norm (f z) (fderiv ℝ f z 1)
      have h9 : |G z * (2 * ⟪f z, fderiv ℝ f z 1⟫)| ≤ η * (‖f z‖ ^ 2 + ‖fderiv ℝ f z 1‖ ^ 2) := by
        rw [abs_mul, abs_mul, abs_two]
        refine mul_le_mul (hG z) ?_ (by positivity) hη.le
        nlinarith [sq_nonneg (‖f z‖ - ‖fderiv ℝ f z 1‖)]
      exact (abs_le.1 h9).1
    have h8 (p : ℝ) : 0 < 2 / (1 + ((z.re - p) / ρ) ^ 2) := by positivity
    by_cases hz : w z = 0
    · have := mul_nonneg (sq_nonneg ‖f z‖) (Finset.sum_nonneg fun p (_ : p ∈ P) => (h8 p).le)
      rw [hz, zero_mul]
      linarith
    · obtain ⟨p, hp, hpz⟩ := hwρ z hz
      have h9 : 1 ≤ ∑ p ∈ P, 2 / (1 + ((z.re - p) / ρ) ^ 2) := by
        refine le_trans ?_ (Finset.single_le_sum (fun p _ => (h8 p).le) hp)
        rw [le_div_iff₀ (by positivity), one_mul]
        have h10 : ((z.re - p) / ρ) ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hρ, div_le_one hρ]
          exact hpz.le
        linarith
      nlinarith [sq_nonneg ‖f z‖, mul_le_mul_of_nonneg_right (hw z).2 (sq_nonneg ‖f z‖)]
  refine (integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (hw z).1 (sq_nonneg _))
    (h3.fun_add (h4.const_mul η)) (.of_forall h5)).trans_eq ?_
  rw [integral_add h3 (h4.const_mul η), AngularForm.integral_fderiv_apply_eq_zero h1 h2, zero_add,
    integral_const_mul]

/-- Cut-off functions at points of the complex plane. -/
private theorem exists_cutoff (d : ℕ) {Z : Set ℂ} (hZ : Z.Finite) {r η : ℝ} (hr : 0 < r)
    (hη : 0 < η) : ∃ θ : ℂ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ z, θ z ∈ Icc 0 1) ∧
      (∀ z ∈ Z, ∀ᶠ x in 𝓝 z, θ x = 0) ∧ (∀ z ∉ thickening r Z, θ z = 1) ∧
      ∀ a : ℂ → EuclideanSpace ℂ (Fin d), ContDiff ℝ 1 a → HasCompactSupport a →
        ∫ z, ‖fderiv ℝ θ z‖ ^ 2 * ‖a z‖ ^ 2 ≤ η * ∫ z, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2) := by
  let e := equivRealProdCLM
  obtain ⟨θ, h1, h2, h3, h4, h5⟩ := GenericCurves.exists_cutoff_forall_integral_le
    (F := EuclideanSpace ℂ (Fin d)) (hZ.image e) (half_pos hr) (η := η / 4) (by positivity)
  have he (z : ℂ) : ‖e z‖ ≤ ‖z‖ := equivRealProd_apply_le z
  have he' (q : ℝ × ℝ) : ‖e.symm q‖ ≤ 2 * ‖q‖ := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have h6 := norm_fst_le q
    have h7 := norm_snd_le q
    rw [Real.norm_eq_abs] at h6 h7
    have h8 : (e.symm q).re = q.1 ∧ (e.symm q).im = q.2 := by simp [e]
    rw [h8.1, h8.2]
    linarith
  refine ⟨fun z => θ (e z), h1.comp e.contDiff, fun z => h2 _, fun z hz =>
    (e.continuous.tendsto z).eventually (h3 _ ⟨z, hz, rfl⟩), fun z hz => h4 _ fun h => hz ?_,
      fun a ha hc => ?_⟩
  · obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := mem_thickening_iff.1 h
    refine mem_thickening_iff.2 ⟨w, hw, ?_⟩
    have h6 := he' (e z - e w)
    rw [map_sub, e.symm_apply_apply, e.symm_apply_apply] at h6
    rw [dist_eq_norm] at h ⊢
    linarith
  have hI (F : ℝ × ℝ → ℝ) : ∫ z, F (e z) = ∫ q, F q :=
    volume_preserving_equiv_real_prod.integral_comp measurableEquivRealProd.measurableEmbedding F
  have h6 := ha.continuous_fderiv one_ne_zero
  have h7 := h1.continuous_fderiv (by simp)
  have h8 (z : ℂ) : ‖fderiv ℝ (fun z => θ (e z)) z‖ ≤ ‖fderiv ℝ θ (e z)‖ := by
    have h8 : HasFDerivAt (fun z => θ (e z)) _ z :=
      (h1.differentiable (by simp) (e z)).hasFDerivAt.comp z e.hasFDerivAt
    rw [h8.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    exact ((fderiv ℝ θ (e z)).le_opNorm _).trans (mul_le_mul_of_nonneg_left (he v) (norm_nonneg _))
  have h9 (q : ℝ × ℝ) : ‖fderiv ℝ (fun q => a (e.symm q)) q‖ ≤ 2 * ‖fderiv ℝ a (e.symm q)‖ := by
    have h8 : HasFDerivAt (fun q => a (e.symm q)) _ q :=
      (ha.differentiable one_ne_zero (e.symm q)).hasFDerivAt.comp q e.symm.hasFDerivAt
    rw [h8.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine ((fderiv ℝ a (e.symm q)).le_opNorm _).trans ?_
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (he' v) (norm_nonneg _)
  have h10 : Integrable fun z => ‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2 :=
    (integrable_norm_sq ha hc 1).1.fun_add ((h6.norm.pow 2).integrable_of_hasCompactSupport
      ((hc.fderiv ℝ).mono fun z hz h' => hz (by simp [h'])))
  have h11 : Integrable fun q => 4 * (‖a (e.symm q)‖ ^ 2 + ‖fderiv ℝ a (e.symm q)‖ ^ 2) := by
    refine (volume_preserving_equiv_real_prod.integrable_comp_emb
      measurableEquivRealProd.measurableEmbedding).1 ?_
    exact (h10.const_mul 4).congr (.of_forall fun z => by
      show _ = 4 * (‖a (e.symm (e z))‖ ^ 2 + ‖fderiv ℝ a (e.symm (e z))‖ ^ 2)
      rw [e.symm_apply_apply])
  calc ∫ z, ‖fderiv ℝ (fun z => θ (e z)) z‖ ^ 2 * ‖a z‖ ^ 2
      ≤ ∫ z, ‖fderiv ℝ θ (e z)‖ ^ 2 * ‖a (e.symm (e z))‖ ^ 2 := by
        refine integral_mono_of_nonneg (.of_forall fun z => by positivity) ?_
          (.of_forall fun z => ?_)
        · simp only [e.symm_apply_apply]
          have h12 := ha.continuous
          exact (by fun_prop : Continuous fun z => ‖fderiv ℝ θ (e z)‖ ^ 2 * ‖a z‖ ^ 2
            ).integrable_of_hasCompactSupport (hc.mono fun z hz h' => hz (by simp [h']))
        · beta_reduce
          rw [e.symm_apply_apply]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h8 z) 2) (sq_nonneg _)
    _ = ∫ q, ‖fderiv ℝ θ q‖ ^ 2 * ‖a (e.symm q)‖ ^ 2 :=
        hI fun q => ‖fderiv ℝ θ q‖ ^ 2 * ‖a (e.symm q)‖ ^ 2
    _ ≤ η / 4 * ∫ q in thickening (r / 2) (e '' Z),
        (‖a (e.symm q)‖ ^ 2 + ‖fderiv ℝ (fun q => a (e.symm q)) q‖ ^ 2) :=
        h5 _ (ha.comp e.symm.contDiff)
    _ ≤ η / 4 * ∫ q, 4 * (‖a (e.symm q)‖ ^ 2 + ‖fderiv ℝ a (e.symm q)‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← integral_indicator isOpen_thickening.measurableSet]
        refine integral_mono_of_nonneg (.of_forall fun q => indicator_nonneg
          (fun q _ => by positivity) q) h11 (.of_forall fun q =>
            (indicator_le_self' (fun _ _ => by positivity) q).trans ?_)
        have := pow_le_pow_left₀ (norm_nonneg _) (h9 q) 2
        nlinarith [sq_nonneg ‖a (e.symm q)‖]
    _ = η * ∫ z, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2) := by
        rw [integral_const_mul, ← hI fun q => ‖a (e.symm q)‖ ^ 2 + ‖fderiv ℝ a (e.symm q)‖ ^ 2]
        simp only [e.symm_apply_apply]
        ring

/-- **Cut-off functions at points of the page.** Finitely many points of `(0, 1) × ℝ` have a smooth
cut-off function `θ`, zero near the points and one at distances at least `r`, so that the mean of
`(‖dθ‖² + (1 - θ)²) ‖a‖²` is small for all functions `a` with a small image under an operator on a
wide strip. -/
theorem exists_cutoff_wideOperator (d : ℕ) {Z : Set ℂ} (hZ : Z.Finite)
    (hZ1 : ∀ z ∈ Z, z.re ∈ Ioo (0 : ℝ) 1) (A : ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ θ : ℂ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ z, θ z ∈ Icc 0 1) ∧ (∀ z ∈ Z, ∀ᶠ x in 𝓝 z, θ x = 0) ∧
      (∀ z ∉ Metric.thickening r Z, θ z = 1) ∧
      ∀ {α β : ℝ} {m c : Fin d → ℝ × ℝ →ᵇ ℝ}
        {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
        {a : ℂ → EuclideanSpace ℂ (Fin d)}, α ≤ 0 → 1 ≤ β → ‖S‖ ≤ A →
        (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, m j (s, t) = 0 ∧ c j (s, t) = 0) → IsStripTest α β a →
          ∫ z, (‖fderiv ℝ θ z‖ ^ 2 + (1 - θ z) ^ 2) * ‖a z‖ ^ 2 ≤
            ε * ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖wideOperator S m c a z‖ ^ 2 + ‖a z‖ ^ 2) := by
  have hU : IsOpen {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_re
  obtain ⟨δ, hδ, hδU⟩ := hZ.isCompact.exists_cthickening_subset_open hU hZ1
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, ℂ) (n := ⊤)
    (isOpen_thickening (δ := δ) (E := Z)) (isClosed_cthickening (δ := δ / 2) (E := Z))
    (cthickening_subset_thickening' hδ (half_lt_self hδ) Z)
  have hχ' : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 hχ
  have hχU : tsupport χ ⊆ {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1} := by
    rw [tsupport, hχs]
    exact (closure_thickening_subset_cthickening δ Z).trans hδU
  have hχc : HasCompactSupport χ := by
    rw [HasCompactSupport, tsupport, hχs]
    exact hZ.isCompact.cthickening.of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening δ Z)
  obtain ⟨K, hK⟩ := (hχ'.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχc.fderiv ℝ)
  let M := 2 * (1 + (A + 2 * K) ^ 2)
  have hM : 0 < M := by positivity
  have hη : 0 < ε / (3 * (1 + M)) := by positivity
  obtain ⟨ρ, hρ, hρ'⟩ := exists_integral_strips_le d (hZ.image re) hη
  obtain ⟨r', hr', hr1, hr2, hr3⟩ : ∃ r' > 0, r' ≤ r ∧ r' ≤ δ / 2 ∧ r' ≤ ρ :=
    ⟨min r (min (δ / 2) ρ), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨θ, h1, h2, h3, h4, h5⟩ := exists_cutoff d hZ hr' hη
  refine ⟨θ, h1, h2, h3, fun z hz => h4 z fun h => hz (thickening_mono hr1 Z h), ?_⟩
  intro α β m c S a hα hβ hS hmc ha
  let f (z : ℂ) : EuclideanSpace ℂ (Fin d) := χ z • a z
  have hf : ContDiff ℝ ∞ f := hχ'.smul ha.contDiff
  have hfc : HasCompactSupport f := hχc.smul_right
  have hA : 0 ≤ A := (norm_nonneg S).trans hS
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  let W := {z : ℂ | z.re ∈ Icc α β}
  have hW : MeasurableSet W := (isClosed_Icc.preimage continuous_re).measurableSet
  have hUW (z : ℂ) (hz : z ∈ tsupport χ) : z.re ∈ Icc (0 : ℝ) 1 ∧ z ∈ W :=
    have h := hχU hz
    ⟨⟨h.1.le, h.2.le⟩, hα.trans h.1.le, h.2.le.trans hβ⟩
  have hi : Integrable fun z => ‖wideOperator S m c a z‖ ^ 2 + ‖a z‖ ^ 2 :=
    (integrable_norm_wideOperator_sq S m c ha.contDiff ha.hasCompactSupport).fun_add
      (integrable_norm_sq (ha.contDiff.of_le (by simp)) ha.hasCompactSupport 1).1
  have h6 (z : ℂ) : ‖f z‖ ^ 2 ≤
      W.indicator (fun z => ‖wideOperator S m c a z‖ ^ 2 + ‖a z‖ ^ 2) z := by
    by_cases hz : z ∈ tsupport χ
    · rw [indicator_of_mem (hUW z hz).2]
      have h6 : ‖f z‖ ≤ ‖a z‖ := by
        have h7 := hχr ⟨z, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg h7.1]
        exact mul_le_of_le_one_left (norm_nonneg _) h7.2
      have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
      have := sq_nonneg ‖wideOperator S m c a z‖
      linarith
    · rw [show f z = 0 by simp [f, image_eq_zero_of_notMem_tsupport hz], norm_zero,
        zero_pow two_ne_zero]
      exact indicator_nonneg (fun _ _ => by positivity) z
  have h7 (z : ℂ) : ‖fderiv ℝ f z I - I • fderiv ℝ f z 1‖ ^ 2 ≤
      W.indicator (fun z => M * (‖wideOperator S m c a z‖ ^ 2 + ‖a z‖ ^ 2)) z := by
    by_cases hz : z ∈ tsupport χ
    · rw [indicator_of_mem (hUW z hz).2]
      have h7 (v : ℂ) : fderiv ℝ f z v = χ z • fderiv ℝ a z v + fderiv ℝ χ z v • a z := by
        have h7 : HasFDerivAt f _ z := (hχ'.differentiable (by simp) z).hasFDerivAt.smul
          (ha.contDiff.differentiable (by simp) z).hasFDerivAt
        rw [h7.fderiv]
        simp
      have h8 : wideOperator S m c a z =
          fderiv ℝ a z I - I • fderiv ℝ a z 1 + S (z.re, z.im) (a z) := by
        have h8 : wallField m c (z.re, z.im) (a z) = 0 := by
          ext j
          have h8 := hmc j _ (hUW z hz).1 z.im
          rw [wallField_apply, wallMap_apply, h8.1, h8.2]
          simp
        rw [wideOperator, wideField, add_apply, h8, add_zero,
          indicator_of_mem (show z ∈ {z : ℂ | z.re ∈ Icc 0 1} from (hUW z hz).1)]
      have h9 : ‖fderiv ℝ f z I - I • fderiv ℝ f z 1‖ ≤
          ‖wideOperator S m c a z‖ + (A + 2 * K) * ‖a z‖ := by
        have h9 : fderiv ℝ f z I - I • fderiv ℝ f z 1 = χ z • wideOperator S m c a z -
            χ z • S (z.re, z.im) (a z) + fderiv ℝ χ z I • a z - fderiv ℝ χ z 1 • I • a z := by
          rw [h7, h7, h8]
          module
        have h10 := hχr ⟨z, rfl⟩
        have h11 (v : EuclideanSpace ℂ (Fin d)) : ‖χ z • v‖ ≤ ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg h10.1]
          exact mul_le_of_le_one_left (norm_nonneg _) h10.2
        have h12 (v : ℂ) (hv : ‖v‖ = 1) : ‖fderiv ℝ χ z v‖ ≤ K := by
          simpa [hv] using ((fderiv ℝ χ z).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hK z) (norm_nonneg v))
        have h13 : ‖S (z.re, z.im) (a z)‖ ≤ A * ‖a z‖ := (S (z.re, z.im)).le_of_opNorm_le
          ((S.norm_coe_le_norm _).trans hS) _
        have h14 := mul_le_mul_of_nonneg_right (h12 I norm_I) (norm_nonneg (a z))
        have h15 := mul_le_mul_of_nonneg_right (h12 1 norm_one) (norm_nonneg (a z))
        rw [h9]
        refine (norm_sub_le _ _).trans ?_
        have h16 := norm_add_le (χ z • wideOperator S m c a z - χ z • S (z.re, z.im) (a z))
          (fderiv ℝ χ z I • a z)
        have h17 := norm_sub_le (χ z • wideOperator S m c a z) (χ z • S (z.re, z.im) (a z))
        have h18 := h11 (wideOperator S m c a z)
        have h19 := h11 (S (z.re, z.im) (a z))
        rw [norm_smul, norm_smul I, norm_I, one_mul]
        rw [norm_smul (fderiv ℝ χ z I)] at h16
        linarith
      refine (pow_le_pow_left₀ (norm_nonneg _) h9 2).trans ?_
      simp only [M]
      nlinarith [sq_nonneg (‖wideOperator S m c a z‖ - (A + 2 * K) * ‖a z‖), sq_nonneg ‖a z‖,
        mul_nonneg (sq_nonneg (A + 2 * K)) (sq_nonneg ‖wideOperator S m c a z‖)]
    · have h8 : fderiv ℝ f z = 0 :=
        fderiv_of_notMem_tsupport ℝ fun h => hz (tsupport_smul_subset_left χ a h)
      rw [h8, zero_apply, zero_apply, smul_zero, sub_zero, norm_zero, zero_pow two_ne_zero]
      exact indicator_nonneg (fun _ _ => by positivity) z
  have h8 (v : ℂ) := (integrable_norm_sq (hf.of_le (by simp)) hfc v).2
  have h9 := (integrable_norm_sq (hf.of_le (by simp)) hfc 1).1
  set T := ∫ z in W, (‖wideOperator S m c a z‖ ^ 2 + ‖a z‖ ^ 2)
  have h10 : ∫ z, ‖f z‖ ^ 2 ≤ T :=
    (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) (hi.indicator hW)
      (.of_forall h6)).trans_eq (integral_indicator hW)
  have h11 : ∫ z, (‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z I‖ ^ 2) ≤ M * T := by
    rw [integral_norm_fderiv_sq hf hfc, ← integral_const_mul, ← integral_indicator hW]
    exact integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
      ((hi.const_mul M).indicator hW) (.of_forall h7)
  rw [integral_add (h8 1) (h8 I)] at h11
  have h12 := h5 f (hf.of_le (by simp)) hfc
  have hθ (z : ℂ) (hz : z ∉ thickening r' Z) : θ z = 1 ∧ fderiv ℝ θ z = 0 :=
    ⟨h4 z hz, IsLocalMax.fderiv_eq_zero (.of_forall fun x => (h2 x).2.trans_eq (h4 z hz).symm)⟩
  have h13 := hρ' (fun z => (1 - θ z) ^ 2) (fun z => ⟨sq_nonneg _, ?_⟩) (fun z hz => ?_) f
    (hf.of_le (by simp)) hfc
  rotate_left
  · have := h2 z
    exact pow_le_one₀ (by linarith [this.2]) (by linarith [this.1])
  · have h : z ∈ thickening r' Z := by_contra fun h => hz (by simp [hθ z h])
    obtain ⟨w, hw, h⟩ := mem_thickening_iff.1 h
    rw [dist_eq_norm] at h
    exact ⟨w.re, ⟨w, hw, rfl⟩, ((abs_re_le_norm (z - w)).trans_lt h).trans_le hr3⟩
  rw [integral_add h9 (h8 1)] at h13
  have h14 : ∫ z, (‖f z‖ ^ 2 + ‖fderiv ℝ f z‖ ^ 2) ≤ (∫ z, ‖f z‖ ^ 2) +
      2 * ((∫ z, ‖fderiv ℝ f z 1‖ ^ 2) + ∫ z, ‖fderiv ℝ f z I‖ ^ 2) := by
    rw [← integral_add (h8 1) (h8 I), ← integral_const_mul,
      ← integral_add h9 (((h8 1).fun_add (h8 I)).const_mul 2)]
    refine integral_mono_of_nonneg (.of_forall fun z => by positivity)
      (h9.fun_add (((h8 1).fun_add (h8 I)).const_mul 2)) (.of_forall fun z => ?_)
    have h15 : ‖fderiv ℝ f z‖ ≤ ‖fderiv ℝ f z 1‖ + ‖fderiv ℝ f z I‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have h16 : fderiv ℝ f z v = v.re • fderiv ℝ f z 1 + v.im • fderiv ℝ f z I := by
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        simp
      rw [h16, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, mul_comm]
      · exact mul_le_mul_of_nonneg_left (abs_re_le_norm v) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_left (abs_im_le_norm v) (norm_nonneg _)
    have := pow_le_pow_left₀ (norm_nonneg _) h15 2
    nlinarith [sq_nonneg (‖fderiv ℝ f z 1‖ - ‖fderiv ℝ f z I‖)]
  have h15 : ∫ z, (‖fderiv ℝ θ z‖ ^ 2 + (1 - θ z) ^ 2) * ‖a z‖ ^ 2 ≤
      (∫ z, ‖fderiv ℝ θ z‖ ^ 2 * ‖f z‖ ^ 2) + ∫ z, (1 - θ z) ^ 2 * ‖f z‖ ^ 2 := by
    have h16 (g : ℂ → ℝ) (hg : Continuous g) : Integrable fun z => g z ^ 2 * ‖f z‖ ^ 2 :=
      ((hg.pow 2).mul (hf.continuous.norm.pow 2)).integrable_of_hasCompactSupport
        (hfc.mono fun z hz h => hz (by simp [h]))
    rw [← integral_add (h16 (fun z => ‖fderiv ℝ θ z‖) (h1.continuous_fderiv (by simp)).norm)
      (h16 (fun z => 1 - θ z) (continuous_const.sub h1.continuous))]
    refine (integral_congr_ae (.of_forall fun z => ?_)).le
    by_cases hz : z ∈ thickening r' Z
    · have h17 : χ z = 1 := (hχ1 z).1 (thickening_subset_cthickening_of_le hr2 Z hz)
      simp only [f, h17, one_smul]
      ring
    · simp [hθ z hz]
  have hX := integral_nonneg (μ := volume) (f := fun z => ‖f z‖ ^ 2) fun z => sq_nonneg _
  have hY (v : ℂ) := integral_nonneg (μ := volume) (f := fun z => ‖fderiv ℝ f z v‖ ^ 2)
    fun z => sq_nonneg _
  calc ∫ z, (‖fderiv ℝ θ z‖ ^ 2 + (1 - θ z) ^ 2) * ‖a z‖ ^ 2
      ≤ ε / (3 * (1 + M)) * (3 * ((∫ z, ‖f z‖ ^ 2) + ((∫ z, ‖fderiv ℝ f z 1‖ ^ 2) +
        ∫ z, ‖fderiv ℝ f z I‖ ^ 2))) := by
        refine h15.trans ((add_le_add h12 h13).trans ?_)
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hη.le
        linarith [hY 1, hY I]
    _ ≤ ε / (3 * (1 + M)) * (3 * (T + M * T)) := by gcongr
    _ = ε * T := by field_simp

end FloerAnalysis
