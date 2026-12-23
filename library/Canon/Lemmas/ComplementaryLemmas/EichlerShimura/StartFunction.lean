import Canon.Lemmas.ComplementaryLemmas.EichlerShimura.Harmonic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.NumberTheory.Modular

/-!
# A function with given periods and finite energy

Let `p` be a function on `SL(2, ℤ)` with `p (g T) = p g = p (-g)`. We construct a smooth function on
the upper half plane that is equal to `p g` near the cusp `g ∞`. If `p (γ g) = p g + u γ` for `γ` in
a subgroup `Γ` of finite index, then this function has the periods `u` and finite energy over
`Γ \ ℍ`.

## Main results

* `ComplementaryLemmas.EichlerShimura.exists_hasPeriods_memLp`
-/

open UpperHalfPlane hiding I
open Complex MeasureTheory Set Filter Topology ModularGroup Matrix.SpecialLinearGroup
open scoped ContDiff ComplexConjugate MatrixGroups ENNReal Modular

noncomputable section

namespace ComplementaryLemmas.EichlerShimura

attribute [local instance] countable_SL measurableConstSMul_SL smulInvariantMeasure_SL
  properlyDiscontinuousSMul_SL

/-- A smooth function that is positive for `|re z| < 1`, `im z > 1 / 2` and zero elsewhere. -/
def bump (z : ℂ) : ℝ :=
  Real.smoothTransition (1 - z.re ^ 2) * Real.smoothTransition (z.im - 1 / 2)

/-- The function is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (reCLM.contDiff.pow 2))).mul
    (Real.smoothTransition.contDiff.comp (imCLM.contDiff.sub contDiff_const))

/-- The function is not negative. -/
theorem bump_nonneg (z : ℂ) : 0 ≤ bump z :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The function is positive for `|re z| < 1`, `im z > 1 / 2`. -/
theorem bump_pos {z : ℂ} (h1 : z.re ^ 2 < 1) (h2 : 1 / 2 < z.im) : 0 < bump z :=
  mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
    (Real.smoothTransition.pos_of_pos (by linarith))

/-- The function is zero except for `|re z| < 1`, `im z > 1 / 2`. -/
theorem of_bump_ne_zero {z : ℂ} (h : bump z ≠ 0) : z.re ^ 2 < 1 ∧ 1 / 2 < z.im := by
  rw [bump, mul_ne_zero_iff, Ne, Ne, Real.smoothTransition.zero_iff_nonpos,
    Real.smoothTransition.zero_iff_nonpos] at h
  exact ⟨by linarith [not_le.1 h.1], by linarith [not_le.1 h.2]⟩

/-- If the lower left entry is not zero, then the imaginary part of `γ z` is at most `1 / im z`. -/
theorem im_smul_le_inv {γ : SL(2, ℤ)} (h : γ 1 0 ≠ 0) (z : ℍ) : (γ • z).im ≤ 1 / z.im := by
  have h1 : (1 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 := by
    exact_mod_cast Int.one_le_abs h |>.trans' le_rfl |> fun h ↦ (sq_abs (γ 1 0)) ▸ one_le_pow₀ h
  have h2 : z.im ^ 2 ≤ normSq (denom γ z) := by
    rw [ModularGroup.denom_apply, normSq_apply]
    simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, coe_re, coe_im]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg z.im), sq_nonneg (γ 1 0 * z.re + γ 1 1)]
  rw [ModularGroup.im_smul_eq_div_normSq, div_le_div_iff₀ (by nlinarith [z.im_pos]) z.im_pos]
  nlinarith

/-- The imaginary part of `γ z` is bounded for `γ` in `SL(2, ℤ)`. -/
theorem im_smul_le (γ : SL(2, ℤ)) (z : ℍ) : (γ • z).im ≤ z.im + 1 / z.im := by
  have h0 := z.im_pos
  have h1 : 0 < 1 / z.im := by positivity
  by_cases h : γ 1 0 = 0
  · obtain ⟨n, hn⟩ := exists_eq_T_zpow_of_c_eq_zero h
    rw [hn, im_T_zpow_smul]
    linarith
  · linarith [im_smul_le_inv h z]

/-- Near each point only finitely many translates are not zero. -/
theorem exists_finset_translate_bump_eq_zero (z : ℍ) :
    ∃ F : Finset SL(2, ℤ), ∀ᶠ v in 𝓝 (z : ℂ), ∀ γ ∉ F, translate γ bump v = 0 := by
  obtain ⟨K, hK, hKz⟩ := exists_compact_mem_nhds z
  obtain ⟨B, hB⟩ := hK.bddAbove_image (f := fun v : ℍ ↦ v.im + 1 / v.im)
    (UpperHalfPlane.continuous_im.add (continuous_const.div UpperHalfPlane.continuous_im
      fun v ↦ v.im_pos.ne')).continuousOn
  have hL : IsCompact (UpperHalfPlane.coe ⁻¹' (Icc (-1) 1 ×ℂ Icc (1 / 2) B)) := by
    refine isOpenEmbedding_coe.isInducing.isCompact_preimage_iff ?_ |>.2
      (isCompact_Icc.reProdIm isCompact_Icc)
    exact fun v hv ↦ ⟨⟨v, (by norm_num : (0 : ℝ) < 1 / 2).trans_le hv.2.1⟩, rfl⟩
  have hF := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := SL(2, ℤ)) hK hL
  refine ⟨hF.toFinset, ?_⟩
  filter_upwards [isOpenEmbedding_coe.isOpenMap.image_mem_nhds hKz]
  rintro _ ⟨v, hv, rfl⟩ γ hγ
  by_contra h0
  refine hγ (hF.mem_toFinset.2 ⟨_, ⟨v, hv, rfl⟩, ?_⟩)
  rw [translate, ofComplex_apply] at h0
  obtain ⟨h1, h2⟩ := of_bump_ne_zero h0
  exact ⟨abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h1.le), h2.le,
    (im_smul_le γ v).trans (hB ⟨v, hv, rfl⟩)⟩

/-- The sum of the translates with given coefficients. -/
def weightedSum (a : SL(2, ℤ) → ℝ) (z : ℂ) : ℝ := ∑' γ, a γ * translate γ bump z

/-- Near each point the sum of the translates is a finite sum. -/
theorem exists_weightedSum_eventuallyEq (z : ℍ) : ∃ F : Finset SL(2, ℤ), ∀ a,
    weightedSum a =ᶠ[𝓝 (z : ℂ)] fun v ↦ ∑ γ ∈ F, a γ * translate γ bump v := by
  obtain ⟨F, hF⟩ := exists_finset_translate_bump_eq_zero z
  refine ⟨F, fun a ↦ hF.mono fun v hv ↦ ?_⟩
  exact tsum_eq_sum fun γ hγ ↦ by rw [hv γ hγ, mul_zero]

/-- The sum of the translates is smooth. -/
theorem contDiffOn_weightedSum (a : SL(2, ℤ) → ℝ) :
    ContDiffOn ℝ ∞ (weightedSum a) upperHalfPlaneSet := fun z hz ↦ by
  obtain ⟨F, h⟩ := exists_weightedSum_eventuallyEq ⟨z, hz⟩
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_ (h a))
  exact ContDiffAt.sum fun γ _ ↦ contDiffAt_const.mul (contDiffAt_translate γ contDiff_bump ⟨z, hz⟩)

/-- The sum of the translates at `g z`. -/
theorem weightedSum_smul (a : SL(2, ℤ) → ℝ) (g : SL(2, ℤ)) (z : ℍ) :
    weightedSum a (g • z : ℍ) = weightedSum (fun γ ↦ a (γ * g⁻¹)) z := by
  refine Eq.trans (tsum_congr fun γ ↦ ?_)
    ((Equiv.mulRight g).tsum_eq fun γ ↦ a (γ * g⁻¹) * translate γ bump z)
  simp only [translate, ofComplex_apply, Equiv.coe_mulRight, mul_smul, mul_inv_cancel_right]

/-- If the coefficients are constant where the translates are not zero, then the sum is a multiple
of the sum without coefficients. -/
theorem weightedSum_eq_mul {a : SL(2, ℤ) → ℝ} {c : ℝ} {z : ℍ}
    (h : ∀ γ, translate γ bump z ≠ 0 → a γ = c) : weightedSum a z = c * weightedSum 1 z := by
  rw [weightedSum, weightedSum, ← tsum_mul_left]
  refine tsum_congr fun γ ↦ ?_
  by_cases h0 : translate γ bump z = 0
  · simp [h0]
  · rw [h γ h0, Pi.one_apply, one_mul]

/-- The sum of the translates without coefficients is positive. -/
theorem weightedSum_one_pos (z : ℍ) : 0 < weightedSum 1 z := by
  obtain ⟨g, hg⟩ := exists_smul_mem_fd z
  obtain ⟨F, hF⟩ := exists_finset_translate_bump_eq_zero z
  have h := hF.self_of_nhds
  have h1 (γ : SL(2, ℤ)) : 0 ≤ translate γ bump z := bump_nonneg _
  have h2 : 0 < translate g bump z := by
    have h3 := three_le_four_mul_im_sq_of_mem_fd hg
    have h4 := abs_le.1 hg.2
    rw [translate, ofComplex_apply]
    exact bump_pos (by rw [coe_re]; nlinarith) (by rw [coe_im]; nlinarith [(g • z).im_pos])
  simp only [weightedSum, Pi.one_apply, one_mul]
  exact (summable_of_ne_finset_zero h).tsum_pos h1 g h2

/-- An element of `SL(2, ℤ)` with lower left entry zero is a power of `T` up to sign. -/
theorem exists_eq_T_zpow_or_neg {γ : SL(2, ℤ)} (h : γ 1 0 = 0) :
    ∃ n : ℤ, γ = T ^ n ∨ γ = -T ^ n := by
  have h1 := γ.det_coe
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at h1
  obtain ⟨h2, h3⟩ | ⟨h2, h3⟩ := Int.mul_eq_one_iff_eq_one_or_neg_one.1 h1
  · refine ⟨γ 0 1, Or.inl ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_T_zpow, h, h2, h3]
  · refine ⟨-γ 0 1, Or.inr ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_T_zpow, h, h2, h3]

section

variable {p : SL(2, ℤ) → ℝ} (hT : ∀ g, p (g * T) = p g) (hneg : ∀ g, p (-g) = p g)

/-- The smooth function that is equal to `p g` near the cusp `g ∞`. -/
def startFunction (p : SL(2, ℤ) → ℝ) (z : ℂ) : ℝ :=
  weightedSum (fun γ ↦ p γ⁻¹) z / weightedSum 1 z

/-- The value at `g z`. -/
theorem startFunction_smul (p : SL(2, ℤ) → ℝ) (g : SL(2, ℤ)) (z : ℍ) :
    startFunction p (g • z : ℍ) = weightedSum (fun γ ↦ p (g * γ⁻¹)) z / weightedSum 1 z := by
  simp only [startFunction, weightedSum_smul, mul_inv_rev, inv_inv]
  rfl

include hT hneg in
/-- The function is constant near each cusp. -/
theorem startFunction_smul_eq (g : SL(2, ℤ)) {z : ℍ} (hz : 2 < z.im) :
    startFunction p (g • z : ℍ) = p g := by
  rw [startFunction_smul, weightedSum_eq_mul (c := p g) fun γ hγ ↦ ?_,
    mul_div_cancel_right₀ _ (weightedSum_one_pos z).ne']
  have hTn (n : ℤ) : p (g * T ^ n) = p g := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, ← mul_assoc, hT, ih]
    | pred n ih => rw [← ih, ← hT, mul_assoc, ← zpow_add_one, sub_add_cancel]
  have hc : γ 1 0 = 0 := by
    by_contra h0
    rw [translate, ofComplex_apply] at hγ
    have h1 := (of_bump_ne_zero hγ).2.trans_le (im_smul_le_inv h0 z)
    rw [div_lt_div_iff₀ two_pos z.im_pos] at h1
    linarith
  obtain ⟨n, rfl | rfl⟩ := exists_eq_T_zpow_or_neg hc
  · rw [← zpow_neg, hTn]
  · rw [inv_neg, ← zpow_neg, mul_neg, hneg, hTn]

variable {Γ : Subgroup SL(2, ℤ)} {u : SL(2, ℤ) → ℝ} {ν : Measure ℍ}

/-- The periods of the function. -/
theorem hasPeriods_startFunction (hu : ∀ γ ∈ Γ, ∀ g, p (γ * g) = p g + u γ) :
    HasPeriods Γ u (startFunction p) where
  contDiffOn := (contDiffOn_weightedSum _).div (contDiffOn_weightedSum _) fun z hz ↦
    (weightedSum_one_pos ⟨z, hz⟩).ne'
  smul γ hγ z := by
    have h0 := (weightedSum_one_pos z).ne'
    obtain ⟨F, hF⟩ := exists_weightedSum_eventuallyEq z
    have h1 (a) := (hF a).self_of_nhds
    rw [startFunction_smul, startFunction, div_add' _ _ _ h0]
    congr 1
    simp only [h1, hu γ hγ, add_mul, Finset.sum_add_distrib, Pi.one_apply, one_mul,
      Finset.mul_sum]

/-- The norm of the hyperbolic gradient of a function with constant periods is invariant. -/
theorem HasPeriods.enorm_hgrad_smul {w : ℂ → ℝ} (hw : HasPeriods Γ u w) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ)
    (z : ℍ) : ‖hgrad w (γ • z)‖ₑ = ‖hgrad w z‖ₑ := by
  have h0 : ‖denom γ z‖ ≠ 0 := norm_ne_zero_iff.2 (denom_ne_zero _ z)
  rw [hgrad_smul (hw.differentiableAt _), hw.hgrad_translate hγ, ← ofReal_norm, ← ofReal_norm,
    norm_mul, norm_div, norm_conj, div_self h0, mul_one]

/-- A function with constant periods has finite energy if its gradient vanishes outside the
translates of a compact set. -/
theorem HasPeriods.memLp_hgrad (hν : IsQuotientMeasure Γ volume ν) {w : ℂ → ℝ}
    (hw : HasPeriods Γ u w) {L : Set ℍ} (hL : IsCompact L)
    (h : ∀ z, hgrad w z ≠ 0 → ∃ γ ∈ Γ, γ • z ∈ L) : MemLp (hgrad w) 2 ν := by
  have hcont := hw.continuous_hgrad
  have hm : Measurable fun z ↦ ‖hgrad w z‖ₑ ^ 2 := hcont.measurable.enorm.pow_const 2
  have h2 (μ : Measure ℍ) : MemLp (hgrad w) 2 μ ↔ ∫⁻ z, ‖hgrad w z‖ₑ ^ 2 ∂μ < ⊤ := by
    rw [← eLpNorm_two_sq, ENNReal.pow_lt_top_iff]
    exact ⟨fun h ↦ Or.inl h.2, fun h ↦ ⟨hcont.aestronglyMeasurable, h.resolve_right two_ne_zero⟩⟩
  rw [h2]
  calc ∫⁻ z, ‖hgrad w z‖ₑ ^ 2 ∂ν
      ≤ ∫⁻ z, ∑' γ : Γ, L.indicator (fun z ↦ ‖hgrad w z‖ₑ ^ 2) (γ • z) ∂ν := by
        refine lintegral_mono fun z ↦ ?_
        by_cases h0 : hgrad w z = 0
        · simp [h0]
        · obtain ⟨γ, hγ, hz⟩ := h z h0
          refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (⟨γ, hγ⟩ : Γ))
          rw [indicator_of_mem (show (⟨γ, hγ⟩ : Γ) • z ∈ L from hz)]
          exact congrArg (· ^ 2) (hw.enorm_hgrad_smul hγ z).symm
    _ = ∫⁻ z in L, ‖hgrad w z‖ₑ ^ 2 := by
        rw [hν.lintegral_tsum _ (hm.indicator hL.measurableSet),
          lintegral_indicator hL.measurableSet]
    _ < ⊤ := by
        rw [← h2]
        obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hcont.continuousOn
        have : IsFiniteMeasure ((volume : Measure ℍ).restrict L) :=
          ⟨by simpa using hL.measure_lt_top⟩
        exact MemLp.of_bound hcont.aestronglyMeasurable C
          ((ae_restrict_mem hL.measurableSet).mono hC)

/-- **A function with given periods and finite energy.** If `p (g T) = p g = p (-g)` and
`p (γ g) = p g + u γ` for `γ` in a subgroup of finite index, then there is a smooth function on the
upper half plane with periods `u` and finite energy over the quotient. -/
theorem exists_hasPeriods_memLp [Γ.FiniteIndex] (hν : IsQuotientMeasure Γ volume ν)
    (hT : ∀ g, p (g * T) = p g) (hneg : ∀ g, p (-g) = p g)
    (hu : ∀ γ ∈ Γ, ∀ g, p (γ * g) = p g + u γ) :
    ∃ w, HasPeriods Γ u w ∧ MemLp (hgrad w) 2 ν := by
  have hw := hasPeriods_startFunction hu
  have hK : IsCompact (UpperHalfPlane.coe ⁻¹' (Icc (-1) 1 ×ℂ Icc (1 / 2) 2)) := by
    refine isOpenEmbedding_coe.isInducing.isCompact_preimage_iff ?_ |>.2
      (isCompact_Icc.reProdIm isCompact_Icc)
    exact fun v hv ↦ ⟨⟨v, (by norm_num : (0 : ℝ) < 1 / 2).trans_le hv.2.1⟩, rfl⟩
  refine ⟨_, hw, hw.memLp_hgrad hν (L := ⋃ q : SL(2, ℤ) ⧸ Γ, (q.out⁻¹ • ·) ''
    (UpperHalfPlane.coe ⁻¹' (Icc (-1) 1 ×ℂ Icc (1 / 2) 2)))
    (isCompact_iUnion fun q ↦ hK.image (continuous_const_smul (mapGL ℝ q.out⁻¹))) fun z hz ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_smul_mem_fd z
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Γ g
  refine ⟨h⁻¹, Γ.inv_mem h.2, mem_iUnion.2 ⟨g, g • z, ⟨abs_le.1 (hg.2.trans (by norm_num)), ?_, ?_⟩,
    by simp [hh, mul_smul]⟩⟩
  · rw [coe_im]
    nlinarith [three_le_four_mul_im_sq_of_mem_fd hg, (g • z).im_pos]
  · by_contra h2
    refine hz ?_
    have h3 : startFunction p =ᶠ[𝓝 (z : ℂ)] fun _ ↦ p g⁻¹ := by
      have h4 : {v : ℍ | 2 < (g • v).im} ∈ 𝓝 z :=
        (isOpen_lt continuous_const (UpperHalfPlane.continuous_im.comp
          (continuous_const_smul (mapGL ℝ g)))).mem_nhds (not_le.1 h2)
      filter_upwards [isOpenEmbedding_coe.isOpenMap.image_mem_nhds h4]
      rintro _ ⟨v, hv, rfl⟩
      have h5 := startFunction_smul_eq hT hneg g⁻¹ hv
      rwa [inv_smul_smul] at h5
    have h6 : grad (startFunction p) z = 0 :=
      grad_eq_of_forall fun v ↦ by rw [h3.fderiv_eq]; simp
    rw [hgrad, h6, mul_zero]

end

end ComplementaryLemmas.EichlerShimura
