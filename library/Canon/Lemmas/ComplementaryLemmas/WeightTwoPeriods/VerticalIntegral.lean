import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.PrimitiveFamily

/-!
# Primitives of weight two forms as integrals along vertical half lines

For a function `h` on the upper half plane with a decaying primitive, the integral of `h` from `i∞`
straight down to `z` is that primitive.  If the translate `h ∣[2] S` has a decaying primitive too,
then `h` is integrable along the whole imaginary axis, and the primitives of `h` at `-1 / z` and of
`h ∣[2] S` at `z` differ by the integral of `h` from `i∞` to `0`.

## Main results

* `ComplementaryLemmas.Haberland.HasDecayingPrimitive.verticalIntegral_neg_inv`
-/

open Complex Filter Function Set MeasureTheory
open UpperHalfPlane hiding I
open scoped Topology Real ComplexConjugate MatrixGroups ModularForm

noncomputable section

namespace ComplementaryLemmas.Haberland

/-- The integral of `h` from `i∞` straight down to `z`, that is `-i ∫₀^∞ h (z + it) dt`. -/
def verticalIntegral (h : ℍ → ℂ) (z : ℂ) : ℂ :=
  -I * ∫ t in Ioi (0 : ℝ), h (ofComplex (z + t * I))

/-- The function `h` on the upper half plane has a holomorphic primitive that decays at `i∞`. -/
def HasDecayingPrimitive (h : ℍ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, IsDecaying F ∧ ∀ z : ℂ, 0 < z.im → HasDerivAt F (h (ofComplex z)) z

/-- Decay depends only on the values on the upper half plane. -/
theorem IsDecaying.congr {F G : ℂ → ℂ} (hF : IsDecaying F)
    (h : ∀ z : ℂ, 0 < z.im → G z = F z) : IsDecaying G where
  differentiableOn := hF.differentiableOn.congr fun z hz ↦ h z hz
  exists_bound a ha := by
    obtain ⟨c, hc, C, hC, hb⟩ := hF.exists_bound a ha
    exact ⟨c, hc, C, hC, fun z hz ↦ by rw [h z (ha.trans_le hz)]; exact hb z hz⟩

/-- A decaying function is integrable along each vertical half line in the upper half plane. -/
theorem IsDecaying.integrableOn_vertical_line {F : ℂ → ℂ} (hF : IsDecaying F) {z : ℂ}
    (hz : 0 < z.im) : IntegrableOn (fun t : ℝ ↦ F (z + t * I)) (Ioi 0) := by
  obtain ⟨c, hc, C, hC, h⟩ := hF.exists_bound z.im hz
  refine ((exp_neg_integrableOn_Ioi 0 hc).const_mul C).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine hF.differentiableOn.continuousOn.comp (by fun_prop) fun t ht ↦ ?_
    have := mem_Ioi.1 ht
    change 0 < (z + t * I).im
    simp
    linarith
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦ ?_)
    have ht' := mem_Ioi.1 ht
    refine (h _ (by simp; linarith)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
    simp
    nlinarith

namespace HasDecayingPrimitive

variable {h : ℍ → ℂ}

/-- The integral from `i∞` is the decaying primitive. -/
theorem verticalIntegral_eq {F : ℂ → ℂ} (hF : IsDecaying F)
    (hF' : ∀ z : ℂ, 0 < z.im → HasDerivAt F (h (ofComplex z)) z) {z : ℂ} (hz : 0 < z.im) :
    verticalIntegral h z = F z := by
  have him {t : ℝ} (ht : 0 ≤ t) : 0 < (z + t * I).im := by simp; linarith
  have hline (t : ℝ) : HasDerivAt (fun t : ℝ ↦ z + t * I) I t := by
    simpa using! ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add z
  have hint : IntegrableOn (fun t : ℝ ↦ I * deriv F (z + t * I)) (Ioi 0) :=
    (hF.deriv.integrableOn_vertical_line hz).const_mul I
  have h1 : ∫ t in Ioi (0 : ℝ), I * h (ofComplex (z + t * I)) = 0 - F (z + (0 : ℝ) * I) := by
    refine integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun t : ℝ ↦ F (z + t * I)) (fun t ht ↦ ?_)
      ?_ (hF.tendsto_vertical z)
    · exact (hF' _ (him ht)).scomp t (hline t)
    · refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      simp only [(hF' _ (him (mem_Ioi.1 ht).le)).deriv]
  rw [integral_const_mul, ofReal_zero, zero_mul, add_zero] at h1
  rw [verticalIntegral, neg_mul, h1]
  ring

/-- The integral from `i∞` decays at `i∞`. -/
theorem isDecaying (hh : HasDecayingPrimitive h) : IsDecaying (verticalIntegral h) := by
  obtain ⟨F, hF, hF'⟩ := hh
  exact hF.congr fun z hz ↦ verticalIntegral_eq hF hF' hz

/-- The integral from `i∞` is a primitive. -/
theorem hasDerivAt (hh : HasDecayingPrimitive h) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (verticalIntegral h) (h (ofComplex z)) z := by
  obtain ⟨F, hF, hF'⟩ := hh
  refine (hF' z hz).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_im_pos.mem_nhds hz] with w hw using verticalIntegral_eq hF hF' hw

end HasDecayingPrimitive

/-- The reflection `z ↦ -1 / z` preserves the upper half plane. -/
theorem neg_inv_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-z⁻¹).im := by
  rw [← inv_neg]
  exact im_inv_neg_coe_pos ⟨z, hz⟩

/-- The translate of a weight two form by `S` in terms of complex numbers. -/
theorem slash_S_apply (h : ℍ → ℂ) {z : ℂ} (hz : 0 < z.im) :
    (h ∣[(2 : ℤ)] ModularGroup.S) (ofComplex z) = h (ofComplex (-z⁻¹)) / z ^ 2 := by
  rw [ModularForm.SL_slash_apply, ofComplex_apply_of_im_pos hz,
    ofComplex_apply_of_im_pos (neg_inv_im_pos hz), modular_S_smul, ModularGroup.denom_S, zpow_neg,
    div_eq_mul_inv]
  simp only [inv_neg]
  norm_cast

/-- The translate of a weight two form by `T` in terms of complex numbers. -/
theorem slash_T_apply (h : ℍ → ℂ) {z : ℂ} (hz : 0 < z.im) :
    (h ∣[(2 : ℤ)] ModularGroup.T) (ofComplex z) = h (ofComplex (z + 1)) := by
  have h1 : 0 < (z + 1).im := by simpa using hz
  have h2 : (1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ) = ⟨z + 1, h1⟩ := by
    ext1
    simp [add_comm]
  have h3 : denom ModularGroup.T ((⟨z, hz⟩ : ℍ) : ℂ) = 1 := by
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.T]
  rw [ModularForm.SL_slash_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos h1,
    modular_T_smul, h2, h3, one_zpow, mul_one]

namespace HasDecayingPrimitive

variable {h : ℍ → ℂ}

/-- The primitive of `h` at `z + 1` is the primitive of the translate by `T` at `z`. -/
theorem verticalIntegral_add_one (hh : HasDecayingPrimitive h)
    (hT : HasDecayingPrimitive (h ∣[(2 : ℤ)] ModularGroup.T)) {z : ℂ} (hz : 0 < z.im) :
    verticalIntegral h (z + 1) = verticalIntegral (h ∣[(2 : ℤ)] ModularGroup.T) z := by
  refine IsDecaying.eq_of_hasDerivAt (F := fun z ↦ verticalIntegral h (z + 1)) ?_ hT.isDecaying
    (fun w hw ↦ ?_) (fun w hw ↦ hT.hasDerivAt hw) hz
  · simpa using hh.isDecaying.comp_add_real 1
  · rw [slash_T_apply h hw]
    exact (hh.hasDerivAt (z := w + 1) (by simpa using hw)).comp_add_const w 1

/-- If `h` and its translate by `S` have decaying primitives, then `h` is integrable along the
imaginary axis. -/
theorem integrableOn_imaginaryAxis (hh : HasDecayingPrimitive h)
    (hS : HasDecayingPrimitive (h ∣[(2 : ℤ)] ModularGroup.S)) :
    IntegrableOn (fun t : ℝ ↦ h (ofComplex (t * I))) (Ioi 0) := by
  have him {t : ℝ} (ht : 0 < t) : 0 < (t * I : ℂ).im := by simpa using ht
  have hcont : ContinuousOn (fun t : ℝ ↦ h (ofComplex (t * I))) (Ioi 0) := by
    refine (hh.isDecaying.deriv.differentiableOn.continuousOn.comp
      (f := fun t : ℝ ↦ (t * I : ℂ)) (by fun_prop) fun t ht ↦ him ht).congr fun t ht ↦ ?_
    exact (hh.hasDerivAt (him ht)).deriv.symm
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · obtain ⟨c, hc, C, hC, hb⟩ := hS.isDecaying.deriv.exists_bound 1 one_pos
    refine (integrable_const (C * (2 / c ^ 2))).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦ ?_)
    have ht0 : 0 < t := ht.1
    have h1 : 0 < ((t⁻¹ : ℝ) * I : ℂ).im := him (inv_pos.2 ht0)
    have h2 := slash_S_apply h h1
    have h3 : -((t⁻¹ : ℝ) * I : ℂ)⁻¹ = t * I := by
      rw [mul_inv, inv_I, ofReal_inv, inv_inv, mul_neg, neg_neg]
    rw [h3, eq_div_iff (pow_ne_zero 2 (mul_ne_zero (by simpa using ht0.ne') I_ne_zero))] at h2
    have h4 : ‖(h ∣[(2 : ℤ)] ModularGroup.S) (ofComplex ((t⁻¹ : ℝ) * I))‖ ≤
        C * Real.exp (-(c * t⁻¹)) := by
      rw [← (hS.hasDerivAt h1).deriv]
      refine (hb _ (by simpa using (one_le_inv₀ ht0).2 ht.2)).trans_eq ?_
      simp
    have h5 : (c * t⁻¹) ^ 2 / 2 ≤ Real.exp (c * t⁻¹) := by
      simpa using Real.pow_div_factorial_le_exp (c * t⁻¹) (by positivity) 2
    rw [← h2, norm_mul, norm_pow, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg
      (inv_pos.2 ht0).le]
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    calc t⁻¹ ^ 2 = (c * t⁻¹) ^ 2 / 2 * (2 / c ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)
  · obtain ⟨c, hc, C, hC, hb⟩ := hh.isDecaying.deriv.exists_bound 1 one_pos
    refine ((exp_neg_integrableOn_Ioi 1 hc).const_mul C).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦ ?_)
    have ht1 : 1 < t := ht
    rw [← (hh.hasDerivAt (him (one_pos.trans ht1))).deriv]
    exact (hb _ (by simpa using ht1.le)).trans_eq (by simp)

/-- **The constant of the reflection.**  The primitives of `h` at `-1 / z` and of the translate by
`S` at `z` differ by the integral of `h` from `i∞` to `0`. -/
theorem verticalIntegral_neg_inv (hh : HasDecayingPrimitive h)
    (hS : HasDecayingPrimitive (h ∣[(2 : ℤ)] ModularGroup.S)) {z : ℂ} (hz : 0 < z.im) :
    verticalIntegral h (-z⁻¹) =
      verticalIntegral (h ∣[(2 : ℤ)] ModularGroup.S) z + verticalIntegral h 0 := by
  have him {t : ℝ} (ht : 0 < t) : 0 < (t * I : ℂ).im := by simpa using ht
  -- the difference does not depend on the point
  have hconst {w : ℂ} (hw : 0 < w.im) :
      verticalIntegral h (-w⁻¹) - verticalIntegral (h ∣[(2 : ℤ)] ModularGroup.S) w =
        verticalIntegral h (-z⁻¹) - verticalIntegral (h ∣[(2 : ℤ)] ModularGroup.S) z := by
    refine sub_eq_sub_of_hasDerivAt (F := fun w ↦ verticalIntegral h (-w⁻¹)) (fun u hu ↦ ?_)
      (fun u hu ↦ hS.hasDerivAt hu) hw hz
    have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
    refine ((hh.hasDerivAt (neg_inv_im_pos hu)).comp u (hasDerivAt_inv hu0).neg).congr_deriv ?_
    rw [slash_S_apply h hu, neg_neg, div_eq_mul_inv]
  set k := verticalIntegral h (-z⁻¹) - verticalIntegral (h ∣[(2 : ℤ)] ModularGroup.S) z with hk
  -- the primitive along the imaginary axis, with its limit at `0`
  have h1 : ∫ t in Ioi (0 : ℝ), I * h (ofComplex (t * I)) = 0 - k := by
    have h2 := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
      (f := fun t : ℝ ↦ if t = 0 then k else verticalIntegral h (t * I))
      (f' := fun t : ℝ ↦ I * h (ofComplex (t * I))) ?_ (fun t ht ↦ ?_)
      ((hh.integrableOn_imaginaryAxis hS).const_mul I) ?_
    · simpa using h2
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, if_pos rfl]
      have h3 : Tendsto (fun t : ℝ ↦ verticalIntegral (h ∣[(2 : ℤ)] ModularGroup.S)
          ((t⁻¹ : ℝ) * I) + k) (𝓝[>] 0) (𝓝 (0 + k)) := by
        refine Tendsto.add_const k ?_
        refine ((hS.isDecaying.tendsto_vertical 0).comp tendsto_inv_nhdsGT_zero).congr fun t ↦ ?_
        rw [comp_apply, zero_add]
      rw [zero_add] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      have h4 := hconst (him (inv_pos.2 ht0))
      rw [mul_inv, inv_I, ofReal_inv, inv_inv, mul_neg, neg_neg] at h4
      rw [if_neg ht0.ne', ofReal_inv, ← h4]
      ring
    · have ht0 : 0 < t := ht
      have h3 : HasDerivAt (fun t : ℝ ↦ (t * I : ℂ)) I t := by
        simpa using! (hasDerivAt_id t).ofReal_comp.mul_const I
      refine ((hh.hasDerivAt (him ht0)).scomp t h3).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht0] with w hw
      rw [if_neg (mem_Ioi.1 hw).ne', comp_apply]
    · refine Tendsto.congr' ?_ (hh.isDecaying.tendsto_vertical 0)
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [if_neg ht.ne', zero_add]
  rw [integral_const_mul] at h1
  have h2 : verticalIntegral h 0 = k := by
    simp only [verticalIntegral, zero_add, neg_mul, h1]
    ring
  rw [h2, hk]
  ring

end HasDecayingPrimitive

end ComplementaryLemmas.Haberland
