import Canon.Lemmas.ComplementaryLemmas.SymSquare.GammaFour
import Canon.Lemmas.ComplementaryLemmas.SymSquare.ThetaSeries
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.ModularForms.Basic

/-!
# A cusp form of weight 2 and level 32

The product of the odd theta series and an even one at `8τ` is a cusp form of weight 2 for `Γ₀(32)`.

## Main definitions

* `ComplementaryLemmas.CMForm.form`: the cusp form of weight 2 for `Γ₀(32)`.
-/

open Complex CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm

namespace ComplementaryLemmas.CMForm

/-- The product of the odd theta series and `∑ (-1)ⁿ exp(πin²z)`. -/
noncomputable def prodFour (z : ℂ) : ℂ :=
  thetaOdd z * thetaFour z

/-- The product of the odd theta series and `∑ exp(πi(n + 1/2)²z)`. -/
noncomputable def prodTwo (z : ℂ) : ℂ :=
  thetaOdd z * thetaTwo z

/-! ### Transformations -/

/-- The first product at `-1/z`. -/
theorem prodFour_neg_one_div {z : ℂ} (hz : 0 < z.im) :
    prodFour (-1 / z) = -z ^ 2 * prodTwo z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [prodFour, thetaOdd_neg_one_div hz, thetaFour_neg_one_div hz, prodTwo]
  linear_combination (-I * z) * thetaOdd z * thetaTwo z * neg_I_mul_cpow_half_mul_self hz0 +
    z ^ 2 * thetaOdd z * thetaTwo z * I_sq

/-- The second product at `-1/z`. -/
theorem prodTwo_neg_one_div {z : ℂ} (hz : 0 < z.im) :
    prodTwo (-1 / z) = -z ^ 2 * prodFour z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [prodTwo, thetaOdd_neg_one_div hz, thetaTwo_neg_one_div hz0, prodFour]
  linear_combination (-I * z) * thetaOdd z * thetaFour z * neg_I_mul_cpow_half_mul_self hz0 +
    z ^ 2 * thetaOdd z * thetaFour z * I_sq

/-- The square of the eighth root of unity `exp(πi/4)`. -/
theorem exp_pi_mul_I_div_four_mul_self : cexp (π * I / 4) * cexp (π * I / 4) = I := by
  rw [← Complex.exp_add, show π * I / 4 + π * I / 4 = π / 2 * I by ring, exp_pi_div_two_mul_I]

/-- The second product at `z + 1`. -/
theorem prodTwo_add_one {z : ℂ} (hz : 0 < z.im) : prodTwo (z + 1) = I * prodTwo z := by
  rw [prodTwo, thetaOdd_add_one hz, thetaTwo_add_one, prodTwo]
  linear_combination thetaOdd z * thetaTwo z * exp_pi_mul_I_div_four_mul_self

/-- The first product at `z + 2`. -/
theorem prodFour_add_two {z : ℂ} (hz : 0 < z.im) : prodFour (z + 2) = I * prodFour z := by
  have hz' : 0 < (z + 1).im := by simpa using hz
  rw [prodFour, show z + 2 = z + 1 + 1 by ring, thetaOdd_add_one hz', thetaOdd_add_one hz,
    thetaFour_add_one, thetaThree_add_one, prodFour]
  linear_combination thetaOdd z * thetaFour z * exp_pi_mul_I_div_four_mul_self

/-- The first product at `z/(2z + 1)`. -/
theorem prodFour_lower {z : ℂ} (hz : 0 < z.im) :
    prodFour (z / (2 * z + 1)) = -(2 * z + 1) ^ 2 * prodFour z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h1 := im_neg_one_div_pos hz
  have h2 : 0 < (-1 / z - 1).im := by simpa using h1
  have h3 : 0 < (-1 / z - 1 - 1).im := by simpa using h1
  have hz1 : 2 * z + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h
    simp at this
    exact hz.ne' this
  have h4 : z / (2 * z + 1) = -1 / (-1 / z - 1 - 1) := by
    have : -1 / z - 1 - 1 = -(2 * z + 1) / z := by field_simp; ring
    rw [this]
    field_simp
  have h5 := prodTwo_add_one h2
  have h6 := prodTwo_add_one h3
  rw [sub_add_cancel] at h5 h6
  have h7 := prodTwo_neg_one_div hz
  have h8 : prodTwo (-1 / z - 1 - 1) = z ^ 2 * prodFour z := by
    rw [h6, ← mul_assoc, ← sq, I_sq] at h5
    linear_combination h5 - h7
  rw [h4, prodFour_neg_one_div h3, h8]
  field_simp
  ring

/-! ### The character of `Γ₀(4)` -/

/-- A function is multiplied by `u` under a matrix in weight 2 if and only if it satisfies the
corresponding functional equation. -/
theorem slash_eq_smul_iff {f : ℍ → ℂ} {γ : SL(2, ℤ)} {u : ℂ} : f ∣[(2 : ℤ)] γ = u • f ↔
    ∀ z : ℍ, f (γ • z) = u * ((γ 1 0 : ℂ) * z + γ 1 1) ^ 2 * f z := by
  rw [funext_iff]
  refine forall_congr' fun z ↦ ?_
  have h0 := denom_ne_zero (γ : GL (Fin 2) ℝ) z
  have h1 : denom (γ : GL (Fin 2) ℝ) z = (γ 1 0 : ℂ) * z + γ 1 1 := rfl
  rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul, zpow_neg, ← div_eq_mul_inv,
    div_eq_iff (zpow_ne_zero _ h0), h1]
  have : ((2 : ℤ) : ℤ) = ((2 : ℕ) : ℤ) := rfl
  rw [this, zpow_natCast, mul_right_comm]

/-- The character `(a b; c d) ↦ i^(bd) (-1)^(c/4)` of `Γ₀(4)`. -/
noncomputable def quarticChar (γ : SL(2, ℤ)) : ℂ :=
  I ^ (γ 0 1 * γ 1 1) * (-1) ^ (γ 1 0 / 4)

/-- The powers of `i` depend on the exponent modulo 4. -/
theorem I_zpow_eq_of_dvd {m n : ℤ} (h : 4 ∣ m - n) : I ^ m = I ^ n := by
  obtain ⟨k, hk⟩ := h
  rw [show m = n + 4 * k by lia, zpow_add₀ I_ne_zero, zpow_mul, I_zpow_four, one_zpow, mul_one]

/-- The function `quarticChar` is multiplicative on `Γ₀(4)`. -/
theorem quarticChar_mul {γ δ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (hδ : δ ∈ Gamma0 4) :
    quarticChar (γ * δ) = quarticChar γ * quarticChar δ := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hγ)
  obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hδ)
  push_cast at hc hc'
  have h1 := γ.det_coe
  have h2 := δ.det_coe
  rw [Matrix.det_fin_two, hc] at h1
  rw [Matrix.det_fin_two, hc'] at h2
  have e (i j : Fin 2) : (γ * δ) i j = γ i 0 * δ 0 j + γ i 1 * δ 1 j := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [quarticChar, quarticChar, quarticChar, mul_mul_mul_comm, ← zpow_add₀ I_ne_zero,
    ← zpow_add₀ (neg_ne_zero.2 one_ne_zero), e, e, e, hc, hc']
  generalize γ 0 0 = a at *
  generalize γ 0 1 = b at *
  generalize γ 1 1 = d at *
  generalize δ 0 0 = a' at *
  generalize δ 0 1 = b' at *
  generalize δ 1 1 = d' at *
  have ha' : a' % 2 = 1 := emod_two_eq_one_of_mul (b := d') (c := b' * (2 * c')) (by linarith)
  have hd' : d' % 2 = 1 := emod_two_eq_one_of_mul (b := a') (c := b' * (2 * c')) (by linarith)
  have hd : d % 2 = 1 := emod_two_eq_one_of_mul (b := a) (c := b * (2 * c)) (by linarith)
  congr 1
  · refine I_zpow_eq_of_dvd ?_
    obtain ⟨m, hm⟩ : ∃ m, d' = 2 * m + 1 := ⟨d' / 2, by lia⟩
    refine ⟨c * a * b' ^ 2 + 2 * b * c * b' * d' + b * d * (m ^ 2 + m), ?_⟩
    subst hm
    linear_combination b' * (2 * m + 1) * h1
  · have h3 : (4 * c * a' + d * (4 * c')) / 4 = c * a' + d * c' := by
      rw [show 4 * c * a' + d * (4 * c') = 4 * (c * a' + d * c') by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [h3, Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
    obtain ⟨m, hm⟩ : ∃ m, a' = 2 * m + 1 := ⟨a' / 2, by lia⟩
    obtain ⟨n, hn⟩ : ∃ n, d = 2 * n + 1 := ⟨d / 2, by lia⟩
    have h4 : c * a' + d * c' = c + c' + 2 * (c * m + n * c') := by
      subst hm hn
      ring
    have h5 : ((-1 : ℂ)) ^ (2 * (c * m + n * c')) = 1 := (even_two_mul _).neg_one_zpow
    rw [h4, zpow_add₀ (neg_ne_zero.2 one_ne_zero), h5, mul_one]

/-- The values of the character are not zero. -/
theorem quarticChar_ne_zero (γ : SL(2, ℤ)) : quarticChar γ ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ I_ne_zero) (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

/-- The value of the character at the identity. -/
theorem quarticChar_one : quarticChar 1 = 1 := by
  simp [quarticChar]

/-- The first product at `2w` is a form of weight 2 for `Γ₀(4)` with the character `quarticChar`. -/
theorem prodFour_slash {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) :
    (fun w : ℍ ↦ prodFour (2 * w)) ∣[(2 : ℤ)] γ =
      quarticChar γ • fun w : ℍ ↦ prodFour (2 * w) := by
  have him (w : ℍ) : 0 < (2 * (w : ℂ)).im := by simpa using w.im_pos
  have key : ∀ x ∈ Subgroup.closure {ModularGroup.T, lowerFour, -1}, x ∈ Gamma0 4 ∧
      (fun w : ℍ ↦ prodFour (2 * w)) ∣[(2 : ℤ)] x =
        quarticChar x • fun w : ℍ ↦ prodFour (2 * w) := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · refine ⟨by rw [Gamma0_mem]; simp [ModularGroup.T], slash_eq_smul_iff.2 fun z ↦ ?_⟩
        have h1 : quarticChar ModularGroup.T = I := by simp [quarticChar, ModularGroup.T]
        have h2 : 2 * ((ModularGroup.T • z : ℍ) : ℂ) = 2 * z + 2 := by
          rw [modular_T_smul, coe_vadd, ofReal_one]
          ring
        rw [h2, prodFour_add_two (him z), h1]
        simp [ModularGroup.T]
      · have e := coe_lowerFour_zpow 1
        rw [zpow_one, mul_one] at e
        refine ⟨by simp [Gamma0_mem, e]; rfl, slash_eq_smul_iff.2 fun z ↦ ?_⟩
        have h1 : quarticChar lowerFour = -1 := by simp [quarticChar, e]
        have h2 : 2 * ((lowerFour • z : ℍ) : ℂ) = 2 * z / (2 * (2 * z) + 1) := by
          rw [coe_specialLinearGroup_apply, e]
          simp
          ring
        rw [h2, prodFour_lower (him z), h1, e]
        simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one]
        push_cast
        ring
      · refine ⟨by simp [Gamma0_mem], slash_eq_smul_iff.2 fun z ↦ ?_⟩
        have h1 : quarticChar (-1) = 1 := by simp [quarticChar]
        have h2 : (((-1 : SL(2, ℤ)) • z : ℍ) : ℂ) = z := by
          rw [coe_specialLinearGroup_apply]
          simp
        rw [h2, h1]
        simp
    | one => exact ⟨Subgroup.one_mem _, by rw [SlashAction.slash_one, quarticChar_one, one_smul]⟩
    | mul x y _ _ hx hy =>
      refine ⟨Subgroup.mul_mem _ hx.1 hy.1, ?_⟩
      rw [SlashAction.slash_mul, hx.2, ModularForm.SL_smul_slash, hy.2, smul_smul,
        quarticChar_mul hx.1 hy.1]
    | inv x _ hx =>
      have hinv := Subgroup.inv_mem _ hx.1
      refine ⟨hinv, ?_⟩
      have h1 := congrArg (· ∣[(2 : ℤ)] x⁻¹) hx.2
      simp only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one,
        ModularForm.SL_smul_slash] at h1
      have h2 := quarticChar_mul hx.1 hinv
      rw [mul_inv_cancel, quarticChar_one] at h2
      rw [← inv_smul_smul₀ (quarticChar_ne_zero x)
        ((fun w : ℍ ↦ prodFour (2 * w)) ∣[(2 : ℤ)] x⁻¹), ← h1, eq_inv_of_mul_eq_one_right h2.symm]
  exact (key γ (gamma0_four_le_closure hγ)).2

/-! ### Behaviour at the cusps -/

/-- The size of the products of the odd theta series with the even ones in weight 2. -/
noncomputable def thetaSize (z : ℍ) : ℝ :=
  ‖thetaOdd z‖ * (‖thetaTwo z‖ + ‖thetaThree z‖ + ‖thetaFour z‖) * z.im

/-- The size is the same at `-1/z`. -/
theorem thetaSize_S_smul (z : ℍ) : thetaSize (ModularGroup.S • z) = thetaSize z := by
  have hz := z.im_pos
  have hz0 := z.ne_zero
  have h1 : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / z := by
    rw [modular_S_smul]
    simp [neg_div]
  have h2 : (ModularGroup.S • z : ℍ).im = z.im / (‖(z : ℂ)‖ * ‖(z : ℂ)‖) := by
    rw [← coe_im, h1, ← sq, ← Complex.normSq_eq_norm_sq, div_eq_mul_inv, neg_one_mul,
      Complex.neg_im, Complex.inv_im, neg_div, neg_neg, coe_im]
  have h3 := congrArg norm (neg_I_mul_cpow_half_mul_self hz0)
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul] at h3
  have hn : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 hz0
  rw [thetaSize, thetaSize, h1, h2, thetaOdd_neg_one_div hz, thetaTwo_neg_one_div hz0,
    thetaThree_neg_one_div hz0, thetaFour_neg_one_div hz]
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul]
  generalize ‖(-I * (z : ℂ)) ^ (1 / 2 : ℂ)‖ = s at h3 ⊢
  field_simp
  linear_combination ‖thetaOdd z‖ * (‖thetaTwo z‖ + ‖thetaThree z‖ + ‖thetaFour z‖) * h3

/-- The size is the same at `z + 1`. -/
theorem thetaSize_T_smul (z : ℍ) : thetaSize (ModularGroup.T • z) = thetaSize z := by
  have h1 : ((ModularGroup.T • z : ℍ) : ℂ) = z + 1 := by
    rw [modular_T_smul, coe_vadd, ofReal_one, add_comm]
  have h2 : (ModularGroup.T • z : ℍ).im = z.im := by
    rw [modular_T_smul, vadd_im]
  have h3 : ‖cexp (π * I / 4)‖ = 1 := by
    rw [show π * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [thetaSize, thetaSize, h1, h2, thetaOdd_add_one z.im_pos, thetaTwo_add_one,
    thetaThree_add_one, thetaFour_add_one, norm_mul, norm_mul, h3]
  ring

/-- The size is invariant under the modular group. -/
theorem thetaSize_smul (γ : SL(2, ℤ)) (z : ℍ) : thetaSize (γ • z) = thetaSize z := by
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top _
  induction hγ using Subgroup.closure_induction generalizing z with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact thetaSize_S_smul z
    · exact thetaSize_T_smul z
  | one => rw [one_smul]
  | mul x y _ _ hx hy => rw [mul_smul, hx, hy]
  | inv x _ hx => rw [← hx (x⁻¹ • z), smul_inv_smul]

/-- All transforms of the first product under the modular group vanish at `i∞`. -/
theorem isZeroAtImInfty_slash (γ : SL(2, ℤ)) :
    IsZeroAtImInfty ((fun z : ℍ ↦ prodFour z) ∣[(2 : ℤ)] γ) := by
  obtain ⟨C₁, h₁⟩ := exists_norm_thetaOdd_le
  obtain ⟨C₂, h₂⟩ := exists_norm_thetaTwo_le
  obtain ⟨C₃, h₃⟩ := exists_norm_thetaThree_le
  obtain ⟨C₄, h₄⟩ := exists_norm_thetaFour_le
  have key (z : ℍ) : ‖((fun z : ℍ ↦ prodFour z) ∣[(2 : ℤ)] γ) z‖ ≤
      ‖thetaOdd z‖ * (‖thetaTwo z‖ + ‖thetaThree z‖ + ‖thetaFour z‖) := by
    have h5 := thetaSize_smul γ z
    have h6 : ‖prodFour ((γ • z : ℍ) : ℂ)‖ * (γ • z).im ≤ thetaSize (γ • z) := by
      rw [prodFour, norm_mul, thetaSize]
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    have hd := denom_ne_zero (γ : GL (Fin 2) ℝ) z
    have hd' : 0 < ‖denom (γ : GL (Fin 2) ℝ) z‖ := norm_pos_iff.2 hd
    rw [h5, thetaSize, ModularGroup.im_smul_eq_div_normSq, ← mul_div_assoc,
      Complex.normSq_eq_norm_sq, div_le_iff₀ (by positivity), mul_right_comm,
      mul_le_mul_iff_left₀ z.im_pos] at h6
    rw [ModularForm.SL_slash_apply, norm_mul, norm_zpow, zpow_neg, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    exact_mod_cast h6
  have h5 : Filter.Tendsto (fun z : ℍ ↦ C₁ * Real.exp (-(π / 4 * z.im)) * (C₂ + C₃ + C₄))
      atImInfty (nhds 0) := by
    have h6 : Filter.Tendsto (fun z : ℍ ↦ π / 4 * z.im) atImInfty Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_comap
    have h7 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h6).const_mul C₁).mul_const
      (C₂ + C₃ + C₄)
    rwa [mul_zero, zero_mul] at h7
  refine squeeze_zero_norm' ?_ h5
  filter_upwards [(atImInfty_mem _).2 ⟨1, fun z hz ↦ hz⟩] with z hz
  refine (key z).trans (mul_le_mul (h₁ z hz) (add_le_add (add_le_add (h₂ z hz) (h₃ z hz)) (h₄ z hz))
    (by positivity) ((norm_nonneg _).trans (h₁ z hz)))

/-- The first product vanishes at every cusp. -/
theorem isZeroAt_prodFour {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    c.IsZeroAt (fun z : ℍ ↦ prodFour z) 2 :=
  (OnePoint.isZeroAt_iff_forall_SL2Z hc).2 fun γ _ ↦ isZeroAtImInfty_slash γ

/-! ### The cusp form -/

/-- The product of the odd theta series and `∑ (-1)ⁿ exp(πin²z)` at `8τ`. -/
noncomputable def formFun (τ : ℍ) : ℂ :=
  prodFour (8 * τ)

/-- The function `formFun` is invariant under `Γ₀(32)` in weight 2. -/
theorem formFun_slash {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 32) : formFun ∣[(2 : ℤ)] γ = formFun := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hγ)
  push_cast at hc
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two, hc] at hdet
  obtain ⟨δ, eδ⟩ : ∃ δ : SL(2, ℤ),
      (δ : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 0 0, 4 * γ 0 1; 8 * c, γ 1 1] :=
    ⟨⟨!![γ 0 0, 4 * γ 0 1; 8 * c, γ 1 1], by rw [Matrix.det_fin_two_of]; linarith⟩, rfl⟩
  have e00 : δ 0 0 = γ 0 0 := by rw [eδ]; rfl
  have e01 : δ 0 1 = 4 * γ 0 1 := by rw [eδ]; rfl
  have e10 : δ 1 0 = 8 * c := by rw [eδ]; rfl
  have e11 : δ 1 1 = γ 1 1 := by rw [eδ]; rfl
  have hδ : δ ∈ Gamma0 4 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, e10]
    exact ⟨2 * c, by push_cast; ring⟩
  have hχ : quarticChar δ = 1 := by
    have h1 : (8 * c) / 4 = 2 * c := by lia
    rw [quarticChar, e01, e10, e11, h1, (even_two_mul c).neg_one_zpow, mul_one, mul_assoc, zpow_mul,
      I_zpow_four, one_zpow]
  have h1 := prodFour_slash hδ
  rw [slash_eq_smul_iff, hχ] at h1
  refine funext fun τ ↦ (ModularForm.slash_action_eq'_iff 2 _ γ τ).2 ?_
  obtain ⟨w, ew⟩ : ∃ w : ℍ, (w : ℂ) = 4 * τ := ⟨⟨4 * τ, by simpa using τ.im_pos⟩, rfl⟩
  have h3 : 2 * ((δ • w : ℍ) : ℂ) = 8 * ((γ • τ : ℍ) : ℂ) := by
    rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, hc, e00, e01, e10, e11, ew]
    simp only [eq_intCast, ofReal_intCast]
    push_cast
    rw [show (8 : ℂ) * c * (4 * τ) = 32 * c * τ by ring]
    ring
  have h2 := h1 w
  rw [h3, e10, e11, ew, one_mul, show 2 * (4 * (τ : ℂ)) = 8 * τ by ring] at h2
  rw [formFun, formFun, h2, hc, zpow_ofNat,
    show ((8 * c : ℤ) : ℂ) * (4 * τ) = ((32 * c : ℤ) : ℂ) * τ by push_cast; ring]

/-- The function `formFun` vanishes at every cusp. -/
theorem isZeroAt_formFun {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) : c.IsZeroAt formFun 2 := by
  let g₀ : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![8, 0; 0, 1] (by
    rw [Matrix.det_fin_two_of]
    norm_num)
  let g : GL (Fin 2) ℝ := g₀.map (Rat.castHom ℝ)
  have hg : IsCusp (g • c) 𝒮ℒ := by
    have h1 := Subgroup.IsArithmetic.conj (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) g₀
    exact (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).1 (hc.smul g)
  have h2 := OnePoint.IsZeroAt.smul_iff.1 (isZeroAt_prodFour hg)
  have h3 : (fun z : ℍ ↦ prodFour z) ∣[(2 : ℤ)] g = (8 : ℂ) • formFun := by
    ext τ
    have hdet : g.det.val = 8 := by simp [g, g₀, Matrix.det_fin_two]
    have hden : denom g τ = 1 := by simp [g, g₀, denom]
    have hsmul : ((g • τ : ℍ) : ℂ) = 8 * τ := by
      rw [coe_smul_of_det_pos (by rw [hdet]; norm_num), hden]
      simp [g, g₀, num]
    rw [ModularForm.slash_apply, hsmul, hden, hdet]
    simp [σ, hdet, formFun]
    ring
  rw [h3] at h2
  intro h hh
  have h4 := (h2 h hh).smul (σ h (8⁻¹ : ℂ))
  rwa [← ModularForm.smul_slash, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h4

/-- The cusp form of weight 2 for `Γ₀(32)` that is a product of two theta series at `8τ`. -/
noncomputable def form : CuspForm (Gamma0 32) 2 where
  toFun := formFun
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact formFun_slash hγ
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro z hz
    have h8 : 0 < (8 * z).im := by simpa using hz
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ prodFour (8 * z)) z :=
      ((differentiableAt_thetaOdd h8).mul (differentiableAt_thetaFour h8)).comp z
        (differentiableAt_id.const_mul 8)
    have h2 (w : ℂ) (hw : 0 < w.im) : (formFun ∘ ofComplex) w = prodFour (8 * w) := by
      rw [Function.comp_apply, formFun, ofComplex_apply_of_im_pos hw]
    exact h1.differentiableWithinAt.congr h2 (h2 z hz)
  zero_at_cusps' hc := isZeroAt_formFun (hc.mono (by
    rintro _ ⟨γ, -, rfl⟩
    exact ⟨γ, rfl⟩))

/-- The values of the form. -/
theorem form_apply (τ : ℍ) : form τ = thetaOdd (8 * τ) * thetaFour (8 * τ) :=
  rfl

end ComplementaryLemmas.CMForm
