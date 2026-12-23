import Canon.Lemmas.ComplementaryLemmas.SymSquare.Expansion
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.NormTrace

/-!
# The cusp forms of weight 2 for `Γ₀(32)`

The twelfth power of such a form is a constant multiple of the cusp form `Δ(4τ)Δ(8τ)`, so all forms
are multiples of the one with complex multiplication.

## Main results

* `ComplementaryLemmas.CMForm.exists_eq_smul_form`: the cusp forms of weight 2 for `Γ₀(32)` are the
  multiples of one form.
-/

open Complex CongruenceSubgroup Asymptotics
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm Pointwise

namespace ComplementaryLemmas.CMForm

/-- The upper triangular matrix with rows `a, b` and `0, d`. -/
noncomputable def upper (a d : ℕ+) (b : ℤ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : ℝ), b; 0, d] (by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.2 a.ne_zero) (Nat.cast_ne_zero.2 d.ne_zero))

/-- A diagonal matrix times an element of the modular group is an element of the modular group times
an upper triangular matrix. -/
theorem exists_upper_mul_eq {m a d : ℕ+} (hm : a * d = m) {γ : SL(2, ℤ)} {c : ℤ}
    (hc : γ 1 0 = a * c) (h : IsCoprime (d : ℤ) c) :
    ∃ (δ : SL(2, ℤ)) (b : ℤ), upper m 1 0 * (γ : GL (Fin 2) ℝ) = δ * upper a d b := by
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two, hc] at hdet
  have h1 : IsCoprime (γ 0 0) c := ⟨γ 1 1, -(γ 0 1 * a), by linear_combination hdet⟩
  obtain ⟨p, q, hpq⟩ := h.mul_left h1
  obtain ⟨δ, eδ⟩ : ∃ δ : SL(2, ℤ), (δ : Matrix (Fin 2) (Fin 2) ℤ) = !![d * γ 0 0, -q; c, p] :=
    ⟨⟨!![d * γ 0 0, -q; c, p], by rw [Matrix.det_fin_two_of]; linear_combination hpq⟩, rfl⟩
  refine ⟨δ, p * m * γ 0 1 + q * γ 1 1, ?_⟩
  have hm' : (m : ℝ) = a * d := by
    rw [← hm]
    push_cast
    rfl
  have hdet' : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * (a * c) = 1 := by exact_mod_cast hdet
  have hpq' : (p : ℝ) * (d * γ 0 0) + q * c = 1 := by exact_mod_cast hpq
  refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [upper, Matrix.mul_apply, eδ, hc, hm']
  · ring
  · linear_combination (-(d : ℝ) * q) * hdet' + (-(a : ℝ) * d * γ 0 1) * hpq'
  · ring
  · linear_combination (p * d : ℝ) * hdet' - (γ 1 1 : ℝ) * hpq'

/-- The cusp form `Δ(mτ)` of weight 12. -/
noncomputable def scaledDelta (m : ℕ+) : ℍ → ℂ :=
  ModularForm.discriminant ∣[(12 : ℤ)] upper m 1 0

/-- The transforms of `Δ(mτ)` under the modular group. -/
theorem exists_scaledDelta_slash {m a d : ℕ+} (hm : a * d = m) {γ : SL(2, ℤ)} {c : ℤ}
    (hc : γ 1 0 = a * c) (h : IsCoprime (d : ℤ) c) :
    ∃ b : ℤ, scaledDelta m ∣[(12 : ℤ)] γ = ModularForm.discriminant ∣[(12 : ℤ)] upper a d b := by
  obtain ⟨δ, b, hδ⟩ := exists_upper_mul_eq hm hc h
  refine ⟨b, ?_⟩
  rw [scaledDelta, ModularForm.SL_slash, ← SlashAction.slash_mul, hδ, SlashAction.slash_mul,
    ← ModularForm.SL_slash, SlashInvariantForm.slash_action_generators_SL2Z
      ModularForm.discriminant_S_invariant ModularForm.discriminant_T_invariant]

/-- The determinant of an upper triangular matrix. -/
theorem det_upper (a d : ℕ+) (b : ℤ) : (upper a d b).det.val = a * d := by
  simp [upper]

/-- The transforms of `Δ` by upper triangular matrices do not vanish. -/
theorem discriminant_slash_upper_ne_zero (a d : ℕ+) (b : ℤ) (τ : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] upper a d b) τ ≠ 0 := by
  have hdet : 0 < (upper a d b).det.val := by
    rw [det_upper]
    positivity
  rw [ModularForm.slash_apply]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (zpow_ne_zero _ (denom_ne_zero _ _))
  · simp [σ, ModularForm.discriminant_ne_zero]
  · exact zpow_ne_zero _ (ofReal_ne_zero.2 (abs_ne_zero.2 hdet.ne'))

/-- The size at `i∞` of the transforms of `Δ` by upper triangular matrices. -/
theorem isBigO_discriminant_slash_upper (a d : ℕ+) (b : ℤ) :
    (fun τ : ℍ ↦ Real.exp (-2 * π * (a / d * τ.im))) =O[atImInfty]
      (ModularForm.discriminant ∣[(12 : ℤ)] upper a d b) := by
  have hdet : 0 < (upper a d b).det.val := by
    rw [det_upper]
    positivity
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 d.ne_zero
  have hden (τ : ℍ) : denom (upper a d b) τ = d := by
    simp [upper, denom]
  have him (τ : ℍ) : (upper a d b • τ).im = a / d * τ.im := by
    rw [im_smul_eq_div_normSq, hden, det_upper, abs_of_pos (by positivity), Complex.normSq_natCast]
    field_simp
  have h1 : Filter.Tendsto (fun τ : ℍ ↦ upper a d b • τ) atImInfty atImInfty := by
    refine Filter.tendsto_comap_iff.2 ?_
    simp only [Function.comp_def, him]
    exact Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_comap
  have h2 := ModularForm.exp_isBigO_discriminant.comp_tendsto h1
  simp only [Function.comp_def, him] at h2
  refine h2.trans (IsBigO.of_bound ((d : ℝ) ^ 12) (Filter.Eventually.of_forall fun τ ↦ ?_))
  have h3 : (1 : ℝ) ≤ (a * d) ^ 11 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 a.pos) (Nat.one_le_cast.2 d.pos))
  have h4 : ‖(ModularForm.discriminant ∣[(12 : ℤ)] upper a d b) τ‖ =
      ‖ModularForm.discriminant (upper a d b • τ)‖ * (a * d) ^ 11 * ((d : ℝ) ^ 12)⁻¹ := by
    rw [ModularForm.slash_apply, hden, det_upper]
    simp only [norm_mul, norm_σ, norm_zpow, norm_real, Real.norm_eq_abs, abs_abs]
    simp
  rw [h4, mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hd), mul_one]
  exact le_mul_of_one_le_right (norm_nonneg _) h3

/-- The transforms of `Δ(mτ)` by matrices with lower left entry divisible by `m`. -/
theorem scaledDelta_slash {m : ℕ+} {γ : SL(2, ℤ)} (h : (m : ℤ) ∣ γ 1 0) :
    scaledDelta m ∣[(12 : ℤ)] γ = scaledDelta m := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨b, hb⟩ := exists_scaledDelta_slash (mul_one m) hc isCoprime_one_left
  obtain ⟨t, et⟩ : ∃ t : SL(2, ℤ), (t : Matrix (Fin 2) (Fin 2) ℤ) = !![1, b; 0, 1] :=
    ⟨⟨!![1, b; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩, rfl⟩
  have h1 : upper m 1 b = (t : GL (Fin 2) ℝ) * upper m 1 0 := by
    refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [upper, et, Matrix.mul_apply]
  rw [hb, h1, SlashAction.slash_mul, ← ModularForm.SL_slash,
    SlashInvariantForm.slash_action_generators_SL2Z ModularForm.discriminant_S_invariant
      ModularForm.discriminant_T_invariant, scaledDelta]

/-- The common factors of an integer with 4 and with 8, and the width `w` of the cusp. -/
theorem exists_factors (c : ℤ) : ∃ (w : ℕ) (a d a' d' : ℕ+) (c₁ c₂ : ℤ), 0 < w ∧
    (32 : ℤ) ∣ c ^ 2 * w ∧ (a / d + a' / d' : ℝ) = 12 / w ∧ a * d = 4 ∧ a' * d' = 8 ∧
    c = a * c₁ ∧ c = a' * c₂ ∧ IsCoprime (d : ℤ) c₁ ∧ IsCoprime (d' : ℤ) c₂ := by
  have hodd {c : ℤ} (h : c % 2 = 1) (n : ℕ) : IsCoprime ((2 : ℤ) ^ n) c :=
    IsCoprime.pow_left ⟨-(c / 2), 1, by lia⟩
  rcases (by lia : c % 2 = 1 ∨ c % 4 = 2 ∨ c % 8 = 4 ∨ c % 8 = 0) with h | h | h | h
  · refine ⟨32, 1, 4, 1, 8, c, c, by norm_num, ⟨c ^ 2, by push_cast; ring⟩, by norm_num, rfl, rfl,
      by simp, by simp, ?_, ?_⟩
    · exact hodd h 2
    · exact hodd h 3
  · obtain ⟨k, rfl⟩ : ∃ k, c = 2 * k := ⟨c / 2, by lia⟩
    refine ⟨8, 2, 2, 2, 4, k, k, by norm_num, ⟨k ^ 2, by push_cast; ring⟩, by norm_num, rfl, rfl,
      by simp, by simp, ?_, ?_⟩
    · exact hodd (by lia) 1
    · exact hodd (by lia) 2
  · obtain ⟨k, rfl⟩ : ∃ k, c = 4 * k := ⟨c / 4, by lia⟩
    refine ⟨2, 4, 1, 4, 2, k, k, by norm_num, ⟨k ^ 2, by push_cast; ring⟩, by norm_num, rfl, rfl,
      by simp, by simp, ?_, ?_⟩
    · exact isCoprime_one_left
    · exact hodd (by lia) 1
  · obtain ⟨k, rfl⟩ : ∃ k, c = 8 * k := ⟨c / 8, by lia⟩
    refine ⟨1, 4, 1, 8, 1, 2 * k, k, by norm_num, ⟨2 * k ^ 2, by push_cast; ring⟩, by norm_num, rfl,
      rfl, ?_, by simp, isCoprime_one_left, isCoprime_one_left⟩
    push_cast
    ring

/-- The form `Δ(4τ)Δ(8τ)` of weight 24. -/
noncomputable def deltaProd : ℍ → ℂ :=
  scaledDelta 4 * scaledDelta 8

variable (g : CuspForm (Gamma0 32) 2)

/-- The decay of the transforms of a form at `i∞`. -/
theorem isBigO_slash {γ : SL(2, ℤ)} {w : ℕ} (hw0 : 0 < w) (hw : (32 : ℤ) ∣ γ 1 0 ^ 2 * w) :
    (g ∣[(2 : ℤ)] γ) =O[atImInfty] fun τ : ℍ ↦ Real.exp (-2 * π * τ.im / w) := by
  have h1 : (w : ℝ) ∈ (ConjAct.toConjAct (γ : GL (Fin 2) ℝ)⁻¹ •
      (Gamma0 32 : Subgroup (GL (Fin 2) ℝ))).strictPeriods := by
    rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    obtain ⟨t, et⟩ : ∃ t : SL(2, ℤ), (t : Matrix (Fin 2) (Fin 2) ℤ) = !![1, (w : ℤ); 0, 1] :=
      ⟨⟨!![1, (w : ℤ); 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩, rfl⟩
    have h2 : Matrix.SpecialLinearGroup.mapGL ℝ t =
        Matrix.GeneralLinearGroup.upperRightHom (w : ℝ) := by
      refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [et]
    refine ⟨γ * t * γ⁻¹, ?_, ?_⟩
    · rw [SetLike.mem_coe, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h3 : (γ * t * γ⁻¹ : SL(2, ℤ)) 1 0 = -(γ 1 0 ^ 2 * w) := by
        simp [et, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two]
        ring
      rw [h3]
      exact dvd_neg.2 hw
    · rw [map_mul, map_mul, h2, map_inv, ConjAct.toConjAct_inv, inv_inv, ConjAct.toConjAct_smul]
      rfl
  exact CuspFormClass.exp_decay_atImInfty (CuspForm.translate g (γ : GL (Fin 2) ℝ))
    (Nat.cast_pos.2 hw0) h1

/-- The quotient of the twelfth power of a form by `Δ(4τ)Δ(8τ)`. -/
noncomputable def quot : ℍ → ℂ :=
  ⇑g ^ 12 / deltaProd

/-- The transforms of the quotient. -/
theorem quot_slash (γ : SL(2, ℤ)) : quot g ∣[(0 : ℤ)] γ = (⇑g ∣[(2 : ℤ)] γ) ^ 12 /
    (scaledDelta 4 ∣[(12 : ℤ)] γ * scaledDelta 8 ∣[(12 : ℤ)] γ) := by
  have h1 : (⇑g ^ 12) ∣[(24 : ℤ)] γ = (⇑g ∣[(2 : ℤ)] γ) ^ 12 := by
    ext τ
    rw [ModularForm.SL_slash_apply, Pi.pow_apply, Pi.pow_apply, ModularForm.SL_slash_apply, mul_pow,
      ← zpow_natCast, ← zpow_natCast, ← zpow_mul]
    norm_num
  have h2 := ModularForm.div_slash_SL2 24 24 γ (⇑g ^ 12) deltaProd
  rw [sub_self, h1] at h2
  rw [quot, h2, deltaProd, show (24 : ℤ) = 12 + 12 by norm_num, ModularForm.mul_slash_SL2]

/-- The transforms of the quotient are bounded at `i∞`. -/
theorem isBoundedAtImInfty_quot_slash (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (quot g ∣[(0 : ℤ)] γ) := by
  obtain ⟨w, a, d, a', d', c₁, c₂, hw, h32, hs, h4, h8, hc, hc', h, h'⟩ := exists_factors (γ 1 0)
  obtain ⟨b, hb⟩ := exists_scaledDelta_slash h4 hc h
  obtain ⟨b', hb'⟩ := exists_scaledDelta_slash h8 hc' h'
  rw [quot_slash, hb, hb']
  have h1 := (isBigO_slash g hw h32).pow 12
  have h2 := (isBigO_discriminant_slash_upper a d b).mul (isBigO_discriminant_slash_upper a' d' b')
  have h3 (τ : ℍ) : Real.exp (-2 * π * τ.im / w) ^ 12 =
      Real.exp (-2 * π * (a / d * τ.im)) * Real.exp (-2 * π * (a' / d' * τ.im)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    linear_combination 2 * π * τ.im * hs
  simp only [h3] at h1
  have h4 := (h1.trans h2).mul (isBigO_refl (fun τ ↦ ((ModularForm.discriminant ∣[(12 : ℤ)]
    upper a d b) τ * (ModularForm.discriminant ∣[(12 : ℤ)] upper a' d' b') τ)⁻¹) atImInfty)
  have h5 (τ : ℍ) := mul_inv_cancel₀ (mul_ne_zero (discriminant_slash_upper_ne_zero a d b τ)
    (discriminant_slash_upper_ne_zero a' d' b' τ))
  simp only [h5, ← div_eq_mul_inv] at h4
  exact h4.trans (isBigO_const_const (1 : ℂ) (one_ne_zero (α := ℝ)) atImInfty)

/-- The quotient is a constant. -/
theorem exists_quot_eq : ∃ c : ℂ, ∀ τ, quot g τ = c := by
  have h0 (m : ℕ+) (τ : ℍ) : scaledDelta m τ ≠ 0 := discriminant_slash_upper_ne_zero m 1 0 τ
  have hΔ (m : ℕ+) : DifferentiableOn ℂ (scaledDelta m ∘ ofComplex) {z | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.1 (CuspForm.discriminant.holo'.slash 12 (upper m 1 0))
  let F : ModularForm (Gamma0 32) 0 :=
    { toFun := quot g
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩
        have h1 : (32 : ℤ) ∣ γ 1 0 := by
          exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hγ)
        have h2 : ⇑g ∣[(2 : ℤ)] γ = g := g.slash_action_eq' _ ⟨γ, hγ, rfl⟩
        change quot g ∣[(0 : ℤ)] γ = quot g
        rw [quot_slash, h2, scaledDelta_slash (dvd_trans ⟨8, by norm_num⟩ h1),
          scaledDelta_slash (dvd_trans ⟨4, by norm_num⟩ h1), quot, deltaProd]
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        exact ((UpperHalfPlane.mdifferentiable_iff.1 g.holo').pow 12).div ((hΔ 4).mul (hΔ 8))
          fun z _ ↦ mul_ne_zero (h0 _ _) (h0 _ _)
      bdd_at_cusps' := fun {c} hc ↦ by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc).2 fun γ _ ↦
          isBoundedAtImInfty_quot_slash g γ }
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero F
  exact ⟨c, fun τ ↦ congrFun hc τ⟩

/-- The product `Δ(4τ)Δ(8τ)` does not vanish. -/
theorem deltaProd_ne_zero (τ : ℍ) : deltaProd τ ≠ 0 :=
  mul_ne_zero (discriminant_slash_upper_ne_zero 4 1 0 τ) (discriminant_slash_upper_ne_zero 8 1 0 τ)

/-- A form that vanishes at one point is zero. -/
theorem eq_zero_of_apply_eq_zero {τ : ℍ} (h : g τ = 0) : g = 0 := by
  obtain ⟨c, hc⟩ := exists_quot_eq g
  have h1 : c = 0 := by
    rw [← hc τ, quot, Pi.div_apply, Pi.pow_apply, h, zero_pow (by norm_num), zero_div]
  ext τ'
  have h2 := hc τ'
  rw [h1, quot, Pi.div_apply, Pi.pow_apply, div_eq_zero_iff,
    or_iff_left (deltaProd_ne_zero τ')] at h2
  rw [eq_zero_of_pow_eq_zero h2, zero_apply]

/-- The form of level 32 is not zero. -/
theorem form_ne_zero : form ≠ 0 := by
  intro h
  have h1 := coeff_qExpansion_form 1
  rw [h, Gaussian.powerSum_one] at h1
  simp [UpperHalfPlane.qExpansion_zero] at h1

/-- The cusp forms of weight 2 for `Γ₀(32)` are the multiples of one form. -/
theorem exists_eq_smul_form : ∃ c : ℂ, g = c • form := by
  have h1 : form UpperHalfPlane.I ≠ 0 := fun h ↦ form_ne_zero (eq_zero_of_apply_eq_zero form h)
  refine ⟨g UpperHalfPlane.I / form UpperHalfPlane.I, sub_eq_zero.1
    (eq_zero_of_apply_eq_zero _ (τ := UpperHalfPlane.I) ?_)⟩
  rw [sub_apply, smul_apply, smul_eq_mul, div_mul_cancel₀ _ h1, sub_self]

end ComplementaryLemmas.CMForm
