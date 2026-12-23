import Canon.Lemmas.ComplementaryLemmas.SymSquare.Dimension
import Canon.NumberTheory.ModularForms.HeckeAlgebra.WeightTwo

/-!
# A newform of weight 2

There are no cusp forms of weight 2 for `Γ₀(16)`, and those for `Γ₀(32)` are the multiples of one
form, which is therefore a newform.

## Main results

* `ComplementaryLemmas.CMForm.isNewform_form`: the cusp form of level 32 is a newform.
-/

open CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise

namespace ComplementaryLemmas.CMForm

/-- The form of level 32 changes its sign under translation by one half. -/
theorem form_vadd_half (τ : ℍ) : form ((1 / 2 : ℝ) +ᵥ τ) = -form τ := by
  have h8 : 0 < (8 * (τ : ℂ)).im := by simpa using τ.im_pos
  have h8' : 0 < (8 * (τ : ℂ) + 2).im := by simpa using τ.im_pos
  have h1 : 8 * (((1 / 2 : ℝ) +ᵥ τ : ℍ) : ℂ) = 8 * τ + 2 + 2 := by
    rw [coe_vadd]
    push_cast
    ring
  change prodFour (8 * (((1 / 2 : ℝ) +ᵥ τ : ℍ) : ℂ)) = -prodFour (8 * τ)
  rw [h1, prodFour_add_two h8', prodFour_add_two h8, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- There are no cusp forms of weight 2 whose level is a proper divisor of 32. -/
theorem eq_zero_of_dvd {M : ℕ} (hM : M * 2 ∣ 32) (f : CuspForm (Gamma0 M) 2) : f = 0 := by
  let g := upper 2 1 0
  have hle : (Gamma0 32 : Subgroup (GL (Fin 2) ℝ)) ≤ ConjAct.toConjAct g⁻¹ •
      (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) := by
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hγ)
    have hdet := γ.det_coe
    rw [Matrix.det_fin_two, hc] at hdet
    push_cast at hc hdet
    obtain ⟨δ, eδ⟩ : ∃ δ : SL(2, ℤ),
        (δ : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 0 0, 2 * γ 0 1; 16 * c, γ 1 1] :=
      ⟨⟨!![γ 0 0, 2 * γ 0 1; 16 * c, γ 1 1], by
        rw [Matrix.det_fin_two_of]; linear_combination hdet⟩, rfl⟩
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.toConjAct_inv, inv_inv,
      ConjAct.toConjAct_smul]
    refine ⟨δ, ?_, ?_⟩
    · have h1 : M ∣ 16 := Nat.dvd_of_mul_dvd_mul_right two_pos hM
      rw [SetLike.mem_coe, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, eδ]
      exact (Int.natCast_dvd_natCast.2 h1).mul_right c
    · rw [eq_mul_inv_iff_mul_eq]
      refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [g, upper, eδ, hc, Matrix.mul_apply] <;> ring
  let F : CuspForm (Gamma0 32) 2 :=
    { toFun := ⇑f ∣[(2 : ℤ)] g
      slash_action_eq' γ hγ := (CuspForm.translate f g).slash_action_eq' γ (hle hγ)
      holo' := (CuspForm.translate f g).holo'
      zero_at_cusps' hc := (CuspForm.translate f g).zero_at_cusps' (hc.mono hle) }
  obtain ⟨c, hc⟩ := exists_eq_smul_form F
  have hdet : 0 < g.det.val := by
    rw [det_upper]
    norm_num
  have hden (τ : ℍ) : denom g τ = 1 := by
    simp [g, upper, denom]
  have hF (τ : ℍ) : F τ = f (g • τ) * 2 := by
    change (⇑f ∣[(2 : ℤ)] g) τ = _
    rw [ModularForm.slash_apply, hden, σ, if_pos hdet, det_upper]
    simp
  have hg (τ : ℍ) : ((g • τ : ℍ) : ℂ) = 2 * τ := by
    rw [coe_smul_of_det_pos hdet, hden]
    simp [g, upper, num]
  have h1 (τ : ℍ) : F ((1 / 2 : ℝ) +ᵥ τ) = F τ := by
    have h2 : g • ((1 / 2 : ℝ) +ᵥ τ) = (1 : ℝ) +ᵥ g • τ := by
      ext
      rw [hg, coe_vadd, coe_vadd, hg]
      push_cast
      ring
    rw [hF, hF, h2, SlashInvariantForm.vAdd_apply_of_mem_strictPeriods]
    rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem
      (by rw [Gamma0_mem]; simp [ModularGroup.T])]
    exact AddSubgroup.mem_zmultiples 1
  have h2 : c = 0 := by
    have h3 := h1 UpperHalfPlane.I
    rw [hc, smul_apply, smul_apply, form_vadd_half, smul_neg, neg_eq_iff_add_eq_zero,
      ← two_smul ℂ, smul_eq_zero, or_iff_right two_ne_zero, smul_eq_mul, mul_eq_zero] at h3
    exact h3.resolve_right fun h ↦ form_ne_zero (eq_zero_of_apply_eq_zero form h)
  ext τ
  have h3 := hF (g⁻¹ • τ)
  rw [hc, h2, zero_smul, smul_inv_smul] at h3
  simpa using h3.symm

/-- The cusp form of level 32 is a newform. -/
theorem isNewform_form : CuspForm.IsNewform form := by
  have h1 : CuspForm.oldSubspace 32 = ⊥ := by
    rw [CuspForm.oldSubspace, Submodule.span_eq_bot]
    rintro g ⟨t, -, M, _, d, h, f, hM, rfl⟩
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 5)).1 (dvd_of_mul_right_dvd h)
    have h2 : 2 ^ k * 2 ∣ 32 :=
      pow_succ 2 k ▸ Nat.pow_dvd_pow 2 (Nat.lt_of_le_of_ne hk fun h5 ↦ hM (by rw [h5]; norm_num))
    rw [eq_zero_of_dvd h2 f, map_zero, map_zero]
  refine ⟨?_, ⟨form_ne_zero, fun t _ ↦ exists_eq_smul_form (t form)⟩, ?_⟩
  · have h2 : ⊤ ≤ CuspForm.newSubspace 32 :=
      le_sSup ⟨fun _ _ _ _ ↦ Submodule.mem_top, h1 ▸ isCompl_top_bot⟩
    exact h2 Submodule.mem_top
  · rw [coeff_qExpansion_form, Gaussian.powerSum_one]

end ComplementaryLemmas.CMForm
