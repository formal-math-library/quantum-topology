import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.TraceTranslate
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.Unfolding

/-!
# Adjoint double cosets for the Petersson product in weight two

The integrals that express the Petersson product of a cusp form and a sum of translates of another
one over the upper half plane are symmetric. So the adjoint of a sum of translates belongs to the
inverse matrices.

## Main results

* `ComplementaryLemmas.WeightTwoPeriods.peterssonProduct_eq_of_equiv`
-/

open MeasureTheory Set ComplementaryLemmas.Unfolding
open UpperHalfPlane hiding I
open Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

noncomputable section

namespace ComplementaryLemmas.WeightTwoPeriods

/-- A sum over a product with a finite set. -/
theorem hasSum_prod_of_fintype {X G : Type*} [Fintype X] {F : X × G → ℂ} {a : X → ℂ}
    (h : ∀ x, HasSum (fun γ ↦ F (x, γ)) (a x)) : HasSum F (∑ x, a x) := by
  classical
  have h1 (x : X) : HasSum (fun p : X × G ↦ if p.1 = x then F p else 0) (a x) := by
    refine ((Prod.mk_right_injective x).hasSum_iff fun p hp ↦ if_neg ?_).1 ?_
    · rintro rfl
      exact hp ⟨p.2, rfl⟩
    · simpa [Function.comp_def] using h x
  refine (hasSum_sum fun x _ ↦ h1 x).congr_fun fun p ↦ ?_
  simp

/-- In weight two the integrand of the Petersson product is invariant under all matrices of positive
determinant. -/
theorem petersson_slash_two {A : GL (Fin 2) ℝ} (hA : 0 < A.det.val) (f g : ℍ → ℂ) (τ : ℍ) :
    petersson 2 (f ∣[(2 : ℤ)] A) (g ∣[(2 : ℤ)] A) τ = petersson 2 f g (A • τ) := by
  rw [petersson_slash, sub_self, zpow_zero, one_mul, σ, if_pos hA, ContinuousAlgEquiv.refl_apply]

/-- Proportional matrices move the points alike. -/
theorem smul_eq_of_smul {A B : GL (Fin 2) ℝ} {c : ℝ} (h : A.val = c • B.val) (τ : ℍ) :
    A • τ = B • τ := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact A.ne_zero (h.trans (zero_smul _ _))
  have hAB : A = .scalar (Fin 2) (Units.mk0 c hc) * B := Matrix.GeneralLinearGroup.ext fun i j ↦ by
    rw [h]
    simp
  rw [hAB, mul_smul, glScalar_smul]

/-- The integral matrices in a group of real matrices. -/
abbrev integralPart (Γ : Subgroup (GL (Fin 2) ℝ)) : Subgroup SL(2, ℤ) :=
  Γ.comap (mapGL ℝ)

variable {Γ : Subgroup (GL (Fin 2) ℝ)}

/-- The translates of a cusp form are continuous. -/
theorem continuous_slash (f : CuspForm Γ 2) (A : GL (Fin 2) ℝ) : Continuous (⇑f ∣[(2 : ℤ)] A) := by
  have h : Continuous (CuspForm.translate f A) := by fun_prop
  exact h

/-- The integral that belongs to a matrix in a double coset. -/
def pairing (f g : CuspForm Γ 2) (A : GL (Fin 2) ℝ) : ℂ :=
  ∫ τ, (weight (integralPart Γ) (A • τ) : ℂ) * ((weight (integralPart Γ) τ : ℂ) *
    petersson 2 (⇑g ∣[(2 : ℤ)] A) f τ)

/-- Proportional matrices have the same integral. -/
theorem pairing_eq_of_smul (f g : CuspForm Γ 2) {A B : GL (Fin 2) ℝ} {c : ℝ}
    (h : A.val = c • B.val) : pairing f g A = pairing f g B := by
  simp only [pairing, smul_eq_of_smul h, slash_eq_of_smul h]

variable [Γ.IsArithmetic]

/-- The integrand for two translates is bounded. -/
theorem exists_petersson_slash_le (f g : CuspForm Γ 2) {A B : GL (Fin 2) ℝ} (hA : 0 < A.det.val)
    (hB : 0 < B.det.val) :
    ∃ C, ∀ τ, ‖petersson 2 (⇑f ∣[(2 : ℤ)] A) (⇑g ∣[(2 : ℤ)] B) τ‖ ≤ C := by
  have h (u v : ℍ → ℂ) (τ : ℍ) : ‖petersson 2 u v τ‖ = ‖u τ‖ * ‖v τ‖ * τ.im ^ 2 := by
    simp [petersson]
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left 2 Γ f f
  obtain ⟨D, hD⟩ := CuspFormClass.petersson_bounded_left 2 Γ g g
  refine ⟨C + D, fun τ ↦ ?_⟩
  have h1 := hC (A • τ)
  have h2 := hD (B • τ)
  rw [← petersson_slash_two hA, h] at h1
  rw [← petersson_slash_two hB, h] at h2
  rw [h]
  nlinarith [sq_nonneg (‖(⇑f ∣[(2 : ℤ)] A) τ‖ * τ.im - ‖(⇑g ∣[(2 : ℤ)] B) τ‖ * τ.im),
    mul_nonneg (mul_nonneg (norm_nonneg ((⇑f ∣[(2 : ℤ)] A) τ)) (norm_nonneg ((⇑g ∣[(2 : ℤ)] B) τ)))
      (sq_nonneg τ.im)]

/-- The integrand for two translates is integrable against the weight of the fundamental domain. -/
theorem integrable_weight_mul (f g : CuspForm Γ 2) {A B : GL (Fin 2) ℝ} (hA : 0 < A.det.val)
    (hB : 0 < B.det.val) : Integrable fun τ ↦ (weight (integralPart Γ) τ : ℂ) *
      petersson 2 (⇑f ∣[(2 : ℤ)] A) (⇑g ∣[(2 : ℤ)] B) τ := by
  obtain ⟨C, hC⟩ := exists_petersson_slash_le f g hA hB
  have hf := continuous_slash f A
  have hg := continuous_slash g B
  exact (integrable_weight _).ofReal.mul_bdd (petersson_continuous 2 hf hg).aestronglyMeasurable
    (ae_of_all _ hC)

omit [Γ.IsArithmetic] in
/-- A form is invariant under the integral matrices of its group. -/
theorem slash_mapGL (f : CuspForm Γ 2) (γ : integralPart Γ) :
    ⇑f ∣[(2 : ℤ)] mapGL ℝ (γ : SL(2, ℤ)) = f :=
  SlashInvariantFormClass.slash_action_eq f _ γ.2

/-- Unfolding for the right coset of a matrix. -/
theorem hasSum_pairing_mul (f g : CuspForm Γ 2) {C : GL (Fin 2) ℝ} (hC : 0 < C.det.val) :
    HasSum (fun γ : integralPart Γ ↦ pairing f g (mapGL ℝ (γ : SL(2, ℤ)) * C))
      (2 * ∫ τ, (weight (integralPart Γ) τ : ℂ) * petersson 2 (⇑g ∣[(2 : ℤ)] C) f τ) := by
  have h1 : Integrable fun τ ↦ (weight (integralPart Γ) τ : ℂ) *
      petersson 2 (⇑g ∣[(2 : ℤ)] C) f τ := by
    have h2 := integrable_weight_mul g f hC (B := 1) (by simp)
    rwa [SlashAction.slash_one] at h2
  have h2 := measurePreserving_smul C⁻¹ (volume : Measure ℍ)
  have h3 := hasSum_integral_weight (integralPart Γ) (h2.integrable_comp_of_integrable h1)
  simp only [Function.comp_apply] at h3
  rw [integral_smul_eq_self (fun τ ↦ (weight (integralPart Γ) τ : ℂ) *
    petersson 2 (⇑g ∣[(2 : ℤ)] C) f τ)] at h3
  refine h3.congr_fun fun γ ↦ ?_
  rw [← integral_smul_eq_self _ (g := C)]
  simp only [pairing, mul_smul, inv_smul_smul, SlashAction.slash_mul, slash_mapGL]
  rfl

/-- Unfolding for the inverses of the right coset of a matrix. -/
theorem hasSum_pairing_inv (f g : CuspForm Γ 2) {B : GL (Fin 2) ℝ} (hB : 0 < B.det.val) :
    HasSum (fun γ : integralPart Γ ↦ pairing f g (mapGL ℝ (γ : SL(2, ℤ)) * B)⁻¹)
      (2 * ∫ τ, (weight (integralPart Γ) τ : ℂ) * petersson 2 g (⇑f ∣[(2 : ℤ)] B) τ) := by
  have h1 : Integrable fun τ ↦ (weight (integralPart Γ) τ : ℂ) *
      petersson 2 g (⇑f ∣[(2 : ℤ)] B) τ := by
    have h2 := integrable_weight_mul g f (A := 1) (by simp) hB
    rwa [SlashAction.slash_one] at h2
  have h2 := measurePreserving_smul B⁻¹ (volume : Measure ℍ)
  have h3 := hasSum_integral_weight (integralPart Γ) (h2.integrable_comp_of_integrable h1)
  simp only [Function.comp_apply] at h3
  rw [integral_smul_eq_self (fun τ ↦ (weight (integralPart Γ) τ : ℂ) *
    petersson 2 g (⇑f ∣[(2 : ℤ)] B) τ)] at h3
  refine h3.congr_fun fun γ ↦ ?_
  rw [← integral_smul_eq_self _ (g := (mapGL ℝ (γ : SL(2, ℤ)))⁻¹), pairing]
  have hA : 0 < (mapGL ℝ (γ : SL(2, ℤ)) * B)⁻¹.det.val := by
    rw [map_inv, map_mul, det_mapGL, one_mul, Units.val_inv_eq_inv_val]
    exact inv_pos.2 hB
  have h4 : (⇑f ∣[(2 : ℤ)] B) ∣[(2 : ℤ)] (mapGL ℝ (γ : SL(2, ℤ)) * B)⁻¹ = f := by
    rw [← SlashAction.slash_mul, mul_inv_rev, mul_inv_cancel_left, ← map_inv]
    exact slash_mapGL f γ⁻¹
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  have h5 : (γ : SL(2, ℤ)) • (mapGL ℝ (γ : SL(2, ℤ)))⁻¹ • τ = τ :=
    smul_inv_smul (mapGL ℝ (γ : SL(2, ℤ))) τ
  have h6 : B⁻¹ • (mapGL ℝ (γ : SL(2, ℤ)))⁻¹ • τ = (mapGL ℝ (γ : SL(2, ℤ)) * B)⁻¹ • τ := by
    rw [smul_smul, mul_inv_rev]
  dsimp only
  rw [h5, h6, ← petersson_slash_two hA, h4]
  ring

variable [Γ.HasDetOne]

/-- **Adjoint double cosets.**  Let `T` and `T'` be sums of translates by matrices `B x` and `C y`.
If the inverses of the cosets `Γ (B x)` are the cosets `Γ (C y)`, up to scalars, then `T'` is
adjoint to `T` for the Petersson product. -/
theorem peterssonProduct_eq_of_equiv {X Y : Type*} [Fintype X] [Fintype Y] {B : X → GL (Fin 2) ℝ}
    {C : Y → GL (Fin 2) ℝ} (hB : ∀ x, 0 < (B x).det.val) (hC : ∀ y, 0 < (C y).det.val)
    (e : X × integralPart Γ ≃ Y × integralPart Γ)
    (he : ∀ p, ∃ c : ℝ, ((mapGL ℝ (p.2 : SL(2, ℤ)) * B p.1)⁻¹).val =
      c • (mapGL ℝ ((e p).2 : SL(2, ℤ)) * C (e p).1).val) {f f' g g' : CuspForm Γ 2}
    (hf : ⇑f' = ∑ x, ⇑f ∣[(2 : ℤ)] B x) (hg : ⇑g' = ∑ y, ⇑g ∣[(2 : ℤ)] C y) :
    CuspForm.peterssonProduct Γ 2 f' g = CuspForm.peterssonProduct Γ 2 f g' := by
  have h1 : CuspForm.peterssonProduct Γ 2 f' g = ∑ x, ∫ τ, (weight (integralPart Γ) τ : ℂ) *
      petersson 2 g (⇑f ∣[(2 : ℤ)] B x) τ := by
    rw [peterssonProduct_eq_integral, ← integral_finsetSum]
    · refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
      simp only [petersson, hf, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    · intro x _
      have h2 := integrable_weight_mul g f (A := 1) (by simp) (hB x)
      rwa [SlashAction.slash_one] at h2
  have h2 : CuspForm.peterssonProduct Γ 2 f g' = ∑ y, ∫ τ, (weight (integralPart Γ) τ : ℂ) *
      petersson 2 (⇑g ∣[(2 : ℤ)] C y) f τ := by
    rw [peterssonProduct_eq_integral, ← integral_finsetSum]
    · refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
      simp only [petersson, hg, Finset.sum_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
    · intro y _
      have h2 := integrable_weight_mul g f (hC y) (B := 1) (by simp)
      rwa [SlashAction.slash_one] at h2
  have h3 : HasSum (fun p : X × integralPart Γ ↦
      pairing f g (mapGL ℝ (p.2 : SL(2, ℤ)) * B p.1)⁻¹)
      (∑ x, 2 * ∫ τ, (weight (integralPart Γ) τ : ℂ) * petersson 2 g (⇑f ∣[(2 : ℤ)] B x) τ) := by
    refine hasSum_prod_of_fintype fun x ↦ ?_
    have h := hasSum_pairing_inv f g (hB x)
    exact h
  have h4 : HasSum (fun p : Y × integralPart Γ ↦ pairing f g (mapGL ℝ (p.2 : SL(2, ℤ)) * C p.1))
      (∑ y, 2 * ∫ τ, (weight (integralPart Γ) τ : ℂ) * petersson 2 (⇑g ∣[(2 : ℤ)] C y) f τ) := by
    refine hasSum_prod_of_fintype fun y ↦ ?_
    have h := hasSum_pairing_mul f g (hC y)
    exact h
  have h5 := h3.unique ((e.hasSum_iff.2 h4).congr_fun fun p ↦ by
    obtain ⟨c, hc⟩ := he p
    exact pairing_eq_of_smul f g hc)
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← h1, ← h2] at h5
  exact mul_left_cancel₀ two_ne_zero h5

end ComplementaryLemmas.WeightTwoPeriods
