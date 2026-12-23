/-
A factorizing pair is unique up to sign.
-/
import Canon.Lemmas.TensorCat.LyubashenkoEndFactorizing

/-!
# Axiom (f) fixes an integral up to sign

The copairing of the end of a ribbon category turns a multiple `a l` of an integral into `a` times
the element matched with `l`, and the two have value one only when `a² = 1`.  So of the multiples of
an integral in a factorizing pair just the integral and its negative are in one.  In a unimodular
finite ribbon category the integrals form a line, so a factorizing pair is unique up to sign.

## Main results

* `Checks.KerlerLyubashenko.isFactorizingPair_smul_iff`: the multiples in a factorizing pair.
* `Checks.KerlerLyubashenko.eq_or_eq_neg_of_isFactorizingPair`: a factorizing pair is unique up to
  sign.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Checks.KerlerLyubashenko

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [Simple (𝟙_ C)]
  [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
  {E : RibbonCategory.LyubashenkoEnd C} {l : E.obj ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ E.obj}

/-- Of the multiples of the integral of a factorizing pair just the integral and its negative are in
a factorizing pair, with the same multiple of the cointegral. -/
theorem isFactorizingPair_smul_iff (h : E.IsFactorizingPair l L) (a : k) (L' : 𝟙_ C ⟶ E.obj) :
    E.IsFactorizingPair (a • l) L' ↔ (a = 1 ∨ a = -1) ∧ L' = a • L := by
  have hf : E.one ≫ E.ribbon.inv ≫ E.comul ≫ (E.ribbon.hom ⊗ₘ E.ribbon.hom) ≫
      (a • l) ▷ E.obj ≫ (λ_ E.obj).hom = a • L := by
    rw [MonoidalLinear.smul_whiskerRight]
    simp only [Linear.smul_comp, Linear.comp_smul, h.copairing_integral]
  constructor
  · intro h'
    have hL : L' = a • L := h'.copairing_integral.symm.trans hf
    refine ⟨?_, hL⟩
    have h1 := h'.cointegral_integral
    rw [hL, Linear.smul_comp, Linear.comp_smul, h.cointegral_integral, smul_smul] at h1
    have h2 : (a * a - 1) • 𝟙 (𝟙_ C) = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact mul_self_eq_one_iff.1 (sub_eq_zero.1 h3)
    · exact absurd h3 (id_nonzero _)
  · rintro ⟨ha, rfl⟩
    have haa : a * a = 1 := mul_self_eq_one_iff.2 ha
    refine ⟨?_, ?_, ?_, ?_, ?_, hf⟩
    · simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
        h.comul_integral]
    · simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        h.cointegral_mul]
    · rw [Linear.smul_comp, Linear.comp_smul, h.cointegral_integral, smul_smul, haa, one_smul]
    · rw [Linear.smul_comp, h.cointegral_antipode]
    · rw [Linear.comp_smul, h.antipode_integral]

/-- In a unimodular finite ribbon category axiom `(f)` fixes a nonzero integral up to sign: two
factorizing pairs are equal or each the negative of the other. -/
theorem eq_or_eq_neg_of_isFactorizingPair [IsAlgClosed k] [IsFiniteTensorCategory k C]
    (hC : IsUnimodularCategory k C) (h : E.IsFactorizingPair l L) {l' : E.obj ⟶ 𝟙_ C}
    {L' : 𝟙_ C ⟶ E.obj} (h' : E.IsFactorizingPair l' L') :
    l' = l ∧ L' = L ∨ l' = -l ∧ L' = -L := by
  obtain ⟨l₀, -, -, -, -, hu, -⟩ := RibbonCategory.LyubashenkoEnd.exists_integral_cointegral k hC E
  obtain ⟨b, rfl⟩ := hu l (E.isTwoSidedIntegral_iff_comul.2 h.comul_integral)
  obtain ⟨c, rfl⟩ := hu l' (E.isTwoSidedIntegral_iff_comul.2 h'.comul_integral)
  have hb : b ≠ 0 := by
    rintro rfl
    refine id_nonzero (𝟙_ C) ?_
    rw [← h.cointegral_integral, zero_smul, Limits.comp_zero]
  have e : c • l₀ = (c * b⁻¹) • b • l₀ := by
    rw [smul_smul, inv_mul_cancel_right₀ hb]
  rw [e] at h' ⊢
  obtain ⟨ha | ha, rfl⟩ := (isFactorizingPair_smul_iff k h _ _).1 h'
  · exact .inl (by simp [ha])
  · exact .inr (by simp [ha])

end Checks.KerlerLyubashenko
