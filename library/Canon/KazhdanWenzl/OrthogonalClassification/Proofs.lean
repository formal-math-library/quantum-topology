/-
The proof of the classification of braided categories with the fusion rules of O(N).
-/
import Canon.KazhdanWenzl.OrthogonalClassification.Statements
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.Orthogonal

/-!
# The classification of braided categories with the fusion rules of `O(N)`, proved

* `TubaWenzl.orthogonal_classification_proved`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl

universe v u

-- The instances that the statement picks with its smaller imports.
attribute [local instance 10] DivisionRing.toRing IsAlgClosed.instInfinite CharZero.infinite

namespace TubaWenzl

/-- The parameters of the statement: `q` is not a root of unity, `r` one of the powers of `q`
of the classification and `d` the loop value, or `q = r = ±1`. -/
private theorem isAllowed_of_parameters {N : ℕ} {q r d : ℂ}
    (h : (q ≠ 0 ∧ ¬ IsOfFinOrder q ∧
        (Even N ∧ r = q ^ ((N : ℤ) - 1) ∨
          Odd N ∧ (r = q ^ ((N : ℤ) - 1) ∨ r = -q ^ ((N : ℤ) - 1))) ∧
        d = 1 + (r - r⁻¹) / (q - q⁻¹)) ∨
      ((q = 1 ∨ q = -1) ∧ r = q ∧ (d = (N : ℂ) ∨ Odd N ∧ d = 2 - (N : ℂ)))) :
    (q ≠ 0 ∧ ¬ IsOfFinOrder q ∧
        (Even N ∧ (r = q ^ ((N : ℤ) - 1) ∨ r = -q ^ (1 - (N : ℤ))) ∨
          Odd N ∧ (r = q ^ ((N : ℤ) - 1) ∨ r = -q ^ ((N : ℤ) - 1) ∨
            r = q ^ (1 - (N : ℤ)) ∨ r = -q ^ (1 - (N : ℤ)))) ∧
        d = 1 + (r - r⁻¹) / (q - q⁻¹)) ∨
      ((q = 1 ∨ q = -1) ∧ r = q ∧ (d = (N : ℂ) ∨ Odd N ∧ d = 2 - (N : ℂ))) := by
  rcases h with ⟨h0, h1, ⟨he, h2⟩ | ⟨he, h2 | h2⟩, h3⟩ | h
  · exact Or.inl ⟨h0, h1, Or.inl ⟨he, Or.inl h2⟩, h3⟩
  · exact Or.inl ⟨h0, h1, Or.inr ⟨he, Or.inl h2⟩, h3⟩
  · exact Or.inl ⟨h0, h1, Or.inr ⟨he, Or.inr (Or.inl h2)⟩, h3⟩
  · exact Or.inr h

/-- **Classification of braided categories with the fusion rules of `O(N)`, `3 ≤ N`** (Tuba and
Wenzl).

Route: Tuba–Wenzl, Corollary 9.5 with Theorem 9.3. The category is labelled by the diagrams of
`O(N)` (`TubaWenzl.exists_determined_labelling_orthogonal`). The form of its eigenvalues (Lemma 6.3)
and the values of `r` (Lemma 8.4; in the corollary Theorem 6.4 of Wenzl's paper on the types `B`,
`C` and `D`, and at `q = 1` Corollary 3.5 of his paper on Brauer's algebras) are
`TubaWenzl.exists_hasFamilyData_permissibleOrthogonal`, with a fourth root of unity `γ`; the
symmetries of Section 7.8 bring them to the listed form (`TubaWenzl.exists_orthogonal_parameters`).
Crossings and cups over caps generate the endomorphisms of the tensor powers (Theorem 8.5), as a
model with these parameters has the same dimensions
(`TubaWenzl.Tower.genHom_surjective_of_finrank_le`). Departure: the source compares the algebras of
these endomorphisms with those of tangles and gets an equivalence of the categories from them
(Theorems 4.8 and 3.5). Here the category itself is a Kauffman quotient if `γ ^ 2 = 1`
(`TubaWenzl.isKauffmanQuotient_of_familyData`), and if `γ ^ 2 = -1`, its twist by `γ⁻¹` along the
parity of the diagrams is one. The eigenvalues of any category with an equivalence of this kind
follow from the skein relations (`TubaWenzl.IsKauffmanQuotient.eigenvalues_of_equivalence`). -/
theorem orthogonal_classification_proved (N : ℕ) (hN : 3 ≤ N)
    (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [IsSemisimple C]
    [IsTensor ℂ C]
    (i : GrothendieckRing (FDRep.IsPolynomial
        (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory ≃+* GrothendieckRing C)
    (hi : i '' GrothendieckRing.simpleClasses (FDRep.IsPolynomial
        (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory =
      GrothendieckRing.simpleClasses C)
    (X : C) [Simple X]
    (hX : i (GrothendieckRing.mk
        (⟨FDRep.vector (Matrix.orthogonalGroup (Fin N) ℂ).subtype,
          FDRep.isPolynomial_vector _⟩ : (FDRep.IsPolynomial
            (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory)) =
      GrothendieckRing.mk X) :
    let fits : ∀ {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
        [BraidedCategory A], A → ℂ → ℂ → ℂ → Prop :=
      fun {A} _ _ _ _ _ Y q r d =>
        ∃ (D : Type u) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear ℂ D)
          (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
          (_ : BraidedCategory D) (V : D),
          IsKauffmanQuotient ℂ V (q - q⁻¹) r d ∧
            ∃ (F : A ⥤ D) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj Y ≅ V)
    let allowed : ℂ → ℂ → ℂ → Prop := fun q r d =>
      (q ≠ 0 ∧ ¬ IsOfFinOrder q ∧
        (Even N ∧ (r = q ^ ((N : ℤ) - 1) ∨ r = -q ^ (1 - (N : ℤ))) ∨
          Odd N ∧ (r = q ^ ((N : ℤ) - 1) ∨ r = -q ^ ((N : ℤ) - 1) ∨
            r = q ^ (1 - (N : ℤ)) ∨ r = -q ^ (1 - (N : ℤ)))) ∧
        d = 1 + (r - r⁻¹) / (q - q⁻¹)) ∨
      ((q = 1 ∨ q = -1) ∧ r = q ∧ (d = (N : ℂ) ∨ Odd N ∧ d = 2 - (N : ℂ)))
    (∀ A : C, Simple A → ∃ n, Nontrivial (A ⟶ BraidRep.tensorPow X n)) ∧
    ∃ γ : Grading (Multiplicative (ZMod 2)) C,
      (∀ (A : C) (n : ℕ), Simple A → Nontrivial (A ⟶ BraidRep.tensorPow X n) →
        γ.component (Multiplicative.ofAdd (n : ZMod 2)) A) ∧
      (∃ q r d : ℂ, allowed q r d ∧
        (fits X q r d ∨ ∃ (ξ : ℂˣ) (hξ : ξ ^ 4 = 1), (ξ : ℂ) ^ 2 = -1 ∧
          fits (A := (ParityTwist γ ξ hξ).1) X q r d)) ∧
      ∀ q r d : ℂ, allowed q r d →
        (fits X q r d → braidingEigenvalues ℂ X = {q, -q⁻¹, r⁻¹}) ∧
        ∀ (ξ : ℂˣ) (hξ : ξ ^ 4 = 1), (ξ : ℂ) ^ 2 = -1 →
          fits (A := (ParityTwist γ ξ hξ).1) X q r d →
            braidingEigenvalues ℂ (C := (ParityTwist γ ξ hξ).1) X = {q, -q⁻¹, r⁻¹} ∧
              braidingEigenvalues ℂ X = {(ξ : ℂ)⁻¹ * q, -((ξ : ℂ)⁻¹ * q⁻¹), (ξ : ℂ)⁻¹ * r⁻¹} := by
  intro fits allowed
  obtain ⟨h₂, h₁₁⟩ := two_mem_permissibleOrthogonal (N := N) (by omega)
  have hconn : IsConnectedBelow (permissibleOrthogonal N) :=
    .of_le mem_permissibleOrthogonal_of_le
  let 𝒞 : BraidedCategorification.{0, 1, v, u} ℂ (GrothendieckRing.simpleClasses
      (FDRep.IsPolynomial (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory) :=
    { C := C, iso := ⟨i, hi⟩ }
  obtain ⟨L₀, hL₀, ⟨e₀⟩, -⟩ := exists_determined_labelling_orthogonal hN 𝒞 𝒞 X hX
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  obtain ⟨L, hL, rfl⟩ := hL₀.exists_at_oneBox (C := C) e₀
  obtain ⟨hsimple, γ, hγX, hγ⟩ := exists_parityGrading_tensorPow 𝒞 hL hconn
  obtain ⟨q, g, hq, hg, hdata⟩ := exists_hasFamilyData_permissibleOrthogonal hN 𝒞 L hL
  refine ⟨hsimple, γ, fun A n hA hn => hγ A n hA hn, ?_, fun p r d hallow => ?_⟩
  · -- existence of the parameters
    have hg' : g ^ 2 = 1 ∨ g ^ 2 = -1 := sq_eq_one_iff.1 (by rw [← pow_mul]; exact hg)
    rcases hg' with hg2 | hg2
    · have hK := isKauffmanQuotient_of_familyData hN 𝒞 hL hq hg2 hdata
      obtain ⟨q', r', d', hok, e₁, e₂, e₃⟩ :=
        exists_orthogonal_parameters (N := N) (by omega) hq hg2
      rw [e₁, e₂, e₃] at hK
      exact ⟨q', r', d', isAllowed_of_parameters hok, Or.inl ⟨C, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, L oneBox, hK,
        𝟭 C, inferInstance, ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance,
          inferInstance⟩, inferInstance⟩, ⟨Iso.refl _⟩⟩⟩
    · have hg0 : g ≠ 0 := fun h0 => by simp [h0] at hg
      let ξ : ℂˣ := (Units.mk0 g hg0)⁻¹
      have hξ2 : (ξ : ℂ) ^ 2 = -1 := by
        simp only [ξ, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, hg2, inv_neg, inv_one]
      have hξ : ξ ^ 4 = 1 := Units.ext (by
        rw [Units.val_pow_eq_pow_val, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hξ2]; norm_num)
      let 𝒟 := 𝒞.parityTwist γ ξ hξ
      have hLD : IsBoxRuleLabelling (C := 𝒟.C) (permissibleOrthogonal N) L := hL
      obtain ⟨q₂, g₂, hq₂, hg₂, hdata₂⟩ :=
        exists_hasFamilyData_permissibleOrthogonal hN 𝒟 L hLD
      have hmoved : HasEigenvalues (C := 𝒟.C) (L oneBox) (L twoRow) (L twoCol)
          ((ξ : ℂ) * (g * q)) ((ξ : ℂ) * (-g * (q : ℂ)⁻¹))
          ((ξ : ℂ) * (g * (1 * (q : ℂ) ^ (N - 1))⁻¹)) :=
        ⟨⟨hdata.1.1.1, (𝒞.rSymbol_parityTwist_iff γ ξ hξ _ _ hγX _).2 hdata.1.1.2⟩,
          ⟨hdata.1.2.1.1, (𝒞.rSymbol_parityTwist_iff γ ξ hξ _ _ hγX _).2 hdata.1.2.1.2⟩,
          hdata.1.2.2.1, (𝒞.rSymbol_parityTwist_iff γ ξ hξ _ _ hγX _).2 hdata.1.2.2.2⟩
      obtain ⟨ea, eb, -⟩ := hdata₂.1.unique hmoved
      have hg₂2 : g₂ ^ 2 = 1 := by
        have := congrArg₂ (· * ·) ea eb
        have hq0 := q.ne_zero
        have hq₂0 := q₂.ne_zero
        have hξg : (ξ : ℂ) ^ 2 * g ^ 2 = 1 := by rw [hξ2, hg2]; norm_num
        field_simp at this
        linear_combination -this + hξg
      have hK := isKauffmanQuotient_of_familyData hN 𝒟 hLD hq₂ hg₂2 hdata₂
      obtain ⟨q', r', d', hok, e₁, e₂, e₃⟩ :=
        exists_orthogonal_parameters (N := N) (by omega) hq₂ hg₂2
      rw [e₁, e₂, e₃] at hK
      exact ⟨q', r', d', isAllowed_of_parameters hok, Or.inr ⟨ξ, hξ, hξ2,
        (ParityTwist γ ξ hξ).1, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, L oneBox, hK, 𝟭 _, inferInstance,
        ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
          inferInstance⟩, ⟨Iso.refl _⟩⟩⟩
  · -- the eigenvalues
    have hp : p ≠ 0 := by
      rcases hallow with ⟨h, -⟩ | ⟨h | h, -⟩
      · exact h
      · simp [h]
      · simp [h]
    have hqq : g * (q : ℂ) ≠ -g * (q : ℂ)⁻¹ := fun e => sq_ne_neg_one_of_classicalValue hq (by
      have := q.ne_zero
      have hg0 : g ≠ 0 := fun h0 => by simp [h0] at hg
      field_simp at e
      linear_combination e)
    have hroots : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → a ≠ b → a - a⁻¹ = p - p⁻¹ → b - b⁻¹ = p - p⁻¹ →
        ({a, b, r⁻¹} : Set ℂ) = {p, -p⁻¹, r⁻¹} := fun a b ha hb hab ea eb => by
      rcases eq_or_eq_neg_inv hp ha ea with rfl | rfl <;>
        rcases eq_or_eq_neg_inv hp hb eb with rfl | rfl
      · exact absurd rfl hab
      · rfl
      · exact Set.insert_comm _ _ _
      · exact absurd rfl hab
    have hg0 : g ≠ 0 := fun h0 => by simp [h0] at hg
    have hsq := IsBoxRuleLabelling.hasThreeSummandSquare (C := C) ℂ hL h₂ h₁₁
    refine ⟨?_, fun ξ hξ hξ2 => ?_⟩
    · rintro ⟨D, _, _, _, _, _, _, _, V, hV, F, _, hF, ⟨e⟩⟩
      obtain ⟨hc, ha, hb⟩ := hV.eigenvalues_of_equivalence hF e hsq hdata.1
      show {μ : ℂ | ∃ (W : C) (f : W ⟶ L oneBox ⊗ L oneBox),
        f ≠ 0 ∧ f ≫ (β_ (L oneBox) (L oneBox)).hom = μ • f} = _
      rw [hsq.setOf_eigenvalue_eq hdata.1, hc]
      exact hroots _ _ (mul_ne_zero hg0 q.ne_zero)
        (mul_ne_zero (neg_ne_zero.2 hg0) (inv_ne_zero q.ne_zero)) hqq ha hb
    · let 𝒟 := 𝒞.parityTwist γ ξ hξ
      have hmoved : HasEigenvalues (C := 𝒟.C) (L oneBox) (L twoRow) (L twoCol)
          ((ξ : ℂ) * (g * q)) ((ξ : ℂ) * (-g * (q : ℂ)⁻¹))
          ((ξ : ℂ) * (g * (1 * (q : ℂ) ^ (N - 1))⁻¹)) :=
        ⟨⟨hdata.1.1.1, (𝒞.rSymbol_parityTwist_iff γ ξ hξ _ _ hγX _).2 hdata.1.1.2⟩,
          ⟨hdata.1.2.1.1, (𝒞.rSymbol_parityTwist_iff γ ξ hξ _ _ hγX _).2 hdata.1.2.1.2⟩,
          hdata.1.2.2.1, (𝒞.rSymbol_parityTwist_iff γ ξ hξ _ _ hγX _).2 hdata.1.2.2.2⟩
      have : IsSemisimple 𝒟.C := 𝒟.isSemisimple
      have : IsTensor ℂ 𝒟.C := 𝒟.isTensor
      have hsq' := IsBoxRuleLabelling.hasThreeSummandSquare (C := 𝒟.C) ℂ
        (S := permissibleOrthogonal N) (Y := L) hL h₂ h₁₁
      rintro ⟨D, _, _, _, _, _, _, _, V, hV, F, _, hF, ⟨e⟩⟩
      have hT : IsTensor ℂ (ParityTwist γ ξ hξ).1 := 𝒟.isTensor
      have hS : IsSemisimple (ParityTwist γ ξ hξ).1 := 𝒟.isSemisimple
      obtain ⟨hc, ha, hb⟩ := IsKauffmanQuotient.eigenvalues_of_equivalence hV hF e hsq' hmoved
      have key : ({(ξ : ℂ) * (g * q), (ξ : ℂ) * (-g * (q : ℂ)⁻¹),
          (ξ : ℂ) * (g * (1 * (q : ℂ) ^ (N - 1))⁻¹)} : Set ℂ) = {p, -p⁻¹, r⁻¹} := by
        rw [hc]
        exact hroots _ _ (mul_ne_zero ξ.ne_zero (mul_ne_zero hg0 q.ne_zero))
          (mul_ne_zero ξ.ne_zero (mul_ne_zero (neg_ne_zero.2 hg0) (inv_ne_zero q.ne_zero)))
          (fun h => hqq (mul_left_cancel₀ ξ.ne_zero h)) ha hb
      refine ⟨?_, ?_⟩
      · exact (hsq'.setOf_eigenvalue_eq hmoved).trans key
      · show {μ : ℂ | ∃ (W : C) (f : W ⟶ L oneBox ⊗ L oneBox),
          f ≠ 0 ∧ f ≫ (β_ (L oneBox) (L oneBox)).hom = μ • f} = _
        rw [hsq.setOf_eigenvalue_eq hdata.1]
        have h' := congrArg (Set.image ((ξ : ℂ)⁻¹ * ·)) key
        simp only [Set.image_insert_eq, Set.image_singleton, mul_neg,
          inv_mul_cancel_left₀ ξ.ne_zero] at h'
        exact h'

end TubaWenzl
