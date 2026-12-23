/-
Splitting a Frobenius algebra along a bimodule idempotent.
-/
import Canon.Lemmas.DefectTQFT.Walls.Indecomposable.CentralIdempotent
import Canon.Lemmas.DefectTQFT.Walls.SymmetricForm

/-!
# Products of Frobenius algebras

* `DefectTQFT.Walls.formSymmetric_retract`: a symmetric form restricts to a symmetric form.
* `DefectTQFT.Walls.exists_frobenius_retract`: the image of a bimodule idempotent of a
  Δ-separable symmetric Frobenius algebra is one, the projection being a morphism of algebras.
* `DefectTQFT.Walls.exists_product_of_idempotent`: an idempotent other than zero and the identity
  splits the algebra into a product of two nonzero ones.
* `DefectTQFT.Walls.exists_idempotent_of_product`: conversely.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj ComonObj PivotalCategoryB
open TensorCat (IsDeltaSeparableSymmetric coevaluationPivotal)

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Rigid

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The pivotal coevaluation is dinatural. -/
theorem coevaluationPivotal_comp_whiskerLeft {A Y : C} (i : Y ⟶ A) :
    coevaluationPivotal Y ≫ (Yᘁ : C) ◁ i =
      coevaluationPivotal A ≫ rightAdjointMate i ▷ A := by
  have h : (pivotalIso Y).inv ≫ i =
      rightAdjointMate (rightAdjointMate i) ≫ (pivotalIso A).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact pivotalIso_naturality i
  simp only [coevaluationPivotal, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp,
    coevaluation_comp_rightAdjointMate_assoc, ← whisker_exchange]

omit [PivotalCategoryB C] in
/-- The first map to the dual of a restricted form. -/
theorem formMapRight_retract {A Y : C} (b : A ⊗ A ⟶ 𝟙_ C) (i : Y ⟶ A) :
    formMapRight ((i ⊗ₘ i) ≫ b) = i ≫ formMapRight b ≫ rightAdjointMate i := by
  refine curry_injective ?_
  rw [formMapRight_evaluation]
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, formMapRight_evaluation,
    MonoidalCategory.tensorHom_def, Category.assoc]

/-- The second map to the dual of a restricted form. -/
theorem formMapPivotal_retract {A Y : C} (b : A ⊗ A ⟶ 𝟙_ C) (i : Y ⟶ A) :
    formMapPivotal ((i ⊗ₘ i) ≫ b) = i ≫ formMapPivotal b ≫ rightAdjointMate i := by
  calc formMapPivotal ((i ⊗ₘ i) ≫ b)
      = (λ_ Y).inv ≫ (coevaluationPivotal Y ≫ (Yᘁ : C) ◁ i) ▷ Y ≫
          (α_ (Yᘁ : C) A Y).hom ≫ (Yᘁ : C) ◁ (A ◁ i ≫ b) ≫ (ρ_ (Yᘁ : C)).hom := by
        simp only [formMapPivotal, MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ coevaluationPivotal A ▷ Y ⊗≫
          ((rightAdjointMate i ▷ (A ⊗ Y) ≫ (Yᘁ : C) ◁ (A ◁ i)) ≫ (Yᘁ : C) ◁ b) ⊗≫ 𝟙 _ := by
        rw [coevaluationPivotal_comp_whiskerLeft]; monoidal
    _ = 𝟙 _ ⊗≫ (coevaluationPivotal A ▷ Y ≫ ((Aᘁ : C) ⊗ A) ◁ i) ⊗≫
          (rightAdjointMate i ▷ (A ⊗ A) ≫ (Yᘁ : C) ◁ b) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = i ≫ formMapPivotal b ≫ rightAdjointMate i := by
        rw [← whisker_exchange, ← whisker_exchange]
        simp only [formMapPivotal]; monoidal

/-- A symmetric form restricts to a symmetric form. -/
theorem formSymmetric_retract {A Y : C} {b : A ⊗ A ⟶ 𝟙_ C} (hb : FormSymmetric b) (i : Y ⟶ A) :
    FormSymmetric ((i ⊗ₘ i) ≫ b) := by
  change formMapRight _ = formMapPivotal _
  rw [formMapRight_retract, formMapPivotal_retract, hb]

end Rigid

section Retract

variable {A : C} [FrobeniusObj A] {e : A ⟶ A}

omit [FrobeniusObj A] in
theorem whiskerRight_mul [MonObj A] (he : IsBimoduleEndo A e) {Z : C} (f : A ⟶ Z) :
    e ▷ A ≫ μ[A] ≫ f = μ[A] ≫ e ≫ f := by rw [reassoc_of% he.right]

omit [FrobeniusObj A] in
theorem whiskerLeft_mul [MonObj A] (he : IsBimoduleEndo A e) {Z : C} (f : A ⟶ Z) :
    A ◁ e ≫ μ[A] ≫ f = μ[A] ≫ e ≫ f := by rw [reassoc_of% he.left]

/-- A bimodule endomorphism passes through the comultiplication onto the first leg. -/
theorem comul_whiskerRight (he : IsBimoduleEndo A e) : Δ[A] ≫ e ▷ A = e ≫ Δ[A] := by
  have hp : (λ_ A).inv ≫ (η[A] ≫ e) ▷ A ≫ μ[A] = e := by
    rw [comp_whiskerRight, Category.assoc, he.right, MonObj.one_mul_assoc,
      Iso.inv_hom_id_assoc]
  conv_rhs => rw [← hp, Category.assoc, Category.assoc, FrobeniusObj.mul_comul' A]
  calc Δ[A] ≫ e ▷ A
      = Δ[A] ≫ ((λ_ A).inv ≫ (η[A] ≫ e) ▷ A ≫ μ[A]) ▷ A := by rw [hp]
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ Δ[A] ≫ (η[A] ≫ e) ▷ (A ⊗ A)) ⊗≫ μ[A] ▷ A := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A bimodule endomorphism passes through the comultiplication onto the second leg. -/
theorem comul_whiskerLeft (he : IsBimoduleEndo A e) : Δ[A] ≫ A ◁ e = e ≫ Δ[A] := by
  have hp : (ρ_ A).inv ≫ A ◁ (η[A] ≫ e) ≫ μ[A] = e := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, he.left, MonObj.mul_one_assoc,
      Iso.inv_hom_id_assoc]
  conv_rhs => rw [← hp, Category.assoc, Category.assoc, FrobeniusObj.mul_comul A]
  calc Δ[A] ≫ A ◁ e
      = Δ[A] ≫ A ◁ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ e) ≫ μ[A]) := by rw [hp]
    _ = 𝟙 _ ⊗≫ (Δ[A] ▷ 𝟙_ C ≫ (A ⊗ A) ◁ (η[A] ≫ e)) ⊗≫ A ◁ μ[A] := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable {Y : C} (i : Y ⟶ A) (r : A ⟶ Y)

omit [MonoidalCategory C] [FrobeniusObj A] in
theorem section_comp (hir : i ≫ r = 𝟙 Y) (hri : r ≫ i = e) : i ≫ e = i := by
  rw [← hri, reassoc_of% hir]

omit [MonoidalCategory C] [FrobeniusObj A] in
theorem comp_retraction (hir : i ≫ r = 𝟙 Y) (hri : r ≫ i = e) : e ≫ r = r := by
  rw [← hri, Category.assoc, hir, Category.comp_id]

variable (A) in
/-- The Frobenius structure on the image of a bimodule idempotent. -/
@[instance_reducible]
def retractFrobenius (he : IsBimoduleEndo A e) (hir : i ≫ r = 𝟙 Y) (hri : r ≫ i = e) :
    FrobeniusObj Y :=
  have hie := section_comp i r hir hri
  have her := comp_retraction i r hir hri
  have hmul : (r ⊗ₘ r) ≫ (i ⊗ₘ i) ≫ μ[A] ≫ r = μ[A] ≫ r := by
    rw [tensorHom_comp_tensorHom_assoc, hri, MonoidalCategory.tensorHom_def, Category.assoc,
        whiskerLeft_mul he,
      her, whiskerRight_mul he, her]
  have hmulI : (i ⊗ₘ i) ≫ μ[A] ≫ r ≫ i = (i ⊗ₘ i) ≫ μ[A] := by
    rw [hri, ← he.right, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, hie,
      Category.comp_id]
  have hcomulI : i ≫ Δ[A] ≫ (r ⊗ₘ r) ≫ (i ⊗ₘ i) = i ≫ Δ[A] := by
    rw [tensorHom_comp_tensorHom, hri, MonoidalCategory.tensorHom_def,
      reassoc_of% comul_whiskerRight he, comul_whiskerLeft he, reassoc_of% hie,
      reassoc_of% hie]
  have hr : IsSplitEpi r := ⟨⟨⟨i, hir⟩⟩⟩
  have hi : IsSplitMono i := ⟨⟨⟨r, hir⟩⟩⟩
  have hrl : IsSplitEpi (𝟙_ C ◁ r) := ⟨⟨⟨𝟙_ C ◁ i, by
    rw [← MonoidalCategory.whiskerLeft_comp, hir, MonoidalCategory.whiskerLeft_id]⟩⟩⟩
  have hrr : IsSplitEpi (r ▷ 𝟙_ C) := ⟨⟨⟨i ▷ 𝟙_ C, by
    rw [← comp_whiskerRight, hir, id_whiskerRight]⟩⟩⟩
  have hil : IsSplitMono (𝟙_ C ◁ i) := ⟨⟨⟨𝟙_ C ◁ r, by
    rw [← MonoidalCategory.whiskerLeft_comp, hir, MonoidalCategory.whiskerLeft_id]⟩⟩⟩
  have hir' : IsSplitMono (i ▷ 𝟙_ C) := ⟨⟨⟨r ▷ 𝟙_ C, by
    rw [← comp_whiskerRight, hir, id_whiskerRight]⟩⟩⟩
  { one := η[A] ≫ r
    mul := (i ⊗ₘ i) ≫ μ[A] ≫ r
    one_mul := by
      rw [← cancel_epi (𝟙_ C ◁ r), ← Category.assoc, ← id_tensorHom, ← tensorHom_id,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
        show (η[A] ≫ r) ⊗ₘ r = (η[A] ▷ A) ≫ (r ⊗ₘ r) by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp],
        Category.assoc, hmul, MonObj.one_mul_assoc, id_tensorHom, leftUnitor_naturality]
    mul_one := by
      rw [← cancel_epi (r ▷ 𝟙_ C), ← Category.assoc, ← id_tensorHom, ← tensorHom_id,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
        show r ⊗ₘ (η[A] ≫ r) = (A ◁ η[A]) ≫ (r ⊗ₘ r) by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp],
        Category.assoc, hmul, MonObj.mul_one_assoc, tensorHom_id, rightUnitor_naturality]
    mul_assoc := by
      have : IsSplitEpi ((r ⊗ₘ r) ⊗ₘ r) := ⟨⟨⟨(i ⊗ₘ i) ⊗ₘ i, by
        simp [tensorHom_comp_tensorHom, hir]⟩⟩⟩
      rw [← cancel_epi ((r ⊗ₘ r) ⊗ₘ r)]
      calc ((r ⊗ₘ r) ⊗ₘ r) ≫ ((i ⊗ₘ i) ≫ μ[A] ≫ r) ▷ Y ≫ (i ⊗ₘ i) ≫ μ[A] ≫ r
          = μ[A] ▷ A ≫ μ[A] ≫ r := by
            rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hmul, Category.comp_id,
              show (μ[A] ≫ r) ⊗ₘ r = μ[A] ▷ A ≫ (r ⊗ₘ r) by
                rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp],
              Category.assoc, hmul]
        _ = (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] ≫ r := MonObj.mul_assoc_assoc A _
        _ = _ := by
            rw [associator_naturality_assoc, ← id_tensorHom Y, tensorHom_comp_tensorHom_assoc,
              hmul, Category.comp_id,
              show r ⊗ₘ (μ[A] ≫ r) = A ◁ μ[A] ≫ (r ⊗ₘ r) by
                rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp],
              Category.assoc, hmul]
    counit := i ≫ ε[A]
    comul := i ≫ Δ[A] ≫ (r ⊗ₘ r)
    counit_comul := by
      rw [← cancel_mono (𝟙_ C ◁ i), Category.assoc, ← id_tensorHom, ← tensorHom_id,
        tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
        show (i ≫ ε[A]) ⊗ₘ i = (i ⊗ₘ i) ≫ (ε[A] ▷ A) by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id],
        Category.assoc, Category.assoc, reassoc_of% hcomulI, ComonObj.counit_comul, id_tensorHom,
            leftUnitor_inv_naturality]
    comul_counit := by
      rw [← cancel_mono (i ▷ 𝟙_ C), Category.assoc, ← id_tensorHom, ← tensorHom_id,
        tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
        show i ⊗ₘ (i ≫ ε[A]) = (i ⊗ₘ i) ≫ (A ◁ ε[A]) by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id],
        Category.assoc, Category.assoc, reassoc_of% hcomulI, ComonObj.comul_counit, tensorHom_id,
            rightUnitor_inv_naturality]
    comul_assoc := by
      have : IsSplitMono (i ⊗ₘ (i ⊗ₘ i)) := ⟨⟨⟨r ⊗ₘ (r ⊗ₘ r), by
        simp [tensorHom_comp_tensorHom, hir]⟩⟩⟩
      rw [← cancel_mono (i ⊗ₘ (i ⊗ₘ i))]
      have h1 : (Y ◁ (i ≫ Δ[A] ≫ (r ⊗ₘ r))) ≫ (i ⊗ₘ (i ⊗ₘ i)) = (i ⊗ₘ i) ≫ A ◁ Δ[A] := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, Category.assoc, hcomulI,
            Category.id_comp, ← id_tensorHom,
          tensorHom_comp_tensorHom, Category.comp_id]
      have h2 : ((i ≫ Δ[A] ≫ (r ⊗ₘ r)) ▷ Y) ≫ (α_ Y Y Y).hom ≫ (i ⊗ₘ (i ⊗ₘ i)) =
          (i ⊗ₘ i) ≫ Δ[A] ▷ A ≫ (α_ A A A).hom := by
        rw [← associator_naturality, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc,
            Category.assoc,
          hcomulI,
          Category.id_comp, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      simp only [Category.assoc] at h2 ⊢
      rw [h1, reassoc_of% hcomulI, h2, reassoc_of% hcomulI, ComonObj.comul_assoc]
    mul_comul := by
      have : IsSplitMono (i ⊗ₘ i) := ⟨⟨⟨r ⊗ₘ r, by simp [tensorHom_comp_tensorHom, hir]⟩⟩⟩
      change ((i ⊗ₘ i) ≫ μ[A] ≫ r) ≫ (i ≫ Δ[A] ≫ (r ⊗ₘ r)) =
        (i ≫ Δ[A] ≫ (r ⊗ₘ r)) ▷ Y ≫ (α_ Y Y Y).hom ≫ Y ◁ ((i ⊗ₘ i) ≫ μ[A] ≫ r)
      rw [← cancel_mono (i ⊗ₘ i)]
      have h1 : Y ◁ ((i ⊗ₘ i) ≫ μ[A] ≫ r) ≫ (i ⊗ₘ i) = (i ⊗ₘ (i ⊗ₘ i)) ≫ A ◁ μ[A] := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc,
          Category.assoc, hmulI, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      have h2 : (i ≫ Δ[A] ≫ (r ⊗ₘ r)) ▷ Y ≫ (α_ Y Y Y).hom ≫ (i ⊗ₘ (i ⊗ₘ i)) =
          (i ⊗ₘ i) ≫ Δ[A] ▷ A ≫ (α_ A A A).hom := by
        rw [← associator_naturality, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc,
            Category.assoc,
          hcomulI,
          Category.id_comp, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      simp only [Category.assoc] at hcomulI h2 ⊢
      rw [hcomulI, reassoc_of% hmulI, h1, reassoc_of% h2, FrobeniusObj.mul_comul A]
    mul_comul' := by
      have : IsSplitMono (i ⊗ₘ i) := ⟨⟨⟨r ⊗ₘ r, by simp [tensorHom_comp_tensorHom, hir]⟩⟩⟩
      change ((i ⊗ₘ i) ≫ μ[A] ≫ r) ≫ (i ≫ Δ[A] ≫ (r ⊗ₘ r)) =
        Y ◁ (i ≫ Δ[A] ≫ (r ⊗ₘ r)) ≫ (α_ Y Y Y).inv ≫ ((i ⊗ₘ i) ≫ μ[A] ≫ r) ▷ Y
      rw [← cancel_mono (i ⊗ₘ i)]
      have h1 : ((i ⊗ₘ i) ≫ μ[A] ≫ r) ▷ Y ≫ (i ⊗ₘ i) = ((i ⊗ₘ i) ⊗ₘ i) ≫ μ[A] ▷ A := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc,
          Category.assoc, hmulI, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
      have h2 : Y ◁ (i ≫ Δ[A] ≫ (r ⊗ₘ r)) ≫ (α_ Y Y Y).inv ≫ ((i ⊗ₘ i) ⊗ₘ i) =
          (i ⊗ₘ i) ≫ A ◁ Δ[A] ≫ (α_ A A A).inv := by
        rw [← associator_inv_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
            Category.assoc, Category.assoc,
          hcomulI,
          Category.id_comp, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      simp only [Category.assoc] at hcomulI h2 ⊢
      rw [hcomulI, reassoc_of% hmulI, h1, reassoc_of% h2, FrobeniusObj.mul_comul' A] }

/-- The image of a bimodule idempotent of a Δ-separable symmetric Frobenius algebra is such an
algebra, and the projection is a morphism of algebras. -/
theorem exists_frobenius_retract [RightRigidCategory C] [PivotalCategoryB C]
    (hA : IsDeltaSeparableSymmetric A) (he : IsBimoduleEndo A e) (hir : i ≫ r = 𝟙 Y)
    (hri : r ≫ i = e) :
    ∃ _ : FrobeniusObj Y, IsDeltaSeparableSymmetric Y ∧ IsMonHom r := by
  have hie := section_comp i r hir hri
  have her := comp_retraction i r hir hri
  let F := retractFrobenius A i r he hir hri
  refine ⟨F, ⟨?_, ?_⟩, ⟨rfl, ?_⟩⟩
  · change (i ≫ Δ[A] ≫ (r ⊗ₘ r)) ≫ (i ⊗ₘ i) ≫ μ[A] ≫ r = 𝟙 Y
    rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc, hri,
        MonoidalCategory.tensorHom_def,
      Category.assoc, whiskerLeft_mul he, her, whiskerRight_mul he, her,
      reassoc_of% hA.comul_mul, hir]
  · refine (formSymmetric_counit_iff Y).1 ?_
    have hb : (μ : Y ⊗ Y ⟶ Y) ≫ (counit : Y ⟶ 𝟙_ C) = (i ⊗ₘ i) ≫ μ[A] ≫ ε[A] := by
      change ((i ⊗ₘ i) ≫ μ[A] ≫ r) ≫ i ≫ ε[A] = _
      rw [Category.assoc, Category.assoc, reassoc_of% hri, ← reassoc_of% he.right,
        ← tensorHom_id, tensorHom_comp_tensorHom_assoc, hie, Category.comp_id]
    rw [hb]
    exact formSymmetric_retract ((formSymmetric_counit_iff A).2 hA.symmetric) i
  · change μ[A] ≫ r = (r ⊗ₘ r) ≫ (i ⊗ₘ i) ≫ μ[A] ≫ r
    rw [tensorHom_comp_tensorHom_assoc, hri, MonoidalCategory.tensorHom_def, Category.assoc,
        whiskerLeft_mul he,
      her, whiskerRight_mul he, her]

end Retract

section Product

variable [Preadditive C] [MonoidalPreadditive C]

/-- An idempotent other than zero and the identity splits a Δ-separable symmetric Frobenius
algebra into a product of two nonzero ones. -/
theorem exists_product_of_idempotent [RightRigidCategory C] [PivotalCategoryB C]
    [IsIdempotentComplete C] {A : C} [FrobeniusObj A] (hA : IsDeltaSeparableSymmetric A)
    {e : A ⟶ A} (he : IsBimoduleEndo A e) (hee : e ≫ e = e) (h0 : e ≠ 0) (h1 : e ≠ 𝟙 A) :
    ∃ (Y₁ Y₂ : C) (_ : FrobeniusObj Y₁) (_ : FrobeniusObj Y₂) (p₁ : A ⟶ Y₁) (p₂ : A ⟶ Y₂),
      IsDeltaSeparableSymmetric Y₁ ∧ IsDeltaSeparableSymmetric Y₂ ∧ ¬ IsZero Y₁ ∧ ¬ IsZero Y₂ ∧
        IsMonHom p₁ ∧ IsMonHom p₂ ∧ Nonempty (IsLimit (BinaryFan.mk p₁ p₂)) := by
  have he' : IsBimoduleEndo A (𝟙 A - e) := by
    constructor
    · have h : A ◁ (𝟙 A - e) + A ◁ e = 𝟙 _ := by
        rw [← MonoidalPreadditive.whiskerLeft_add, sub_add_cancel,
          MonoidalCategory.whiskerLeft_id]
      rw [eq_sub_of_add_eq h, Preadditive.sub_comp, he.left, Preadditive.comp_sub,
        Category.id_comp, Category.comp_id]
    · have h : (𝟙 A - e) ▷ A + e ▷ A = 𝟙 _ := by
        rw [← MonoidalPreadditive.add_whiskerRight, sub_add_cancel, id_whiskerRight]
      rw [eq_sub_of_add_eq h, Preadditive.sub_comp, he.right, Preadditive.comp_sub,
        Category.id_comp, Category.comp_id]
  obtain ⟨Y₁, i₁, r₁, hir₁, hri₁⟩ := IsIdempotentComplete.idempotents_split A e hee
  obtain ⟨Y₂, i₂, r₂, hir₂, hri₂⟩ := IsIdempotentComplete.idempotents_split A (𝟙 A - e)
    (by simp [Preadditive.sub_comp, Preadditive.comp_sub, hee])
  obtain ⟨F₁, hF₁, hr₁⟩ := exists_frobenius_retract i₁ r₁ hA he hir₁ hri₁
  obtain ⟨F₂, hF₂, hr₂⟩ := exists_frobenius_retract i₂ r₂ hA he' hir₂ hri₂
  have hz₁ : i₁ ≫ r₂ = 0 := by
    have h : i₁ ≫ (𝟙 A - e) = 0 := by
      rw [Preadditive.comp_sub, Category.comp_id, section_comp i₁ r₁ hir₁ hri₁, sub_self]
    rw [← comp_retraction i₂ r₂ hir₂ hri₂, reassoc_of% h, zero_comp]
  have hz₂ : i₂ ≫ r₁ = 0 := by
    have h : i₂ ≫ e = 0 := by
      rw [← section_comp i₂ r₂ hir₂ hri₂, Category.assoc, Preadditive.sub_comp, Category.id_comp,
        hee, sub_self, comp_zero]
    rw [← comp_retraction i₁ r₁ hir₁ hri₁, reassoc_of% h, zero_comp]
  refine ⟨Y₁, Y₂, F₁, F₂, r₁, r₂, hF₁, hF₂, fun h => h0 ?_, fun h => h1 ?_, hr₁, hr₂,
    ⟨BinaryFan.IsLimit.mk _ (fun f g => f ≫ i₁ + g ≫ i₂) (fun f g => ?_) (fun f g => ?_)
      (fun f g t ht₁ ht₂ => ?_)⟩⟩
  · rw [← hri₁, h.eq_of_tgt r₁ 0, zero_comp]
  · rw [eq_comm, ← sub_eq_zero, ← hri₂, h.eq_of_tgt r₂ 0, zero_comp]
  · simp [hir₁, hz₂]
  · simp [hir₂, hz₁]
  · have key : ∀ {T : C} (t : T ⟶ A), t = (t ≫ r₁) ≫ i₁ + (t ≫ r₂) ≫ i₂ := fun t => by
      rw [Category.assoc, Category.assoc, hri₁, hri₂, ← Preadditive.comp_add, add_sub_cancel,
        Category.comp_id]
    subst ht₁ ht₂
    exact key t

/-- A product of two nonzero algebras has a bimodule idempotent other than zero and the
identity. -/
theorem exists_idempotent_of_product {A Y₁ Y₂ : C} [MonObj A] [MonObj Y₁] [MonObj Y₂]
    (p₁ : A ⟶ Y₁) (p₂ : A ⟶ Y₂) [IsMonHom p₁] [IsMonHom p₂]
    (hl : IsLimit (BinaryFan.mk p₁ p₂)) (h₁ : ¬ IsZero Y₁) (h₂ : ¬ IsZero Y₂) :
    ∃ e : A ⟶ A, IsBimoduleEndo A e ∧ e ≫ e = e ∧ e ≠ 0 ∧ e ≠ 𝟙 A := by
  obtain ⟨s₁, hs₁, hs₁'⟩ : ∃ s : Y₁ ⟶ A, s ≫ p₁ = 𝟙 Y₁ ∧ s ≫ p₂ = 0 := by
    obtain ⟨s, h, h'⟩ := BinaryFan.IsLimit.lift' hl (𝟙 Y₁) (0 : Y₁ ⟶ Y₂)
    exact ⟨s, h, h'⟩
  obtain ⟨s₂, hs₂, hs₂'⟩ : ∃ s : Y₂ ⟶ A, s ≫ p₁ = 0 ∧ s ≫ p₂ = 𝟙 Y₂ := by
    obtain ⟨s, h, h'⟩ := BinaryFan.IsLimit.lift' hl (0 : Y₂ ⟶ Y₁) (𝟙 Y₂)
    exact ⟨s, h, h'⟩
  let e := p₁ ≫ s₁
  have he₁ : e ≫ p₁ = p₁ := by rw [Category.assoc, hs₁, Category.comp_id]
  have he₂ : e ≫ p₂ = 0 := by rw [Category.assoc, hs₁', comp_zero]
  have hext {Z : C} {f g : Z ⟶ A} (a : f ≫ p₁ = g ≫ p₁) (b : f ≫ p₂ = g ≫ p₂) : f = g :=
    BinaryFan.IsLimit.hom_ext hl a b
  refine ⟨e, ⟨hext ?_ ?_, hext ?_ ?_⟩, hext (by rw [Category.assoc, he₁, he₁])
    (by rw [Category.assoc, he₂, comp_zero]), fun h => h₁ ?_, fun h => h₂ ?_⟩
  · rw [Category.assoc, Category.assoc, he₁, IsMonHom.mul_hom, ← Category.assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, he₁]
  · rw [Category.assoc, Category.assoc, he₂, IsMonHom.mul_hom, ← Category.assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, he₂]
    simp [MonoidalCategory.tensorHom_def]
  · rw [Category.assoc, Category.assoc, he₁, IsMonHom.mul_hom, ← Category.assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.id_comp, he₁]
  · rw [Category.assoc, Category.assoc, he₂, IsMonHom.mul_hom, ← Category.assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.id_comp, he₂]
    simp [MonoidalCategory.tensorHom_def]
  · rw [IsZero.iff_id_eq_zero, ← hs₁, ← he₁, h, zero_comp, comp_zero]
  · rw [IsZero.iff_id_eq_zero, ← hs₂', ← Category.id_comp p₂, ← h, he₂, comp_zero]

end Product

end DefectTQFT.Walls
