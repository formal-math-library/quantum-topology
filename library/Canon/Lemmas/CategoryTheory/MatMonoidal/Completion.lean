/-
The two monoidal structures on the additive envelope of a monoidal preadditive category agree.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Monoidal
import Canon.CategoryTheory.Bicategory.Linear.Completion

/-!
# The two monoidal structures on the additive envelope agree

The additive envelope `Mat_ C` of a monoidal preadditive category `C` carries the monoidal
structure `Mat_.monoidalCategory`, obtained from the bicategory of matrices of 1-cells over the
one-object bicategory of `C`, and the monoidal structure of
`Canon.Lemmas.CategoryTheory.MatMonoidal.Monoidal`, given by matrix entries and monomial
structure isomorphisms. The two are equal (`Mat_.monoidalCategory_eq`): they have the same
tensor product of objects and the same unit by definition, and their whiskerings, associators
and unitors have the same matrix entries.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

/-- The data of a monoidal structure determine it: two structures on a category with the same
tensor product, unit, whiskerings, tensor product of morphisms, associators and unitors are
equal. -/
theorem MonoidalCategoryStruct.eq_of_data {C : Type u} [Category.{v} C]
    {s₁ s₂ : MonoidalCategoryStruct C}
    (hobj : s₁.tensorObj = s₂.tensorObj) (hunit : s₁.tensorUnit = s₂.tensorUnit)
    (hwl : HEq (@MonoidalCategoryStruct.whiskerLeft C _ s₁)
      (@MonoidalCategoryStruct.whiskerLeft C _ s₂))
    (hwr : HEq (@MonoidalCategoryStruct.whiskerRight C _ s₁)
      (@MonoidalCategoryStruct.whiskerRight C _ s₂))
    (hth : HEq (@MonoidalCategoryStruct.tensorHom C _ s₁)
      (@MonoidalCategoryStruct.tensorHom C _ s₂))
    (ha : HEq (@MonoidalCategoryStruct.associator C _ s₁)
      (@MonoidalCategoryStruct.associator C _ s₂))
    (hl : HEq (@MonoidalCategoryStruct.leftUnitor C _ s₁)
      (@MonoidalCategoryStruct.leftUnitor C _ s₂))
    (hr : HEq (@MonoidalCategoryStruct.rightUnitor C _ s₁)
      (@MonoidalCategoryStruct.rightUnitor C _ s₂)) : s₁ = s₂ := by
  obtain ⟨o₁, wl₁, wr₁, th₁, u₁, α₁, l₁, r₁⟩ := s₁
  obtain ⟨o₂, wl₂, wr₂, th₂, u₂, α₂, l₂, r₂⟩ := s₂
  dsimp only at hobj hunit hwl hwr hth ha hl hr
  subst hobj hunit
  obtain rfl := eq_of_heq hwl
  obtain rfl := eq_of_heq hwr
  obtain rfl := eq_of_heq hth
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  rfl

/-- Two monoidal structures on a category with the same data are equal. -/
theorem MonoidalCategory.eq_of_toMonoidalCategoryStruct_eq {C : Type u} [Category.{v} C]
    {m₁ m₂ : MonoidalCategory C}
    (h : m₁.toMonoidalCategoryStruct = m₂.toMonoidalCategoryStruct) : m₁ = m₂ := by
  cases m₁
  cases m₂
  cases h
  rfl

namespace Mat_

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

variable {C}

/-- The left whiskering of the monoidal structure of the completion has the entries of the
tensor product with an identity matrix. -/
theorem completion_whiskerLeft (M : Mat_ C) {N N' : Mat_ C} (g : N ⟶ N') :
    @MonoidalCategoryStruct.whiskerLeft _ _ (Mat_.monoidalCategory C).toMonoidalCategoryStruct
      M _ _ g = tensorHom (𝟙 M) g := by
  ext x y
  exact (MonoidalCategory.tensorHom_def _ _).symm

/-- The right whiskering of the monoidal structure of the completion has the entries of the
tensor product with an identity matrix. -/
theorem completion_whiskerRight {M M' : Mat_ C} (f : M ⟶ M') (N : Mat_ C) :
    @MonoidalCategoryStruct.whiskerRight _ _ (Mat_.monoidalCategory C).toMonoidalCategoryStruct
      _ _ f N = tensorHom f (𝟙 N) := by
  ext x y
  exact (MonoidalCategory.tensorHom_def _ _).symm

/-- The tensor product of morphisms of the monoidal structure of the completion is the matrix
of the tensor products of the entries. -/
theorem completion_tensorHom {M M' N N' : Mat_ C} (f : M ⟶ M') (g : N ⟶ N') :
    @MonoidalCategoryStruct.tensorHom _ _ (Mat_.monoidalCategory C).toMonoidalCategoryStruct
      _ _ _ _ f g = tensorHom f g := by
  have h := @MonoidalCategory.tensorHom_def _ _ (Mat_.monoidalCategory C) _ _ _ _ f g
  rw [h, completion_whiskerLeft, completion_whiskerRight, tensorHom_comp, Category.comp_id,
    Category.id_comp]

/-- The associator of the monoidal structure of the completion is the monomial associator. -/
theorem completion_associator (M N K : Mat_ C) :
    @MonoidalCategoryStruct.associator _ _ (Mat_.monoidalCategory C).toMonoidalCategoryStruct
      M N K = associator M N K := by
  refine Iso.ext ?_
  ext x y
  obtain ⟨⟨x₁, x₂⟩, x₃⟩ := x
  obtain ⟨y₁, y₂, y₃⟩ := y
  change Bicategory.LocalMat.associatorHom (B := MonoidalSingleObj C) M N K ((x₁, x₂), x₃)
    (y₁, y₂, y₃) = (associator M N K).hom ((x₁, x₂), x₃) (y₁, y₂, y₃)
  unfold Bicategory.LocalMat.associatorHom
  dsimp only
  have key : ((x₁, (x₂, x₃)) : M.ι × N.ι × K.ι) ≠ (y₁, y₂, y₃) →
      0 = (associator M N K).hom ((x₁, x₂), x₃) (y₁, y₂, y₃) := fun hne =>
    (mono_apply_of_ne (M := tensorObj (tensorObj M N) K) (N := tensorObj M (tensorObj N K))
      (fun p => (p.1.1, (p.1.2, p.2))) (fun p => (α_ (M.X p.1.1) (N.X p.1.2) (K.X p.2)).hom)
      (i := ((x₁, x₂), x₃)) hne).symm
  by_cases h₁ : x₁ = y₁
  · by_cases h₂ : x₂ = y₂
    · by_cases h₃ : x₃ = y₃
      · subst h₁ h₂ h₃
        rw [id_apply_self, id_apply_self, id_apply_self, Bicategory.hcomp₂_id,
          Bicategory.hcomp₂_id, Category.id_comp]
        exact (mono_apply_self (M := tensorObj (tensorObj M N) K)
          (N := tensorObj M (tensorObj N K)) (fun p => (p.1.1, (p.1.2, p.2)))
          (fun p => (α_ (M.X p.1.1) (N.X p.1.2) (K.X p.2)).hom) ((x₁, x₂), x₃)).symm
      · rw [id_apply_of_ne _ _ _ h₃, Bicategory.hcomp₂_zero, Limits.zero_comp]
        exact key fun h => h₃ (Prod.mk.inj (Prod.mk.inj h).2).2
    · rw [id_apply_of_ne _ _ _ h₂, Bicategory.hcomp₂_zero, Bicategory.zero_hcomp₂,
        Limits.zero_comp]
      exact key fun h => h₂ (Prod.mk.inj (Prod.mk.inj h).2).1
  · rw [id_apply_of_ne _ _ _ h₁, Bicategory.zero_hcomp₂, Bicategory.zero_hcomp₂,
      Limits.zero_comp]
    exact key fun h => h₁ (Prod.mk.inj h).1

/-- The left unitor of the monoidal structure of the completion is the monomial left unitor. -/
theorem completion_leftUnitor (M : Mat_ C) :
    @MonoidalCategoryStruct.leftUnitor _ _ (Mat_.monoidalCategory C).toMonoidalCategoryStruct
      M = leftUnitor M := by
  refine Iso.ext ?_
  ext x y
  change (λ_ (M.X x.2)).hom ≫ (𝟙 M : Mat_.Hom M M) x.2 y = (leftUnitor M).hom x y
  by_cases h : x.2 = y
  · subst h
    rw [id_apply_self, Category.comp_id]
    exact (mono_apply_self (M := tensorObj unitSingle M) (N := M) (fun p => p.2)
      (fun p => (λ_ (M.X p.2)).hom) x).symm
  · rw [id_apply_of_ne _ _ _ h, Limits.comp_zero]
    exact (mono_apply_of_ne (M := tensorObj unitSingle M) (N := M) (fun p => p.2)
      (fun p => (λ_ (M.X p.2)).hom) h).symm

/-- The right unitor of the monoidal structure of the completion is the monomial right
unitor. -/
theorem completion_rightUnitor (M : Mat_ C) :
    @MonoidalCategoryStruct.rightUnitor _ _ (Mat_.monoidalCategory C).toMonoidalCategoryStruct
      M = rightUnitor M := by
  refine Iso.ext ?_
  ext x y
  change (ρ_ (M.X x.1)).hom ≫ (𝟙 M : Mat_.Hom M M) x.1 y = (rightUnitor M).hom x y
  by_cases h : x.1 = y
  · subst h
    rw [id_apply_self, Category.comp_id]
    exact (mono_apply_self (M := tensorObj M unitSingle) (N := M) (fun p => p.1)
      (fun p => (ρ_ (M.X p.1)).hom) x).symm
  · rw [id_apply_of_ne _ _ _ h, Limits.comp_zero]
    exact (mono_apply_of_ne (M := tensorObj M unitSingle) (N := M) (fun p => p.1)
      (fun p => (ρ_ (M.X p.1)).hom) h).symm

variable (C) in
/-- The monoidal structure of the completion, obtained from the bicategory of matrices, is the
monoidal structure of the additive envelope given by matrix entries. -/
theorem monoidalCategory_eq :
    Mat_.monoidalCategory C = (instMonoidalCategory_canon : MonoidalCategory (Mat_ C)) := by
  refine MonoidalCategory.eq_of_toMonoidalCategoryStruct_eq
    (MonoidalCategoryStruct.eq_of_data rfl rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_)
      (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_))
  · funext M N N' g
    exact completion_whiskerLeft M g
  · funext M M' f N
    exact completion_whiskerRight f N
  · funext M M' N N' f g
    exact completion_tensorHom f g
  · funext M N K
    exact completion_associator M N K
  · funext M
    exact completion_leftUnitor M
  · funext M
    exact completion_rightUnitor M

end Mat_

end CategoryTheory
