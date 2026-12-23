import Canon.AlgebraicTopology.CofibrationCategory.Pointed

universe v u

open CategoryTheory Limits ZeroObject

namespace HomotopicalAlgebra

section Fold

variable (C : Type u) [Category.{v} C] [CategoryWithWeakEquivalences C] [HasZeroMorphisms C]
  [HasBinaryCoproducts C]

def HoCat.WedgeIsProduct : Prop :=
  ∀ B X Z : C, Function.Bijective fun φ : (weakEquivalences C).Q.obj B ⟶
      (weakEquivalences C).Q.obj (X ⨿ Z) ↦
    (φ ≫ (weakEquivalences C).Q.map (coprod.desc (𝟙 X) 0),
      φ ≫ (weakEquivalences C).Q.map (coprod.desc 0 (𝟙 Z)))

variable {C}

noncomputable def HoCat.cotuple (hC : HoCat.WedgeIsProduct C) {B X Z : C}
    (f : (weakEquivalences C).Q.obj B ⟶ (weakEquivalences C).Q.obj X)
    (g : (weakEquivalences C).Q.obj B ⟶ (weakEquivalences C).Q.obj Z) :
    (weakEquivalences C).Q.obj B ⟶ (weakEquivalences C).Q.obj (X ⨿ Z) :=
  (Equiv.ofBijective _ (hC B X Z)).symm (f, g)

noncomputable def HoCat.foldAdd (hC : HoCat.WedgeIsProduct C) {X Z : C}
    (f g : (weakEquivalences C).Q.obj X ⟶ (weakEquivalences C).Q.obj Z) :
    (weakEquivalences C).Q.obj X ⟶ (weakEquivalences C).Q.obj Z :=
  HoCat.cotuple hC f g ≫ (weakEquivalences C).Q.map (coprod.desc (𝟙 Z) (𝟙 Z))

end Fold

section FoldExtension

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryProducts C]
  [HasBinaryCoproducts C]

structure FoldExtension (X : C) where
  mul : X ⨯ X ⟶ X
  wedge_comp_mul : coprod.desc (prod.lift (𝟙 X) 0) (prod.lift 0 (𝟙 X)) ≫ mul =
    coprod.desc (𝟙 X) (𝟙 X)

noncomputable def FoldExtension.add {X : C} (μ : FoldExtension X) {A : C} (f g : A ⟶ X) :
    A ⟶ X :=
  prod.lift f g ≫ μ.mul

end FoldExtension

variable {C : Type u} [Category.{v} C] [CategoryWithWeakEquivalences C]
  [CategoryWithCofibrations C] [HasZeroMorphisms C] [HasZeroObject C]
  [CofibrationCategory C] [∀ X : C, IsCofibrant X]

namespace ConeFunctor

variable (K : ConeFunctor C)

structure IsStable : Prop where
  map_weakEquivalences ⦃X Y : C⦄ (f : X ⟶ Y) :
    weakEquivalences C f → weakEquivalences C (K.suspension.map f)
  isEquivalence_hoSuspension : (K.hoSuspension map_weakEquivalences).IsEquivalence

def IsDistinguished (hK : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), weakEquivalences C f →
      weakEquivalences C (K.suspension.map f))
    {X Y Z : HoCat C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ (K.hoSuspension hK).obj X) : Prop :=
  ∃ (A B : C) (i : A ⟶ B) (_ : Cofibration i) (hi : weakEquivalences C (K.mappingConeToQuotient i))
    (e₁ : X ≅ (weakEquivalences C).Q.obj A) (e₂ : Y ≅ (weakEquivalences C).Q.obj B)
    (e₃ : Z ≅ (weakEquivalences C).Q.obj (pushout i (0 : A ⟶ 0))),
    f ≫ e₂.hom = e₁.hom ≫ (weakEquivalences C).Q.map i ∧
    g ≫ e₃.hom = e₂.hom ≫ (weakEquivalences C).Q.map (pushout.inl i (0 : A ⟶ 0)) ∧
    h ≫ (K.hoSuspension hK).map e₁.hom = e₃.hom ≫ K.connectingMap i hi

end ConeFunctor

end HomotopicalAlgebra
