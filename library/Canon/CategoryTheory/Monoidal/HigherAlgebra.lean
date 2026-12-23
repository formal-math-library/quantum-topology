import Canon.CategoryTheory.Bicategory.Morita
import Canon.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Bicategory.Yoneda
import Mathlib.CategoryTheory.SingleObj


universe w u v

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

section Plumbing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

@[simps]
def Bimod.restrictRight {A B B' : Mon C} (M : Bimod A B) (f : Mon.Hom B' B) : Bimod A B' where
  X := M.X
  actLeft := M.actLeft
  one_actLeft := M.one_actLeft
  left_assoc := M.left_assoc
  actRight := M.X ◁ f.hom ≫ M.actRight
  actRight_one := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.one_hom, M.actRight_one]
  right_assoc := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.mul_hom,
      MonoidalCategory.whiskerLeft_comp_assoc, M.right_assoc, MonoidalCategory.comp_whiskerRight,
      Category.assoc, ← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.tensorHom_def,
      MonoidalCategory.whiskerLeft_comp_assoc,
      MonoidalCategory.associator_inv_naturality_right_assoc,
      MonoidalCategory.associator_inv_naturality_middle_assoc]
  middle_assoc := by
    rw [← MonoidalCategory.whisker_exchange_assoc, M.middle_assoc,
      MonoidalCategory.associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

end Plumbing

instance SingleObj.monoidalCategory (A : Type u) [CommRing A] :
    MonoidalCategory (SingleObj A) where
  tensorObj _ _ := SingleObj.star A
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := (f : A) * (g : A)
  tensorUnit := SingleObj.star A
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def f g := mul_comm (f : A) (g : A)
  id_tensorHom_id _ _ := mul_one (1 : A)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := mul_mul_mul_comm (g₁ : A) (g₂ : A) f₁ f₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ :=
    (one_mul _).trans ((mul_assoc (f₁ : A) f₂ f₃).trans (mul_one _).symm)
  leftUnitor_naturality f := (one_mul (f : A)).trans (mul_one (f : A)).symm
  rightUnitor_naturality f := (one_mul (f : A)).trans (mul_one (f : A)).symm
  pentagon _ _ _ _ := mul_one (1 * 1 : A)
  triangle _ _ := one_mul (1 : A)

abbrev Bicategory.QuasiIsomorphic {B : Type u} [Bicategory.{w, v} B] (a b : B) : Prop :=
  Nonempty (Bicategory.Equivalence a b)

structure BraidedTensorCat where
  carrier : Type u
  [cat : Category.{v} carrier]
  [monoidal : MonoidalCategory carrier]
  [braided : BraidedCategory carrier]

attribute [instance] BraidedTensorCat.cat BraidedTensorCat.monoidal BraidedTensorCat.braided

structure BraidedTensorCat.HalfBraidedBialgebra (A B : BraidedTensorCat.{u, v}) where
  carrier : Type u
  [cat : Category.{v} carrier]
  [monoidal : MonoidalCategory carrier]
  actA : A.carrier ⥤ Center carrier
  actA_braided : letI := reverseBraiding A.carrier; actA.Braided
  actB : B.carrier ⥤ Center carrier
  [actB_braided : actB.Braided]
  commute : ∀ (a : A.carrier) (b : B.carrier),
    (β_ (actA.obj a) (actB.obj b)).hom ≫ (β_ (actB.obj b) (actA.obj a)).hom = 𝟙 _

attribute [instance] BraidedTensorCat.HalfBraidedBialgebra.cat
  BraidedTensorCat.HalfBraidedBialgebra.monoidal
  BraidedTensorCat.HalfBraidedBialgebra.actB_braided

structure LinearAbelianCat (K : Type w) [Field K] where
  carrier : Type u
  [cat : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear K carrier]

attribute [instance] LinearAbelianCat.cat LinearAbelianCat.abelian LinearAbelianCat.linear

variable (K : Type w) [Field K]

def LinearAbelianCat.IsLinearHom {X Y : LinearAbelianCat.{w, u, v} K}
    (f : Cat.of X.carrier ⟶ Cat.of Y.carrier) : Prop :=
  ∃ F : X.carrier ⥤ Y.carrier, f.toFunctor = F ∧ F.Additive ∧ F.Linear K

def LinearAbelianCat.linearFunctorClass :
    Bicategory.OneCellPredicate
      (Bicategory.InducedBicategory Cat.{v, u}
        fun X : LinearAbelianCat.{w, u, v} K => (Cat.of X.carrier : Cat.{v, u})) where
  mem f := LinearAbelianCat.IsLinearHom K f.hom
  id_mem X := (fun X' : LinearAbelianCat.{w, u, v} K =>
    (⟨𝟭 X'.carrier, rfl, inferInstance, inferInstance⟩ :
      LinearAbelianCat.IsLinearHom K (𝟙 (Cat.of X'.carrier)))) X
  comp_mem {X Y Z} f g hf hg := (fun (X' Y' Z' : LinearAbelianCat.{w, u, v} K)
    (f' : Cat.of X'.carrier ⟶ Cat.of Y'.carrier) (g' : Cat.of Y'.carrier ⟶ Cat.of Z'.carrier)
    (hf' : LinearAbelianCat.IsLinearHom K f') (hg' : LinearAbelianCat.IsLinearHom K g') =>
      (by
        obtain ⟨F, hF, _, _⟩ := hf'
        obtain ⟨G, hG, _, _⟩ := hg'
        exact ⟨F ⋙ G, by subst hF hG; rfl, inferInstance, inferInstance⟩ :
        LinearAbelianCat.IsLinearHom K (f' ≫ g'))) X Y Z f.hom g.hom hf hg

abbrev Vect2Abelian : Type (max w (u + 1) (v + 1)) :=
  Bicategory.PredicateSubbicategory (LinearAbelianCat.linearFunctorClass.{w, u, v} K)

section Rep

attribute [local instance] Bimod.monBicategory

noncomputable abbrev Bimod.rep (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] :=
  Bicategory.yoneda₀ (𝟙_ (Mon C))

end Rep

end CategoryTheory
