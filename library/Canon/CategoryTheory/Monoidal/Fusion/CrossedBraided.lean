import Canon.CategoryTheory.Monoidal.Fusion.ModularCategory
import Canon.CategoryTheory.Monoidal.Fusion.Gauging

universe v u v₂ u₂ u₃

namespace CategoryTheory

open MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [BalancedCategory C] [Preadditive C] [Linear ℂ C] {G : Type u₃} [Group G] [Finite G]
  {ι : FDRep ℂ G ⥤ C} [ι.Braided] {A : C} [MonObj A]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

namespace Deequivariantization

noncomputable def tensorπ (h : IsFunctionAlgebra ι A) (M N : Mod C A) :
    M.X ⊗ N.X ⟶ (tensorObj h M N).X :=
  coequalizer.π ((toBimod h M).actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ (toBimod h N).actLeft)

def freeModule (Y : C) : Mod C A where
  X := A ⊗ Y
  mod :=
    { smul := (α_ A A Y).inv ≫ MonObj.mul ▷ Y
      one_smul := by
        change MonObj.one ▷ (A ⊗ Y) ≫ (α_ A A Y).inv ≫ MonObj.mul ▷ Y = (λ_ (A ⊗ Y)).hom
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul,
          leftUnitor_tensor_hom]
      mul_smul := by
        change MonObj.mul ▷ (A ⊗ Y) ≫ (α_ A A Y).inv ≫ MonObj.mul ▷ Y =
          (α_ A A (A ⊗ Y)).hom ≫ A ◁ ((α_ A A Y).inv ≫ MonObj.mul ▷ Y) ≫ (α_ A A Y).inv ≫
            MonObj.mul ▷ Y
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
        monoidal }

variable (F : FunctionAlgebra ι A) (D : Type u₂) [Category.{v₂} D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D] [HasFiniteBiproducts D] [Linear ℂ D]

structure TannakianGrading extends MonoidalCategory.GroupGrading G D where
  equivalence : D ≌ Mod C A
  map_add {X Y : D} (f f' : X ⟶ Y) :
    (equivalence.functor.map (f + f')).hom =
      (equivalence.functor.map f).hom + (equivalence.functor.map f').hom
  map_smul {X Y : D} (c : ℂ) (f : X ⟶ Y) :
    (equivalence.functor.map (c • f)).hom = c • (equivalence.functor.map f).hom
  tensorIso (X Y : D) :
    equivalence.functor.obj (X ⊗ Y) ≅
      tensorObj F.toIsFunctionAlgebra (equivalence.functor.obj X) (equivalence.functor.obj Y)
  unitIso : equivalence.functor.obj (𝟙_ D) ≅ Mod.regular A
  tensorIso_natural {X X' Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorπ F.toIsFunctionAlgebra _ _ ≫ ((tensorIso X Y).inv ≫
        equivalence.functor.map (f ⊗ₘ g) ≫ (tensorIso X' Y').hom).hom =
      ((equivalence.functor.map f).hom ⊗ₘ (equivalence.functor.map g).hom) ≫
        tensorπ F.toIsFunctionAlgebra _ _
  tensorIso_assoc (X Y Z : D) :
    (tensorπ F.toIsFunctionAlgebra _ _ ≫ (tensorIso X Y).inv.hom) ▷
        (equivalence.functor.obj Z).X ≫ tensorπ F.toIsFunctionAlgebra _ _ ≫
          ((tensorIso (X ⊗ Y) Z).inv ≫ equivalence.functor.map (α_ X Y Z).hom).hom =
      (α_ _ _ _).hom ≫ (equivalence.functor.obj X).X ◁
          (tensorπ F.toIsFunctionAlgebra _ _ ≫ (tensorIso Y Z).inv.hom) ≫
        tensorπ F.toIsFunctionAlgebra _ _ ≫ (tensorIso X (Y ⊗ Z)).inv.hom
  tensorIso_leftUnitor (X : D) :
    tensorπ F.toIsFunctionAlgebra _ _ ≫ ((tensorIso (𝟙_ D) X).inv ≫
        equivalence.functor.map (λ_ X).hom).hom =
      unitIso.hom.hom ▷ (equivalence.functor.obj X).X ≫
        ModObj.smul (M := A) (X := (equivalence.functor.obj X).X)
  tensorIso_rightUnitor (X : D) :
    tensorπ F.toIsFunctionAlgebra _ _ ≫ ((tensorIso X (𝟙_ D)).inv ≫
        equivalence.functor.map (ρ_ X).hom).hom =
      (equivalence.functor.obj X).X ◁ unitIso.hom.hom ≫ (β_ (equivalence.functor.obj X).X A).hom ≫
        ModObj.smul (M := A) (X := (equivalence.functor.obj X).X)
  component_iff (g : G) (X : D) :
    component g X ↔ Deequivariantization.component F g (equivalence.functor.obj X)

end Deequivariantization

end BraidedCategory

end CategoryTheory
