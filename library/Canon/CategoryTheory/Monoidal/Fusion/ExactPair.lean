import Canon.CategoryTheory.Monoidal.Module.Finite
import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Dual
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.AlgebraModule
import Mathlib.CategoryTheory.Bicategory.End


universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ w₄

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear
  MonoidalOpposite

attribute [local instance] endofunctorMonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

def Functor.RestrictedModule (_F : C ⥤ D) (M : Type u₃) : Type u₃ := M

instance (F : C ⥤ D) (M : Type u₃) [Category.{v₃} M] : Category.{v₃} (F.RestrictedModule M) :=
  inferInstanceAs (Category M)

instance (F : C ⥤ D) (M : Type u₃) [Category.{v₃} M] [Preadditive M] :
    Preadditive (F.RestrictedModule M) :=
  inferInstanceAs (Preadditive M)

instance (F : C ⥤ D) (M : Type u₃) [Category.{v₃} M] [Abelian M] :
    Abelian (F.RestrictedModule M) :=
  inferInstanceAs (Abelian M)

instance (F : C ⥤ D) (M : Type u₃) [Category.{v₃} M] [Preadditive M] (k : Type w) [Semiring k]
    [CategoryTheory.Linear k M] : Linear k (F.RestrictedModule M) :=
  inferInstanceAs (Linear k M)

instance Functor.RestrictedModule.leftAction (F : C ⥤ D) [F.Monoidal] (M : Type u₃)
    [Category.{v₃} M] [MonoidalLeftAction D M] : MonoidalLeftAction C (F.RestrictedModule M) :=
  (actionOfMonoidalFunctorToEndofunctorMop (F ⋙ curriedActionMop D M) : MonoidalLeftAction C M)

def Functor.restrictModuleEndofunctor (F : C ⥤ D) [F.Monoidal] {M : Type u₃} [Category.{v₃} M]
    [MonoidalLeftAction D M] (G : LeftModuleEndofunctor D M) :
    LeftModuleEndofunctor C (F.RestrictedModule M) where
  toFunctor := G.toFunctor
  leftLinear :=
    { μₗ := fun c m => μₗ G.toFunctor (F.obj c) m
      δₗ := fun c m => δₗ G.toFunctor (F.obj c) m
      μₗ_naturality_left := fun f m => μₗ_naturality_left G.toFunctor (F.map f) m
      μₗ_naturality_right := fun c _ _ f => μₗ_naturality_right G.toFunctor (F.obj c) f
      δₗ_naturality_left := fun f m => δₗ_naturality_left G.toFunctor (F.map f) m
      δₗ_naturality_right := fun c _ _ f => δₗ_naturality_right G.toFunctor (F.obj c) f
      μₗ_associativity := fun c c' (m : M) => by
        change μₗ G.toFunctor (F.obj (c ⊗ c')) m ≫ G.toFunctor.map
            (Functor.OplaxMonoidal.δ F c c' ⊵ₗ m ≫ (αₗ (F.obj c) (F.obj c') m).hom) =
          (Functor.OplaxMonoidal.δ F c c' ⊵ₗ G.toFunctor.obj m ≫ (αₗ _ _ _).hom) ≫
            F.obj c ⊴ₗ μₗ G.toFunctor (F.obj c') m ≫ μₗ G.toFunctor (F.obj c) (F.obj c' ⊙ₗ m)
        simp only [Functor.map_comp, Category.assoc]
        rw [← μₗ_naturality_left_assoc, μₗ_associativity]
      μₗ_unitality := fun (m : M) => by
        change Functor.OplaxMonoidal.η F ⊵ₗ G.toFunctor.obj m ≫ (λₗ (G.toFunctor.obj m)).hom =
          μₗ G.toFunctor (F.obj (𝟙_ C)) m ≫
            G.toFunctor.map (Functor.OplaxMonoidal.η F ⊵ₗ m ≫ (λₗ m).hom)
        rw [Functor.map_comp, ← μₗ_naturality_left_assoc, ← μₗ_unitality]
      δₗ_associativity := fun c c' (m : M) => by
        change δₗ G.toFunctor (F.obj (c ⊗ c')) m ≫ (Functor.OplaxMonoidal.δ F c c' ⊵ₗ
            G.toFunctor.obj m ≫ (αₗ (F.obj c) (F.obj c') (G.toFunctor.obj m)).hom) =
          G.toFunctor.map (Functor.OplaxMonoidal.δ F c c' ⊵ₗ m ≫ (αₗ _ _ _).hom) ≫
            δₗ G.toFunctor (F.obj c) (F.obj c' ⊙ₗ m) ≫ F.obj c ⊴ₗ δₗ G.toFunctor (F.obj c') m
        simp only [Functor.map_comp, Category.assoc]
        rw [← δₗ_naturality_left_assoc, δₗ_associativity]
      δₗ_unitality_inv := fun (m : M) => by
        change (λₗ (G.toFunctor.obj m)).inv ≫ Functor.LaxMonoidal.ε F ⊵ₗ G.toFunctor.obj m =
          G.toFunctor.map ((λₗ m).inv ≫ Functor.LaxMonoidal.ε F ⊵ₗ m) ≫
            δₗ G.toFunctor (F.obj (𝟙_ C)) m
        simp only [Functor.map_comp, Category.assoc, δₗ_naturality_left]
        rw [← Category.assoc, ← δₗ_unitality_inv]
      μₗ_comp_δₗ := fun c m => Functor.LeftLinear.μₗ_comp_δₗ G.toFunctor (F.obj c) m
      δₗ_comp_μₗ := fun c m => Functor.LeftLinear.δₗ_comp_μₗ G.toFunctor (F.obj c) m }

def MonoidalCategory.dualRightAction {A M : C} [HasRightDual M] (p : A ⊗ M ⟶ M) : Mᘁ ⊗ A ⟶ Mᘁ :=
  tensorRightHomEquiv (Mᘁ ⊗ A) M Mᘁ (𝟙_ C) ((α_ _ _ _).hom ≫ Mᘁ ◁ p ≫ ε_ M Mᘁ) ≫ (λ_ _).hom

def MonoidalCategory.plusLeftAction [BraidedCategory C] {A M : C} (a : M ⊗ A ⟶ M) : A ⊗ M ⟶ M :=
  (β_ A M).hom ≫ a

def MonoidalCategory.minusLeftAction [BraidedCategory C] {A M : C} (a : M ⊗ A ⟶ M) : A ⊗ M ⟶ M :=
  (β_ M A).inv ≫ a

structure Functor.BraidedCentralStructure [BraidedCategory C] {A : Type u₂} [Category.{v₂} A]
    [MonoidalCategory A] (F : C ⥤ A) [F.Monoidal] where
  lift : C ⥤ Center A
  braided : letI : BraidedCategory (Center A) := reverseBraiding (Center A); lift.Braided
  iso : lift ⋙ Center.forget A ≅ F
  isMonoidal : letI := braided.toMonoidal; NatTrans.IsMonoidal iso.hom

variable (C) in
noncomputable def Center.rightInduction [(Center.forget C).IsLeftAdjoint] : C ⥤ Center C :=
  (Center.forget C).rightAdjoint

section CenterLinear

variable [Preadditive C] [MonoidalPreadditive C]

instance Center.instMonoidalPreadditive : MonoidalPreadditive (Center C) where
  whiskerLeft_zero := by intros; ext; exact MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := by intros; ext; exact MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add f g := by ext; exact MonoidalPreadditive.whiskerLeft_add f.f g.f
  add_whiskerRight f g := by ext; exact MonoidalPreadditive.add_whiskerRight f.f g.f

instance Center.instMonoidalLinear (k : Type w) [Field k] [CategoryTheory.Linear k C]
    [MonoidalLinear k C] : MonoidalLinear k (Center C) where
  whiskerLeft_smul X _ _ r f := by ext; exact MonoidalLinear.whiskerLeft_smul X.1 r f.f
  smul_whiskerRight r _ _ f X := by ext; exact MonoidalLinear.smul_whiskerRight r f.f X.1

end CenterLinear

end CategoryTheory
