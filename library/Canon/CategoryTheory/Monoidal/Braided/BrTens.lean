import Canon.CategoryTheory.Monoidal.Module.Presentable
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Center


universe w v u u₁ v₁

namespace CategoryTheory.Pr

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.LaxRightLinear

variable {k : Type w} [CommRing k]

structure CentralStructure (A B C : Pr.{w, v, u} k) [MonoidalCategory A] [BraidedCategory A]
    [IsTensorCategory k A] [MonoidalCategory B] [BraidedCategory B] [IsTensorCategory k B]
    [MonoidalCategory C] [IsTensorCategory k C] where
  functor : A × B ⥤ Center C
  [monoidal : functor.Monoidal]
  map_braiding (x y : A × B) :
    functor.map (Prod.mk (β_ x.1 y.1).hom (β_ y.2 x.2).inv : x ⊗ y ⟶ y ⊗ x) =
      δ functor x y ≫ (β_ (functor.obj x) (functor.obj y)).hom ≫ μ functor y x
  isBilinearCocontinuous :
    IsBilinearCocontinuous k (Functor.curryObj (functor ⋙ Center.forget C))

attribute [instance] CentralStructure.monoidal

section Centered

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {C D E : Pr.{w, v, u} k}
  [MonoidalCategory C] [IsTensorCategory k C] [MonoidalCategory D] [IsTensorCategory k D]
  [MonoidalCategory E] [IsTensorCategory k E]

structure CenteredStructure (F : X ⥤ Center C) [F.Monoidal] (G : X ⥤ Center D) [G.Monoidal]
    (M : Pr.{w, v, u} k) [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleCategory C D M] where
  η (x : X) (m : M) : (F.obj x).1 ⊙ₗ m ≅ m ⊙ᵣ (G.obj x).1
  naturality_left {x x' : X} (f : x ⟶ x') (m : M) :
    (F.map f).f ⊵ₗ m ≫ (η x' m).hom = (η x m).hom ≫ m ⊴ᵣ (G.map f).f
  naturality_right (x : X) {m m' : M} (g : m ⟶ m') :
    (F.obj x).1 ⊴ₗ g ≫ (η x m').hom = (η x m).hom ≫ g ⊵ᵣ (G.obj x).1
  action_left (x : X) (c : C) (m : M) :
    (η x (c ⊙ₗ m)).hom = (αₗ _ c m).inv ≫ ((F.obj x).2.β c).hom ⊵ₗ m ≫ (αₗ c _ m).hom ≫
      c ⊴ₗ (η x m).hom ≫ (BimoduleAction.middleAssoc c m _).inv
  action_right (x : X) (m : M) (d : D) :
    (η x (m ⊙ᵣ d)).hom = (BimoduleAction.middleAssoc _ m d).inv ≫ (η x m).hom ⊵ᵣ d ≫
      (αᵣ m _ d).inv ≫ m ⊴ᵣ ((G.obj x).2.β d).hom ≫ (αᵣ m d _).hom
  tensor (x y : X) (m : M) :
    (η (x ⊗ y) m).hom = (δ F x y).f ⊵ₗ m ≫ (αₗ (F.obj x).1 (F.obj y).1 m).hom ≫
      (F.obj x).1 ⊴ₗ (η y m).hom ≫ (BimoduleAction.middleAssoc _ m _).inv ≫
      (η x m).hom ⊵ᵣ (G.obj y).1 ≫ (αᵣ m (G.obj x).1 (G.obj y).1).inv ≫ m ⊴ᵣ (μ G x y).f

end Centered

end CategoryTheory.Pr
