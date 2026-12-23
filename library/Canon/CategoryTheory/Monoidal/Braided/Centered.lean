import Canon.CategoryTheory.Monoidal.Braided.BrTens
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Pi.Monoidal


universe w v u u₁ v₁

namespace CategoryTheory.Pr

open Limits MonoidalCategory MonoidalCategory.MonoidalLeftAction
  MonoidalCategory.MonoidalRightAction Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.LaxLeftLinear Functor.LaxRightLinear

variable {k : Type w} [CommRing k]

structure CentralAlgebraStructure (A C : Pr.{w, v, u} k) [MonoidalCategory A] [BraidedCategory A]
    [IsTensorCategory k A] [MonoidalCategory C] [IsTensorCategory k C] where
  functor : A ⥤ Center C
  [monoidal : functor.Monoidal]
  map_braiding (a b : A) : functor.map (β_ a b).hom =
    δ functor a b ≫ (β_ (functor.obj a) (functor.obj b)).hom ≫ μ functor b a
  [additive : (functor ⋙ Center.forget C).Additive]
  [linear : (functor ⋙ Center.forget C).Linear k]
  [preservesColimits : PreservesColimitsOfSize.{v, v} (functor ⋙ Center.forget C)]

attribute [instance] CentralAlgebraStructure.monoidal CentralAlgebraStructure.additive
  CentralAlgebraStructure.linear CentralAlgebraStructure.preservesColimits

section Balanced

variable {A C D : Pr.{w, v, u} k} [MonoidalCategory A] [IsTensorCategory k A] [MonoidalCategory C]
  [IsTensorCategory k C] [MonoidalCategory D] [IsTensorCategory k D]

variable (C) in
def centralModule (_F : A ⥤ Center C) : Pr.{w, v, u} k := C

instance (F : A ⥤ Center C) : MonoidalCategory (centralModule C F) :=
  inferInstanceAs (MonoidalCategory C)

attribute [local instance] endofunctorMonoidalCategory

noncomputable instance (F : A ⥤ Center C) [F.Monoidal] :
    MonoidalRightAction A (centralModule C F) :=
  (MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (F ⋙ Center.forget C ⋙ MonoidalRightAction.curriedAction C C) : MonoidalRightAction A C)

noncomputable instance (F : A ⥤ Center C) [F.Monoidal] :
    MonoidalLeftAction A (centralModule C F) :=
  (MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (F ⋙ Center.forget C ⋙ MonoidalLeftAction.curriedActionMop C C) : MonoidalLeftAction A C)

structure BalancedTensorStructure (FC : A ⥤ Center C) [FC.Monoidal] (FD : A ⥤ Center D)
    [FD.Monoidal] [IsRightModuleCategory k A (centralModule C FC)]
    [IsLeftModuleCategory k A (centralModule D FD)] where
  tensor : RelativeDeligneKellyTensor A (centralModule C FC) (centralModule D FD)
  [monoidal : MonoidalCategory tensor.pt]
  [isTensorCategory : IsTensorCategory k tensor.pt]
  [ιMonoidal : (Functor.uncurry.obj tensor.ι.functor).Monoidal]
  μ_balancing_left (c₁ : centralModule C FC) (a : A) (d₁ : centralModule D FD)
      (c₂ : centralModule C FC) (d₂ : centralModule D FD) :
    (tensor.ι.balancing c₁ a d₁).hom ▷ (tensor.ι.functor.obj c₂).obj d₂ ≫
        μ (Functor.uncurry.obj tensor.ι.functor) (c₁, a ⊙ₗ d₁) (c₂, d₂) =
      μ (Functor.uncurry.obj tensor.ι.functor) (c₁ ⊙ᵣ a, d₁) (c₂, d₂) ≫
        (tensor.ι.functor.map ((α_ c₁ (FC.obj a).1 c₂).hom ≫ c₁ ◁ ((FC.obj a).2.β c₂).hom ≫
          (α_ c₁ c₂ (FC.obj a).1).inv)).app (d₁ ⊗ d₂) ≫
        (tensor.ι.balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
          (tensor.ι.functor.obj (c₁ ⊗ c₂)).map (α_ (FD.obj a).1 d₁ d₂).inv
  μ_balancing_right (c₁ : centralModule C FC) (d₁ : centralModule D FD)
      (c₂ : centralModule C FC) (a : A) (d₂ : centralModule D FD) :
    (tensor.ι.functor.obj c₁).obj d₁ ◁ (tensor.ι.balancing c₂ a d₂).hom ≫
        μ (Functor.uncurry.obj tensor.ι.functor) (c₁, d₁) (c₂, a ⊙ₗ d₂) =
      μ (Functor.uncurry.obj tensor.ι.functor) (c₁, d₁) (c₂ ⊙ᵣ a, d₂) ≫
        (tensor.ι.functor.map (α_ c₁ c₂ (FC.obj a).1).inv).app (d₁ ⊗ d₂) ≫
        (tensor.ι.balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
          (tensor.ι.functor.obj (c₁ ⊗ c₂)).map ((α_ (FD.obj a).1 d₁ d₂).inv ≫
            ((FD.obj a).2.β d₁).hom ▷ d₂ ≫ (α_ d₁ (FD.obj a).1 d₂).hom)

attribute [instance] BalancedTensorStructure.monoidal
  BalancedTensorStructure.isTensorCategory BalancedTensorStructure.ιMonoidal

end Balanced

end CategoryTheory.Pr

namespace CategoryTheory.MonoidalCategory

variable (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]

def iteratedTensor : (k : ℕ) → (Fin (k + 1) → A) ⥤ A
  | 0 => Pi.eval (fun _ => A) 0
  | k + 1 => Functor.prod' (Pi.eval (fun _ => A) 0)
      (Functor.pi' fun i : Fin (k + 1) => Pi.eval (fun _ => A) i.succ) ⋙
        (𝟭 A).prod (iteratedTensor k) ⋙ tensor A

instance iteratedTensorMonoidal : (k : ℕ) → (iteratedTensor A k).Monoidal
  | 0 => inferInstanceAs (Pi.eval (fun _ : Fin 1 => A) 0).Monoidal
  | k + 1 =>
    letI := iteratedTensorMonoidal k
    inferInstanceAs (Functor.prod' (Pi.eval (fun _ => A) 0)
      (Functor.pi' fun i : Fin (k + 1) => Pi.eval (fun _ => A) i.succ) ⋙
        (𝟭 A).prod (iteratedTensor A k) ⋙ tensor A).Monoidal

end CategoryTheory.MonoidalCategory
