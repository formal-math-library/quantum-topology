import Canon.CategoryTheory.Monoidal.Braided.Centered


universe w v u

namespace CategoryTheory.Pr

open Limits MonoidalCategory MonoidalCategory.MonoidalLeftAction
  MonoidalCategory.MonoidalRightAction

variable {k : Type w} [CommRing k] {A C : Pr.{w, v, u} k} [MonoidalCategory A]
  [IsTensorCategory k A] [MonoidalCategory C] [IsTensorCategory k C]

theorem isRightModuleCategory_centralModule (F : A ⥤ Center C) [F.Monoidal]
    [(F ⋙ Center.forget C).Additive] [(F ⋙ Center.forget C).Linear k]
    [PreservesColimitsOfSize.{v, v} (F ⋙ Center.forget C)] :
    IsRightModuleCategory k A (centralModule C F) := by
  obtain ⟨hl, hr⟩ := IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)
  refine ⟨⟨fun m => ?_, fun a => ?_⟩⟩
  · obtain ⟨_, _, _⟩ := hl m
    exact ⟨inferInstanceAs ((F ⋙ Center.forget C) ⋙ (curriedTensor C).obj m).Additive,
      inferInstanceAs (((F ⋙ Center.forget C) ⋙ (curriedTensor C).obj m).Linear k),
      inferInstanceAs
        (PreservesColimitsOfSize.{v, v} ((F ⋙ Center.forget C) ⋙ (curriedTensor C).obj m))⟩
  · exact hr (F.obj a).1

theorem isLeftModuleCategory_centralModule (F : A ⥤ Center C) [F.Monoidal]
    [(F ⋙ Center.forget C).Additive] [(F ⋙ Center.forget C).Linear k]
    [PreservesColimitsOfSize.{v, v} (F ⋙ Center.forget C)] :
    IsLeftModuleCategory k A (centralModule C F) := by
  obtain ⟨hl, hr⟩ := IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)
  refine ⟨⟨fun a => ?_, fun m => ?_⟩⟩
  · exact hl (F.obj a).1
  · obtain ⟨_, _, _⟩ := hr m
    exact ⟨inferInstanceAs ((F ⋙ Center.forget C) ⋙ (curriedTensor C).flip.obj m).Additive,
      inferInstanceAs (((F ⋙ Center.forget C) ⋙ (curriedTensor C).flip.obj m).Linear k),
      inferInstanceAs
        (PreservesColimitsOfSize.{v, v} ((F ⋙ Center.forget C) ⋙ (curriedTensor C).flip.obj m))⟩

theorem CentralAlgebraStructure.isRightModuleCategory [BraidedCategory A]
    (σ : CentralAlgebraStructure A C) : IsRightModuleCategory k A (centralModule C σ.functor) :=
  isRightModuleCategory_centralModule σ.functor

theorem CentralAlgebraStructure.isLeftModuleCategory [BraidedCategory A]
    (σ : CentralAlgebraStructure A C) : IsLeftModuleCategory k A (centralModule C σ.functor) :=
  isLeftModuleCategory_centralModule σ.functor

end CategoryTheory.Pr
