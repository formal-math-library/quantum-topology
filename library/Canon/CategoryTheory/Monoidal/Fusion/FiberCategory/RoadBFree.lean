import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.FreeRelativeTensor
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.ModEquivalence
import Mathlib.CategoryTheory.Monoidal.Transport

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Limits
  CategoryTheory.Idempotents

namespace CategoryTheory.CentralFunctor

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (T : CentralFunctor (Rep.FinDim k G) D)

/-- The transported tensor of two free modules is `toMod (X ⊗ Y)`. -/
theorem transport_tensorObj_toMod (e : T.FiberCategory ≌ T.DeEquivariantization)
    (he : T.IsFiberEquiv e) (X Y : FreeModules (T.commAlgebra (Rep.FinDim.funAlgebra k G))) :
    Nonempty ((Monoidal.transport e).tensorObj ((FreeModules.toMod _).obj X)
      ((FreeModules.toMod _).obj Y) ≅ (FreeModules.toMod _).obj (X ⊗ Y)) := by
  obtain ⟨i⟩ := he
  let iX := i.app X
  let iY := i.app Y
  let iXY := i.app (X ⊗ Y)
  exact ⟨e.functor.mapIso (tensorIso (e.inverse.mapIso iX.symm ≪≫ (e.unitIso.app _).symm)
    (e.inverse.mapIso iY.symm ≪≫ (e.unitIso.app _).symm) ≪≫
      Functor.Monoidal.μIso (toKaroubi _) X Y) ≪≫ iXY⟩

/-- First half of the comparison: for the monoidal structure transported along `e`, the tensor
product of two free modules is the one displayed in (68) of the source. This holds for any
chosen coequalizer of the pair `T.pairL`, `T.pairR`. -/
theorem roadB_comparison_free (e : T.FiberCategory ≌ T.DeEquivariantization)
    (he : T.IsFiberEquiv e) (X Y : FreeModules (T.commAlgebra (Rep.FinDim.funAlgebra k G)))
    [HasCoequalizer (T.pairL ((FreeModules.toMod _).obj X) ((FreeModules.toMod _).obj Y))
      (T.pairR ((FreeModules.toMod _).obj X) ((FreeModules.toMod _).obj Y))] :
    Nonempty (((Monoidal.transport e).tensorObj ((FreeModules.toMod _).obj X)
      ((FreeModules.toMod _).obj Y)).X ≅
        T.relativeTensor ((FreeModules.toMod _).obj X) ((FreeModules.toMod _).obj Y)) :=
  let ⟨i⟩ := T.transport_tensorObj_toMod e he X Y
  ⟨(Mod.forget _).mapIso i ≪≫ (T.relativeTensorToModIso X Y).symm⟩

/-- Unit half of the comparison: the unit of the monoidal structure transported along `e` has
underlying object `A` (`T.algebra`). -/
theorem roadB_comparison_unit (e : T.FiberCategory ≌ T.DeEquivariantization)
    (he : T.IsFiberEquiv e) : Nonempty ((Monoidal.transport e).tensorUnit.X ≅ T.algebra) :=
  let ⟨i⟩ := he
  ⟨(Mod.forget _).mapIso (i.app ⟨𝟙_ D⟩) ≪≫ ρ_ T.algebra⟩

end CategoryTheory.CentralFunctor
