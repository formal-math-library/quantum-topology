import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
# Extensions across an adjunction of exact functors

## Main result

* `CategoryTheory.Adjunction.nonempty_extEquiv`
-/

universe w w' v v' u u'

namespace CategoryTheory

open Abelian Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {D : Type u'} [Category.{v'} D]
  [Abelian D] [HasExt.{w'} D] {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

/-- For an exact functor `F` that is left adjoint to an exact functor `G`, the extensions of `F X`
by `Y` are those of `X` by `G Y`. -/
theorem Adjunction.nonempty_extEquiv (adj : F ⊣ G) (X : C) (Y : D) (n : ℕ) :
    Nonempty (Ext (F.obj X) Y n ≃ Ext X (G.obj Y) n) := by
  let := HasDerivedCategory.standard C
  let := HasDerivedCategory.standard D
  let e := F.mapDerivedCategorySingleFunctor 0
  let e' := G.mapDerivedCategorySingleFunctor 0
  let i := (G.mapDerivedCategory.commShiftIso (n : ℤ)).app _ ≪≫
    (shiftFunctor _ (n : ℤ)).mapIso (e'.app Y)
  exact ⟨(Ext.homEquiv.trans (e.app X).homFromEquiv.symm).trans <|
    (adj.mapDerived.homEquiv _ _).trans <| i.homToEquiv.trans Ext.homEquiv.symm⟩

end CategoryTheory
