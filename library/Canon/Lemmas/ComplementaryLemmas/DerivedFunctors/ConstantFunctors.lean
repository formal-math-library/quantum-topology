import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Basic
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.LanglandsStatement.Whittaker.CompactFree

/-!
# The constant functor on a point

On a groupoid equivalent to a point every functor is constant, and the constant functor with value
the ground field is compact in the derived category.
-/

open CategoryTheory Limits Triangulated CompactThick

universe w w'

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

/-- On a groupoid with a terminal object every functor is constant. -/
theorem isEquivalence_const {Y : Type*} [Category* Y] [IsGroupoid Y] {y : Y} (hy : IsTerminal y)
    (D : Type*) [Category* D] : (Functor.const Y : D ⥤ Y ⥤ D).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h => congrArg (fun t => t.app y) h⟩
  full := ⟨fun {V W} t => ⟨t.app y, NatTrans.ext (funext fun x => by
    simpa using t.naturality (hy.from x))⟩⟩
  essSurj := ⟨fun F => ⟨F.obj y, ⟨(NatIso.ofComponents (G := (Functor.const Y).obj (F.obj y))
    (fun x => F.mapIso (asIso (hy.from x))) fun {x x'} f => (F.map_comp f (hy.from x')).symm.trans
      ((congrArg F.map (hy.hom_ext _ _)).trans (Category.comp_id _).symm)).symm⟩⟩⟩

variable (k : Type w) [Field k] [∀ X : Cat.{w, w}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{w} k)]

/-- The constant functor is compact on a groupoid with a terminal object. -/
theorem factorsFiniteSums_const {Y : Cat.{w, w}} [IsGroupoid Y] {y : Y} (hy : IsTerminal y) :
    factorsFiniteSums.{w} (Sheaves k Y) ((DerivedCategory.singleFunctor _ 0).obj
      ((Functor.const Y).obj (ModuleCat.of k k))) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{w} k)
  have := isEquivalence_const hy (ModuleCat.{w} k)
  let E := (Functor.const Y : ModuleCat.{w} k ⥤ _).asEquivalence
  have : E.functor.Additive := ⟨rfl⟩
  have : E.inverse.Additive := E.toAdjunction.right_adjoint_additive
  have : E.symm.functor.Additive := this
  have : E.symm.inverse.Additive := ⟨rfl⟩
  have (J : Type w) : PreservesColimitsOfShape (Discrete J) E.inverse.mapDerivedCategory :=
    have := E.symm.toAdjunction.mapDerived.leftAdjoint_preservesColimits
    inferInstanceAs (PreservesColimitsOfShape (Discrete J) E.symm.functor.mapDerivedCategory)
  exact (factorsFiniteSums.{w} _).prop_of_iso
    ((E.functor.mapDerivedCategorySingleFunctor 0).app (ModuleCat.of k k))
    (factorsFiniteSums_obj E.toAdjunction.mapDerived DerivedCategory.factorsFiniteSums_free)

end ComplementaryLemmas.DerivedFunctors
