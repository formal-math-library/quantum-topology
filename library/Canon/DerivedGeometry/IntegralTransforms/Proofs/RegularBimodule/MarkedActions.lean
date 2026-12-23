import Canon.DerivedGeometry.IntegralTransforms.Proofs.RegularBimodule.ConstantActions
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RegularBimodule.TupleHomotopies
import Canon.Lemmas.FurtherTheory.ExternalProduct.SheafPullback
import Canon.Lemmas.FurtherNotions.AssociatedMap.ModuleAction
import Canon.Lemmas.FurtherNotions.AssociatedMap.Restriction
import Canon.Lemmas.FurtherNotions.BimoduleTuples.Tuples

/-!
# Tuples with a marked entry act on the target of a pullback

Let `δ` be a map from `X` to `P`, perfect stacks over `S`.  The sheaves on the tuples `(P, …, P, X)`
act strictly on the sheaves on `X`, as a module over the monoidal infinity-category of sheaves on
`P` by pullback.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.1.

## Main definitions

* `FurtherNotions.BimoduleTuples.algebraAction Y`: constant tuples act on monoidal sheaves.
* `FurtherNotions.BimoduleTuples.markedAction δ`: tuples with a marked entry act on the module.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory FurtherNotions.AssociatedMap
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

noncomputable section

namespace FurtherNotions.BimoduleTuples

variable {k : Type u} [CommRing k] {S : Prestack k}

/-- The sheaves on the tuples of a functor, on the shape of the smaller universe. -/
abbrev values (G : (DeltaN.{u + 2} 1)ᵒᵖ ⥤ PointedTuple (PerfectOver S)) :
    (DeltaN.{u + 1} 1)ᵒᵖ ⥤ CatObj.{u + 1} :=
  DeltaN.changeUniverse 1 ⋙ G ⋙ SpanDescent.catObjFunctor (sheaves S) quasicategory_sheaves

/-- The maps of sheaves of a transformation of tuples. -/
abbrev valuesMap {G G' : (DeltaN.{u + 2} 1)ᵒᵖ ⥤ PointedTuple (PerfectOver S)} (α : G ⟶ G') :
    values G ⟶ values G' :=
  Functor.whiskerLeft (DeltaN.changeUniverse 1)
    (Functor.whiskerRight α (SpanDescent.catObjFunctor (sheaves S) quasicategory_sheaves))

/-- The sheaves on the constant tuples of a stack act on the monoidal infinity-category of its
sheaves. -/
def algebraAction (Y : PerfectOver S) :
    StrictAction (values (algebraTuples Y)) (associativeMonoidal (qcProj (stackOf Y))) :=
  (constantStrictAction Y).restrict (DeltaN.cut.{u + 1} 1)

/-- The actions on monoidal infinity-categories of sheaves commute with pullback. -/
theorem algebraAction_natural {Y Y' : PerfectOver S} (g : Y' ⟶ Y) (i : (DeltaN.{u + 1} 1)ᵒᵖ) :
    part (valuesMap (Functor.whiskerLeft (DeltaN.cut 1) (everywhereHom g))) i ▷ nerve (Under i) ≫
        (algebraAction Y').act i =
      (algebraAction Y).act i ≫ qcMonoidalPullback ((PerfectOver.forget S).map g) :=
  (constantStrictAction Y).restrict_natural (DeltaN.cut.{u + 1} 1) (constantStrictAction Y')
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) i (constantStrictAction_natural g _)

variable {X P : PerfectOver S} (δ : X ⟶ P)

/-- The maps of sheaves from the tuples `(P, …, P, X)` to the constant tuples of `X`. -/
def fillingValues : values (pairTuples δ) ⟶ DeltaN.addMarked.op ⋙ values (algebraTuples X) :=
  Functor.whiskerRight (Functor.whiskerLeft (DeltaN.changeUniverse.{u + 2, u + 1} 1) (filling δ) :
    DeltaN.changeUniverse 1 ⋙ pairTuples δ ⟶
      (DeltaN.addMarked.op ⋙ DeltaN.changeUniverse.{u + 2, u + 1} 1) ⋙ algebraTuples X)
    (SpanDescent.catObjFunctor (sheaves S) quasicategory_sheaves)

/-- Leaving out the marked entry before or after filling it in, on sheaves. -/
theorem skippingValues_comp : valuesMap (skipping δ) ≫
      valuesMap (Functor.whiskerLeft (DeltaN.cut 1) (everywhereHom δ)) =
    fillingValues δ ≫ Functor.whiskerRight leaveMarked (values (algebraTuples X)) := by
  refine NatTrans.ext (funext fun i => ?_)
  have h := congrArg (fun α : pairTuples δ ⟶ algebraTuples X =>
    α.app ((DeltaN.changeUniverse 1).obj i)) (skipping_everywhereHom δ)
  exact ((sheaves S).map_comp _ _).symm.trans ((congrArg (sheaves S).map h).trans
    ((sheaves S).map_comp _ _))

/-- The sheaves on the tuples `(P, …, P, X)` act on the target of the pullback, as a module over the
sheaves on `P`. -/
def markedAction : StrictAction (values (pairTuples δ))
    (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (stackOf X)))
      (qcMonoidalPullback ((PerfectOver.forget S).map δ)) ≫
        associativeMonoidal (qcProj (stackOf P))) :=
  moduleAction (algebraAction P) (algebraAction X) (valuesMap (skipping δ))
    (fillingValues δ) (algebraAction_natural δ) (skippingValues_comp δ)
    (FurtherTheory.isDeltaMonoidal_qc _) (FurtherTheory.isDeltaMonoidal_qc _)
    (isMonoidalFunctor_qcMonoidalPullback (isCoCartesianFamily_simplicialModuleFamilyProj k) _)
    fun n => by
      have h := isEquivalence_lift_markedEntry δ (isEntrywise_sheaves (S := S)) n
      rw [(sheaves S).map_comp] at h
      exact h

end FurtherNotions.BimoduleTuples

end
