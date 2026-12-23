import Canon.DerivedGeometry.DG.ModuleFamily
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwistedBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Tuples
import Mathlib.Algebra.Algebra.Rat

/-!
# Complexes of representations in the family of modules over the trivial torsors

For a group over a field of characteristic zero the twisted base change of complexes of comodules,
replaced by semifree modules over the semifree resolutions of the algebras, gives a map of the
nerve of trivial torsors times the nerve of tuples of complexes to the family of modules, over
the resolutions and the positions.

## Main definitions and results

* `DerivedGeometry.TrivialTorsors.resolutions`, `resolutionsMap`: the semifree algebras of the
  trivial torsors;
* `DerivedGeometry.ComoduleTuple.resolvedBaseChange`: the functor to semifree tuples;
* `DerivedGeometry.ComoduleTuple.torsorFamily`, with `torsorFamily_proj`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [Field k] [CharZero k] (H : Type u) [CommRing H] [HopfAlgebra k H]

namespace TrivialTorsors

/-- The semifree resolution of the algebra of a trivial torsor. -/
def resolutions : TrivialTorsors k H ⥤ SemifreeAlgebraMaps k where
  obj a := ⟨semifreeResolution (CommDGAlgCat.ofAlgebra k a.base),
    isSemifree_semifreeResolution _⟩
  map h := InducedCategory.homMk (resolutionMap (CommDGAlgCat.ofAlgebraMap h.base.hom))
  map_id a := InducedCategory.hom_ext
    ((congrArg resolutionMap (show CommDGAlgCat.ofAlgebraMap (𝟙 a.base :).hom =
      𝟙 (CommDGAlgCat.ofAlgebra k a.base) from rfl)).trans (resolutionMap_id _))
  map_comp h h' := InducedCategory.hom_ext
    ((congrArg resolutionMap (show CommDGAlgCat.ofAlgebraMap (h.base ≫ h'.base).hom =
      CommDGAlgCat.ofAlgebraMap h.base.hom ≫ CommDGAlgCat.ofAlgebraMap h'.base.hom from rfl)).trans
        (resolutionMap_comp _ _))

/-- The resolutions, as a map to the infinity-category of semifree algebras. -/
def resolutionsMap : nerve (TrivialTorsors k H) ⟶ DGAlgebra k :=
  nerveMap (resolutions k H ⋙ algebraConstantForms k) ≫
    CoherentNerve.ofNerve (semifreeAlgebras k).Obj

end TrivialTorsors

namespace ComoduleTuple

/-- Twisted base change, by semifree tuples over the resolutions. -/
def resolvedBaseChange : TrivialTorsors k H × ComoduleTuple k H ⥤ SemifreeTuples k :=
  twistedBaseChange k H ⋙ ModuleTuple.toSemifreeTuples k

/-- The algebras of the resolved base change. -/
theorem resolvedBaseChange_toAlgebra :
    resolvedBaseChange k H ⋙ SemifreeTuples.toAlgebra k =
      CategoryTheory.Prod.fst _ _ ⋙ TrivialTorsors.resolutions k H :=
  rfl

/-- A pair of chains, as a chain of pairs. -/
def pairChains : nerve (TrivialTorsors k H) ⊗ nerve (ComoduleTuple k H) ⟶
    nerve (TrivialTorsors k H × ComoduleTuple k H) where
  app _ := ↾fun x => Functor.prod' x.1 x.2
  naturality _ _ _ := rfl

/-- The complexes of representations at the trivial torsors, in the family of modules. -/
def torsorFamily :
    nerve (TrivialTorsors k H) ⊗ nerve (ComoduleTuple k H) ⟶ moduleFamily k :=
  pairChains k H ≫ nerveMap (resolvedBaseChange k H ⋙ tupleConstantForms k) ≫
    CoherentNerve.ofNerve (moduleTuples k).Obj

/-- The family lies over the resolutions. -/
theorem torsorFamily_toAlgebra :
    torsorFamily k H ≫ moduleFamilyToAlgebra k =
      fst _ _ ≫ TrivialTorsors.resolutionsMap k H := by
  have e : torsorFamily k H ≫ moduleFamilyToAlgebra k =
      pairChains k H ≫ nerveMap (resolvedBaseChange k H) ≫
        ((nerveMap (tupleConstantForms k) ≫ CoherentNerve.ofNerve (moduleTuples k).Obj) ≫
          moduleFamilyToAlgebra k) := rfl
  rw [e, tupleConstantForms_toAlgebra]
  rfl

/-- The positions of the family are those of the tuples. -/
theorem torsorFamily_toNFin :
    torsorFamily k H ≫ moduleFamilyToNFin k = snd _ _ ≫ ComoduleTuple.proj k H := by
  ext d x
  refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
    d.unop.len ((Functor.prod' x.1 x.2) ⋙ resolvedBaseChange k H ⋙ tupleConstantForms k)).trans ?_
  refine congrArg ((Functor.prod' x.1 x.2) ⋙ ·) (?_ :
    resolvedBaseChange k H ⋙ tupleConstantForms k ⋙ moduleTuplesToFinPtd k =
      CategoryTheory.Prod.snd _ _ ⋙ toFinPtd k H)
  exact Functor.hext (fun _ => rfl) fun p _ φ =>
    heq_of_eq (tupleExtension_indexHom _ (op ⦋0⦌))

/-- The family lies over the resolutions and the positions. -/
theorem torsorFamily_proj :
    torsorFamily k H ≫ moduleFamilyProj k =
      TrivialTorsors.resolutionsMap k H ⊗ₘ ComoduleTuple.proj k H := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [moduleFamilyProj, Category.assoc, lift_fst, tensorHom_fst]
    exact torsorFamily_toAlgebra k H
  · rw [moduleFamilyProj, Category.assoc, lift_snd, tensorHom_snd]
    exact torsorFamily_toNFin k H

end ComoduleTuple

end DerivedGeometry
