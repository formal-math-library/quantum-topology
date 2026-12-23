import Canon.Lemmas.AlgebraicTopology.LoopObject
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Exact functors and the homology of normalised chains

An exact functor commutes with the homology of the normalised chains of simplicial objects, as the
normalised chains are homotopy equivalent to all chains.

## Main definitions

* `AlgebraicTopology.mooreHomologyNatIso`
-/

universe v v' u u'

open CategoryTheory Limits Simplicial CategoryTheory.SimplicialObject

noncomputable section

namespace AlgebraicTopology

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  (Φ : A ⥤ B) [Φ.Additive] [Φ.PreservesHomology]

variable (A) in
/-- The homology of normalised chains is that of all chains, naturally. -/
def normalizedHomologyNatIso (n : ℕ) :
    normalizedMooreComplex A ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) n ≅
      alternatingFaceMapComplex A ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) n :=
  NatIso.ofComponents
    (fun Y => (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
      (Y := Y)).toHomologyIso n)
    fun {Y Y'} f => by
      refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
      refine Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ n)
      exact congrArg (HomologicalComplex.homologyMap · n)
        ((inclusionOfMooreComplex A).naturality f)

/-- An exact functor commutes with the homology of chain complexes, naturally. -/
def complexHomologyNatIso (n : ℕ) :
    Φ.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
        HomologicalComplex.homologyFunctor B (ComplexShape.down ℕ) n ≅
      HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) n ⋙ Φ :=
  NatIso.ofComponents (fun K => (K.sc n).mapHomologyIso Φ) fun {K L} f =>
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor A (ComplexShape.down ℕ) n).map f) Φ

/-- **An exact functor commutes with the homology of normalised chains, naturally.** -/
def mooreHomologyNatIso (n : ℕ) :
    (SimplicialObject.whiskering A B).obj Φ ⋙ normalizedMooreComplex B ⋙
        HomologicalComplex.homologyFunctor B (ComplexShape.down ℕ) n ≅
      normalizedMooreComplex A ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) n ⋙
        Φ :=
  Functor.isoWhiskerLeft _ (normalizedHomologyNatIso B n) ≪≫
    Functor.isoWhiskerRight (eqToIso (map_alternatingFaceMapComplex Φ).symm)
        (HomologicalComplex.homologyFunctor B (ComplexShape.down ℕ) n) ≪≫
      Functor.isoWhiskerLeft (alternatingFaceMapComplex A) (complexHomologyNatIso Φ n) ≪≫
        Functor.isoWhiskerRight (normalizedHomologyNatIso A n).symm Φ

end AlgebraicTopology

end
