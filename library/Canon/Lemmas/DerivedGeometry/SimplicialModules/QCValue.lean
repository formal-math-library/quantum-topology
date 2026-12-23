import Canon.DerivedGeometry.SimplicialQCoh
import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# The value of a quasi-coherent sheaf at a simplicial point

A simplicial point of a prestack is an affine over it.  Evaluation there restricts sheaves, with
their tensor product, to modules over the algebra of the point.

## Main definitions

* `DerivedGeometry.Prestack.qcEvaluation`, with `qcEvaluation_proj`.
* `DerivedGeometry.FurtherTheory.qcValue`: evaluation on the underlying infinity-categories.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Evaluation of sheaves at a simplicial point, into the modules over its algebra. -/
def Prestack.qcEvaluation (Y : Prestack k)
    (y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌) :
    (QCTensor Y : SSet.{u + 1}) ⟶
      (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ fst _ _)
        ((simplicialPointsOf.algebra Y).app _ y) : SSet.{u + 1}) :=
  Subcomplex.lift
    (coCartesianSectionsEval (simplicialModuleFamilyProj k)
      (simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) y)
    (range_le_fibre _ _ _ (by
      rw [← Category.assoc, coCartesianSectionsEval_comp, Category.assoc, whiskerRight_fst,
        lift_fst_assoc, const_comp]))

theorem Prestack.qcEvaluation_ι (Y : Prestack k)
    (y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌) :
    qcEvaluation Y y ≫ (InfinityCat.fibre _ _).ι =
      coCartesianSectionsEval (simplicialModuleFamilyProj k)
        (simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) y :=
  Subcomplex.lift_ι _ _

/-- Evaluation lies over pointed finite sets. -/
theorem Prestack.qcEvaluation_proj (Y : Prestack k)
    (y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌) :
    qcEvaluation Y y ≫ familyFibreProj (simplicialModuleFamilyProj k) _ = qcProj Y := by
  refine (Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ snd _ _) (coCartesianSectionsEval_comp _ _ y)).trans
      ((Category.assoc _ _ _).trans ?_)))
  exact (congrArg (lift (SSet.const y) (qcProj Y) ≫ ·) (whiskerRight_snd _ _)).trans (lift_snd _ _)

/-- The value of a sheaf at a simplicial point, a module over the algebra of the point. -/
def FurtherTheory.qcValue (Y : Prestack k)
    (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.QC Y : SSet.{u + 1}) ⟶
      (underlying (familyFibreProj (simplicialModuleFamilyProj k)
        ((Prestack.simplicialPointsOf.algebra Y).app _ y)) : SSet.{u + 1}) :=
  InfinityCat.underlyingMap (Prestack.qcEvaluation Y y) (Prestack.qcEvaluation_proj Y y)

end DerivedGeometry
