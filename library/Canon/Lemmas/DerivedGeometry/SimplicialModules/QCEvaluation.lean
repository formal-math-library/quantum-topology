import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCValue
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCohMonoidal
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestrictColimits

/-!
# Evaluation of sheaves at a simplicial point

Evaluation at a simplicial point sends quasi-coherent sheaves, with their tensor product, to the
modules over the algebra of the point, and is symmetric monoidal.

## Main results

* `DerivedGeometry.Prestack.isSymMonFunctor_qcEvaluation`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Evaluation at a simplicial point is a symmetric monoidal functor. -/
theorem isSymMonFunctor_qcEvaluation (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
    (Y : Prestack k) (y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌) :
    IsSymMonFunctor (qcProj Y) (familyFibreProj (simplicialModuleFamilyProj k) _)
      (qcEvaluation Y y) := by
  have := quasicategory_tensor_NFin (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1})
  refine ⟨qcEvaluation_proj Y y, fun e he => ?_⟩
  refine IsCoCartesianEdge.of_isPullback (isPullback_familyFibre _ _) ?_
  have h := (hq.1.isCoCartesianEdge_familiesProj_iff
    (g := simplicialPointsOf.algebra Y ▷ _) e).1 he y
  refine (congrArg (IsCoCartesianEdge (simplicialModuleFamilyProj k)) ?_).mpr h
  exact congrArg (fun z => (familiesMap (simplicialModuleFamilyProj k) _).app _ (z, e))
    (const_app_one (A := (QCTensor Y : SSet.{u + 1})) y e)

/-- Evaluation on underlying infinity-categories, into a fibre of the family at one position. -/
theorem fibreMap_qcEvaluation_ι (Y : Prestack k)
    (y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌) :
    fibreMap (qcEvaluation Y y) (qcEvaluation_proj Y y) (NFin.pt 1) ≫
        (InfinityCat.fibre _ _).ι ≫ (InfinityCat.fibre _ _).ι =
      (QC Y).ι ≫ coCartesianSectionsEval (simplicialModuleFamilyProj k)
        (simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) y := by
  exact (Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg ((QC Y).ι ≫ ·) (qcEvaluation_ι Y y)))

end DerivedGeometry.Prestack
