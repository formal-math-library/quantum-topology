import Canon.Bridge.Proofs.DerivedGeometry.ModuleHomologyShift
import Canon.Bridge.Proofs.DerivedGeometry.ModuleZero
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.ProperPushforward.PullbackFinite
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive

/-!
# Zero values of sheaves at dg points

The value of a sheaf at a dg point is a semifree module over its algebra, and it is zero in the
homotopy category exactly when it has no homology.

## Main results

* `DerivedGeometry.Prestack.valueTuple_eq_pointValue`: the value as a tuple.
* `DerivedGeometry.Prestack.isZero_pointValue_iff`: a value is zero when it has no homology.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open CategoryTheory.Limits

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)

/-- The value at a point as a tuple is the module of the value over its algebra. -/
theorem valueTuple_eq_pointValue (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    valueTuple Y F y = oneTuple R (moduleOf R ((pointValue hR).app _ F)) := by
  refine Eq.trans ?_ (tupleOf_moduleCategoryIncl R ((pointValue hR).app _ F))
  rw [← NatTrans.comp_app_apply, pointValue_incl, ← tupleOf_sectionMap]
  refine congrArg tupleOf ?_
  have h : (sectionMap Y F).app _ y = (qcohFamily Y).app _
      (y, (SSet.const F : (dgPoints Y : SSet.{u + 1}) ⟶ _).app _ y) := by
    rw [sectionMap_eq]
    rfl
  exact h.trans (congrArg ((qcohFamily Y).app (op ⦋0⦌))
    (Prod.ext (const_app_zero y F).symm (const_app_zero F y)))

include hR in
/-- A sheaf is zero at a point exactly when the module of its value has no homology. -/
theorem isZero_pointValue_iff (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    IsZero ((SSet.hoFunctor.map (pointValue hR)).toFunctor.obj (SSet.hoObj F)) ↔
      ∀ n, (moduleOf R ((pointValue hR).app _ F)).toDGModule.HomologyVanishes n := by
  have := quasicategory_moduleCategory R
  let := InfinityCat.hoPreadditive (isStableCategory_moduleCategory R)
  obtain ⟨z, hz⟩ := (isStableCategory_moduleCategory R).exists_zero
  refine ⟨fun h n => ?_, fun h => ?_⟩
  · exact homologyVanishes_moduleOf_of_iso
      ((isZero_hoObj_of_isZeroVertex hz).iso h) ((isZeroVertex_moduleCategory_iff z).1 hz n)
  · exact isZero_hoObj_of_isZeroVertex ((isZeroVertex_moduleCategory_iff _).2 h)

end DerivedGeometry.Prestack

end
