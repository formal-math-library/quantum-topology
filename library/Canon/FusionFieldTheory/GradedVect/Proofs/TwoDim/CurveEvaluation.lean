import Canon.CobordismGeneral.Slices.Proofs.Evaluation
import Canon.CobordismLow.DimensionTwo.Proofs
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CurveAction

/-!
# Values of theories of coloured curves

A theory of coloured curves has a value at the point with the colour of the last time.  The
value of the restriction of a theory of the plane is its value at the framed point, and for a
theory of constant colour it is the value at the point.

## Main definitions

* `FusionFieldTheory.TwoDim.basePair`: the point with the colour of the last time.
* `FusionFieldTheory.TwoDim.evalBase C`: the value at the point with the base colour.

## Main results

* `FusionFieldTheory.TwoDim.restrictCurves_evalBase`
* `FusionFieldTheory.TwoDim.constantColour_evalBase`
* `FusionFieldTheory.TwoDim.exists_constantColour_evalBase_eq`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow (objectIndex)
open CobordismLow.Slices (forgetLast baseDirection)
open CobordismGeneral.Assembly (framesPoint)

noncomputable section

namespace FusionFieldTheory.TwoDim

/-- The point with the colour of the last time. -/
def basePair : (curveSource.obj (objectIndex 2)) _⦋0⦌ :=
  (PBordFrGamma.point 1, ContinuousMap.const (ExtSimplex 0) baseDirection)

/-- The product of the point of base colour with the interval is the framed point. -/
theorem curveProduct_app_basePair :
    (curveProduct.app (objectIndex 2)).app (op ⦋0⦌) basePair = framesPoint 2 :=
  congrArg ((CobordismLow.DimensionTwo.Framed.forgetLabels.app (objectIndex 2)).app (op ⦋0⦌))
    CobordismLow.Slices.sliceMap_point

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The value of a theory of coloured curves at the point with the base colour. -/
def evalBase :
    coherentNat curveSource (Functor.uncurry.obj C) ⟶
      (Functor.uncurry.obj C).obj (objectIndex 2) :=
  coherentNat.evalAt (objectIndex 2) basePair

/-- The restriction of a theory of the plane has at the base colour its value at the framed
point. -/
theorem restrictCurves_evalBase :
    restrictCurves C ≫ evalBase C =
      coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex 2) (framesPoint 2) :=
  (coherentNat.precomp_evalAt curveProduct (objectIndex 2) basePair).trans
    (congrArg (coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex 2))
      curveProduct_app_basePair)

/-- A theory that forgets the colours has at the base colour its value at the point. -/
theorem constantColour_evalBase :
    constantColour C ≫ evalBase C =
      coherentNat.evalAt (F := forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
        (G := Functor.uncurry.obj C) (objectIndex 2) (PBordFrGamma.point 1) :=
  coherentNat.precomp_evalAt _ (objectIndex 2) basePair

variable {C}

/-- For a target with duals for objects, theories of framed curves read in two directions are
given by their values at the point. -/
theorem isWeakEquivalence_evalAt_curves (hC : IsSymmetricMonoidalComplete C)
    (hd : AdmitsAdjoints 1 (deloopingSpace C)) :
    HigherCat.IsWeakEquivalence
      (coherentNat.evalAt (F := forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
        (G := Functor.uncurry.obj C) (objectIndex 2) (PBordFrGamma.point 1)) := by
  have hT := CobordismLow.Slices.isSymmetricMonoidalComplete_truncation hC
  have hD : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1) :=
    ⟨by unfold AdmitsAdjoints at hd ⊢; rwa [CobordismLow.Slices.cells_one_truncation],
      fun j hj hj' ↦ absurd hj' (by omega)⟩
  exact CobordismGeneral.Slices.isWeakEquivalence_evalAt_forgetLast (n := 1)
    (W := Functor.uncurry.obj (PBordFrGamma 1 1)) (PBordFrGamma.point 1) hC
    ((CobordismGeneral.Slices.isWeakEquivalence_evalAt_iff_precomp _).2
      (CobordismLow.Slices.isWeakEquivalence_precomp_curvePoints hT hD))

/-- **For a target with duals every object is, up to a path, the value at the base colour of a
theory of constant colour.** -/
theorem exists_constantColour_evalBase_eq (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (x : ((Functor.uncurry.obj C).obj (objectIndex 2)) _⦋0⦌) :
    ∃ z, SSet.π₀.mk ((evalBase C).app (op ⦋0⦌) ((constantColour C).app (op ⦋0⦌) z)) =
      SSet.π₀.mk x := by
  obtain ⟨z, hz⟩ := (isWeakEquivalence_evalAt_curves hC hd.1).bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  rw [← constantColour_evalBase, SSet.mapπ₀_mk] at hz
  exact ⟨z, hz⟩

end FusionFieldTheory.TwoDim
