/-
Coloured curves as surfaces without critical points of the last time.
-/
import Canon.CobordismGeneral.Values.Proofs.Base.DimensionTwo
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CurveAction

/-!
# Coloured curves among the bordisms without critical points

The products of coloured curves with the interval have no critical point of the last time, and
restriction along them identifies theories of such bordisms with theories of coloured curves.

* `FusionFieldTheory.TwoDim.regularCurveProduct`: the products without critical points.
* `FusionFieldTheory.TwoDim.isWeakEquivalence_precomp_regularCurveProduct`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow.DimensionTwo
open CobordismLow.Slices (Directions directionSimplices forgetLast colouredPairing sliceMap
  regularSub toRegular zeroRegular)
open CobordismGeneral.Values (forgetPlane)

noncomputable section

namespace FusionFieldTheory.TwoDim

/-- Coloured curves times the interval, among the bordisms without critical points of the last
time. -/
def regularCurveProduct : curveSource ⟶ (regularSub (fieldStructure (frameType 2 2))).toDiagram :=
  sliceMap ≫ forgetPlane

/-- They are the products with the interval. -/
theorem regularCurveProduct_ι :
    regularCurveProduct ≫ (regularSub (fieldStructure (frameType 2 2))).ι = curveProduct :=
  show Functor.whiskerLeft forgetLast (colouredPairing Directions) ≫ toRegular ≫
      (regularSub (framingStructure 2)).ι ≫ CobordismLow.Slices.framesIso.hom ≫
        Framed.zeroLabels ≫ Framed.forgetLabels = _ by
    rw [Framed.zeroLabels_forgetLabels, Category.comp_id]
    rfl

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Theories of bordisms without critical points of the last time are theories of coloured
curves.** -/
theorem isWeakEquivalence_precomp_regularCurveProduct (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp regularCurveProduct (CobordismLow.Local.model C)) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have : IsIso (CobordismLow.Local.Sub.homOfLE
      (CobordismLow.Slices.criticalSub_false_eq.ge :
        regularSub (fieldStructure Framed.labelType) ≤ _)) :=
    ⟨CobordismLow.Local.Sub.homOfLE CobordismLow.Slices.criticalSub_false_eq.le,
      CobordismLow.Slices.homOfLE_comp_homOfLE _ _, CobordismLow.Slices.homOfLE_comp_homOfLE _ _⟩
  rw [regularCurveProduct, Canon.mapSpace.precomp_comp, sliceMap, Canon.mapSpace.precomp_comp]
  exact (CobordismGeneral.Values.isWeakEquivalence_precomp_forgetPlane hC).comp
    (((CobordismLow.Slices.isLocal_toRegular.comp (CobordismLow.Slices.isLocal_zeroRegular.comp
      (CobordismLow.Local.isLocal_of_isIso _))).isWeakEquivalence hT).comp
        (CobordismLow.Slices.isWeakEquivalence_precomp_forgetLast
          (CobordismLow.Slices.isLocal_colouredPairing Directions) hC))

end FusionFieldTheory.TwoDim
