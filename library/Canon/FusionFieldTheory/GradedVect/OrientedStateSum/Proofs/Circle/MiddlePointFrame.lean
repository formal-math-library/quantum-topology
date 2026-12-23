/-
The first point of the middle of a coloured circle is the framed point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredChains
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.MiddlePoints

/-!
# The frame of the moving point

The point of the middle of a cut circle which moves along a loop of colours is, with the colours
forgotten, in the component of the point with the standard frame: the moving colours of the
circle act where a loop of colours of the framed point acts.

## Main results

* `FusionFieldTheory.CircleValue.π₀_mk_middlePoint_fst`: **the moving point is the coloured point.**
* `FusionFieldTheory.CircleValue.π₀_mk_forgetColour_middlePoint_fst`: so its curve is the point.
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism
open CobordismLow CobordismLow.Slices
open CobordismLow.DimensionOne (openBord openPoint pointArrow openFieldι)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Extension (forgetColour)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- The points of the middle are the ends of the upper elbow with one colour for all. -/
theorem middlePoint_eq_plainColour (β : Fin 2) :
    middlePoint β =
      ((plainColour PUnit.unit.{1}).app (DimensionOne.Index.mk 1 0)).app (op ⦋0⦌)
        ((openBord.map (pointArrow β)).app (op ⦋0⦌)
          (((forgetOpen ℝ).app _).app (op ⦋0⦌) openEndsVertex)) := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((plainColour PUnit.unit.{1}).naturality (pointArrow β)) (op ⦋0⦌)) _).symm
  refine Eq.trans ?_ (congrArg (((Opens.fieldBord (colouredFrameType PUnit.{1})).map
    (pointArrow β)).app (op ⦋0⦌)) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app (forgetOpen_plainColour (X := ℝ) PUnit.unit.{1}) _) (op ⦋0⦌))
        openEndsVertex).symm)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((recolour (ContinuousMap.const ℝ PUnit.unit.{1})).naturality (pointArrow β)) (op ⦋0⦌))
      lineEndsVertex

/-- **The moving point is the coloured point**, up to a path. -/
theorem π₀_mk_middlePoint_fst :
    SSet.π₀.mk (middlePoint 0) =
      SSet.π₀.mk (((plainColour PUnit.unit.{1}).app (DimensionOne.Index.mk 1 0)).app (op ⦋0⦌)
        openPoint) :=
  (congrArg SSet.π₀.mk (middlePoint_eq_plainColour 0)).trans
    (HigherCat.Bridge.π₀_mk_app_eq ((plainColour PUnit.unit.{1}).app (DimensionOne.Index.mk 1 0))
      π₀_mk_openEnds_first)

/-- The curve of the moving point is in the component of the framed point. -/
theorem π₀_mk_forgetColour_middlePoint_fst :
    SSet.π₀.mk (((forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 0)) =
      SSet.π₀.mk (framesPoint 1) := by
  refine (HigherCat.Bridge.π₀_mk_app_eq ((forgetColour PUnit.{1}).app _)
    π₀_mk_middlePoint_fst).trans (congrArg SSet.π₀.mk ?_)
  exact StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ rfl

end FusionFieldTheory.CircleValue
