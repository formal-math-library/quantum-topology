/-
The family of all lifts with the loops which act on the regular boundary.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.SelectedFamily

/-!
# The family of lifts of the selected point

The selected point is found in one family: the values of all lifts of the theory of rows of a
theory of curves, moved to collapsed curves, with a member and loops at it composing as a group
with the cells of an action on the edge of the member as classes. The values of the family along
these loops are the ones by which the cap is selected.

## Main results

* `FusionFieldTheory.LiftFamily`: the data.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory MonoidalClosed HigherBord
  CobordismLow Canon.Bordism
open HigherCat hiding cellIndex pinned decalage
open HigherCat.Bridge
open CobordismLow.DimensionOne (constPower)
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Extension (familyHom)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels decalage proj rowCells baseUnit
  joinIndex joinRight joinRestrict lifts pointIndex)
open FusionFieldTheory.CircleValue (curves joinCurves fromTotal IsShiftedUpToPath collapsedCurves
  pointFrom unitVertices headRestrict tailRestrict rowsTheory rowTrack pinnedValue)

noncomputable section

namespace FusionFieldTheory

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌)
  (p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) (G : Type) [Mul G]

/-- The theory of rows of a theory of curves, in the rows of the undercategory. -/
abbrev rowsBase :=
  (coherentNat.postcomp curves (Functor.uncurry.map (baseUnit (rowCells C)))).app (op ⦋0⦌)
    (rowsTheory u)

/-- The family of all lifts with a member and loops at it composing as `G`. -/
structure LiftFamily where
  /-- The realised object under the unit. -/
  realised : ((Codiagonal.obj (decalage C)).obj (1 : ℕ)).Obj
  /-- The joins of the total spaces. -/
  joins : joinIndex ⋙ Canon.InjectiveReplacement.obj
    (Functor.uncurry.obj (Codiagonal.obj (decalage C))) ⟶ model (decalage C)
  /-- The shifted cells. -/
  shifts : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C
  /-- The values of the lifts. -/
  values : joinCurves ⋙ tensorRight (lifts (proj C) (rowsBase u)) ⟶
    onLevels shiftLevels ⋙ model C
  /-- The homotopy from the shifted values of the theories of the lifts. -/
  homotopy : (joinCurves ⋙ tensorRight (lifts (proj C) (rowsBase u))) ⋙
      tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ model C
  values_head : values ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p
  values_tail : values ≫ tailRestrict (model C) =
    Canon.mapSpace.proj joinCurves _ ≫ rowTrack (strictHom u)
  joins_unit : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ joins =
    Functor.whiskerLeft joinIndex (fromTotal (decalage C)) ≫ joinRestrict (decalage C)
  shifts_head : shifts ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p
  isShiftedUpToPath : IsShiftedUpToPath shifts
  homotopy_zero : ∀ d, SSet.ι₀ ≫ homotopy.app d = (Functor.whiskerLeft joinIndex
    (strictHom (familyTheory (F := curves)
      (hoFiber.ι _ _ : lifts (proj C) (rowsBase u) ⟶ _))) ≫ joins ≫ shifts).app d
  homotopy_one : ∀ d, SSet.ι₁ ≫ homotopy.app d = values.app d
  homotopy_head : homotopy ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p
  /-- The theory on collapsed curves of the moved family. -/
  collapsedTheory : forgetLast ⋙ collapsedCurves ⟶
    model C ⋙ ihom (lifts (proj C) (rowsBase u))
  /-- The family moved to collapsed curves. -/
  collapsed : joinIndex ⋙ collapsedCurves ⟶
    onLevels shiftLevels ⋙ (model C ⋙ ihom (lifts (proj C) (rowsBase u)))
  /-- The homotopy to the collapsed family. -/
  collapsing : joinCurves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    onLevels shiftLevels ⋙ (model C ⋙ ihom (lifts (proj C) (rowsBase u)))
  collapsed_tail : collapsed ≫ tailRestrict (model C ⋙ ihom (lifts (proj C) (rowsBase u))) =
    Functor.whiskerRight joinRight collapsedCurves ≫ collapsedTheory
  collapsedTheory_collapse : Functor.whiskerLeft forgetLast CircleValue.collapse ≫ collapsedTheory =
    strictHom u ≫ constPower (model C) _
  collapsed_head : collapsed ≫ headRestrict (model C ⋙ ihom (lifts (proj C) (rowsBase u))) =
    pointFrom _ ≫ unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) _
  collapsing_start : CircleValue.cylinderStart joinCurves ≫ collapsing = familyHom values (𝟙 _)
  collapsing_stop : CircleValue.cylinderStop joinCurves ≫ collapsing =
    Functor.whiskerLeft joinIndex CircleValue.collapse ≫ collapsed
  collapsing_head : collapsing ≫ headRestrict (model C ⋙ ihom (lifts (proj C) (rowsBase u))) =
    pointFrom _ ≫ unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) _
  collapsing_tail : collapsing ≫ tailRestrict (model C ⋙ ihom (lifts (proj C) (rowsBase u))) =
    CircleValue.cylinderProj joinCurves ≫ familyHom values (𝟙 _) ≫
      tailRestrict (model C ⋙ ihom (lifts (proj C) (rowsBase u)))
  collapsed_point : ∃ e : joinIndex ⋙ CircleValue.pointLines ⟶ onLevels shiftLevels ⋙ model C,
    Functor.whiskerLeft joinIndex (Limits.pushout.inr _ _) ≫ collapsed =
      e ≫ constPower (onLevels shiftLevels ⋙ model C) _
  /-- The member. -/
  base : (lifts (proj C) (rowsBase u)) _⦋0⦌
  value_base : SSet.π₀.mk ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌)
      ((hoFiber.ι _ _ : lifts (proj C) (rowsBase u) ⟶ _).app (op ⦋0⦌) base)) =
    SSet.π₀.mk realised
  isComponentEquivalence_pinnedValue :
    IsComponentEquivalence (pinnedValue values values_head values_tail)
  isComponentEquivalence_pinnedValue_moved : ∀ r : curves ≅ curves,
    IsComponentEquivalence (pinnedValue (CircleValue.movedCurves r.hom _ ≫ values)
      (CircleValue.movedCurves_head values_head r.hom)
      (CircleValue.movedCurves_tail values_tail r.hom))
  /-- The loops. -/
  loop : G → (circle ⟶ lifts (proj C) (rowsBase u))
  loop_base : ∀ γ, (loop γ).app (op ⦋0⦌) circleBase = base
  loop_mul : ∀ γ δ, HoArrow.IsComposite (pathArrow (circleProj ≫ loop γ))
    (pathArrow (circleProj ≫ loop δ)) (pathArrow (circleProj ≫ loop (γ * δ)))
  loop_injective : Function.Injective fun γ => pathArrow (circleProj ≫ loop γ)

end FusionFieldTheory
