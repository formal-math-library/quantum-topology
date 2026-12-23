/-
The configuration of the first births of an oriented theory of surfaces.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RaisedReading
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MinimumUnit

/-!
# The configuration of the minimum

The oriented theory at the positive sign, on the configuration of the first births in the straight
direction, read in the truncation.

## Main definitions

* `FusionFieldTheory.Extension.minimumConfiguration`: the configuration of values.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.DimensionTwo.Generation (birthSub birthSub_le saddleSub_le maximumSub_le)
open CobordismLow.DimensionTwo.Framed (forgetLabels framedSub)
open CobordismLow.Local (part pairRegion pairCorner unitIndex insertParam)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (rotatedFrames stdReading birthZeroOnePair directionPoint)
open CobordismLow.Slices (directionSimplices)
open CobordismGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
    (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)

/-- An oriented theory at the positive sign on the configuration of the first births in the
straight direction, in the truncation. -/
abbrev minimumConfiguration :
    (mapSpace (part pairRegion).toDiagram
      (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌ :=
  (mapSpace.precomp (insertParam (part pairRegion).toDiagram planeVertex ≫ birthZeroOnePair ≫
      Local.Sub.homOfLE saddleSub_le) _).app (op ⦋0⦌)
    ((mapSpace.precomp (Local.Sub.homOfLE (birthSub_le.trans maximumSub_le)) _).app (op ⦋0⦌)
      ((mapSpace.precomp (framedSub.ι ≫ forgetLabels ≫ frameAt (QuotientGroup.mk 1 : Signs 2))
        _).app
        (op ⦋0⦌) ((Bridge.coherentNatIso _
          (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))).hom.app (op ⦋0⦌) W)))

end FusionFieldTheory.Extension
