/-
Members with births as oriented bordisms, and their values.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedMembers
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SaddleTransfer

/-!
# Members with births as oriented bordisms

Framed bordisms with births are oriented by the positive sign, and an oriented theory is read on
framed bordisms at that sign; then the values at members with births are those at their oriented
bordisms.

## Main definitions

* `FusionFieldTheory.Extension.birthOriented`: members with births as oriented bordisms.
* `FusionFieldTheory.Extension.framedReading`: an oriented theory on framed bordisms.

## Main results

* `FusionFieldTheory.Extension.birthValues_framedReading`: the values at members with births.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherBord Canon.Bordism
  HigherCat.Bridge
open HigherCat hiding cellIndex mapSpace
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (birthSub birthSub_le saddleSub_le maximumSub_le)
open CobordismLow.DimensionTwo.Framed (forgetLabels framedSub)
open CobordismLow.Local (part pairRegion insertParam)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (birthZeroOnePair birthOneTwoPair)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values (planeVertex)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

/-- Framed bordisms with births, oriented by the positive sign. -/
abbrev birthOriented : birthSub.toDiagram ⟶ fieldBord (structureClassType 2 (Signs 2)) :=
  Local.Sub.homOfLE (birthSub_le.trans maximumSub_le) ≫ framedSub.ι ≫ forgetLabels ≫
    frameAt (QuotientGroup.mk 1 : Signs 2)

variable {Z : Local.Diagram 2} {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z}

variable (G) in
/-- An oriented theory on framed bordisms, at the positive sign. -/
abbrev framedReading : (mapSpace framedSub.toDiagram Z) _⦋0⦌ :=
  mapSpace.ofHom (framedSub.ι ≫ forgetLabels ≫ frameAt (QuotientGroup.mk 1 : Signs 2) ≫ G)

/-- The values of members with births are those of their oriented bordisms. -/
theorem birthValues_framedReading (x : (birthSub.toDiagram.obj
    (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌) :
    (birthValues (framedReading G)).app (op ⦋0⦌) x =
      (G.app _).app (op ⦋0⦌) ((birthOriented.app _).app (op ⦋0⦌) x) := by
  rw [birthValues, Generation.vertexApp, mapSpace.precomp_ofHom]
  rfl

end FusionFieldTheory.Extension
