import Canon.CobordismGeneral.Generation.Proofs.Models.PairClasses
import Canon.CobordismGeneral.Values.Proofs.StepPath.PairEnd
import Canon.CobordismGeneral.Values.Proofs.StepPath.Path

/-!
# The end of the path at the corner of old data

The last corner of the path from the box of the exchange is the corner of the old data of the
pairs at the coordinate framing, so the box of the exchange is joined to that corner.

## Main results

* `CobordismGeneral.Values.turnedPairCorner_eq`: the end of the path.
* `CobordismGeneral.Values.π₀_mk_exchangeCorner_eq_pairOldMap`: the corner is joined to the box.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow CobordismGeneral.Generation
open CobordismLow.Local (insertParam pairIndex)
open CobordismLow.Sites (pairGrid intervalReading)
open Canon (mapSpace)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {j c : ℕ} (hk : c + 2 ≤ j + 3) (hc : c ≤ j + 1)

/-- **The end of the path is the corner of the old data** at the coordinate framing. -/
theorem turnedPairCorner_eq :
    turnedPairCorner hk hc =
      Local.Sub.homOfLE (Local.part_mono (cubeCorner_le_old (j + 1))) ≫
        insertParam _ (coordinateFraming (show c + 1 + 1 ≤ j + 1 + 2 by omega)) ≫
          pairOldMap (j + 1) (c + 1) := by
  rw [← cancel_mono (filtration (j + 2) (c + 2)).ι, turnedPairCorner, Category.assoc,
    isSaddleCorner_turn.insertParam_map_eq_pairFamilies (by omega) hc _ intervalReading
      (read_pathVertex 1) (fun r x ↦ linearGrid_one (centredPairGrid Unit) (pairGrid Unit) r x)
      (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩)
      (fun z ↦ by simp [foldPlane, turnedProfile, Sites.pairProfile]; ring) rfl rfl rfl,
    ← pairFamiliesAll_eq]
  rfl

/-- **The box of the exchange is joined to the corner of the old data.** -/
theorem π₀_mk_exchangeCorner_eq_pairOldMap :
    SSet.π₀.mk (mapSpace.ofHom (exchangeCorner hk hc)) = SSet.π₀.mk (mapSpace.ofHom
      (Local.Sub.homOfLE (Local.part_mono (cubeCorner_le_old (j + 1))) ≫
        insertParam _ (coordinateFraming (show c + 1 + 1 ≤ j + 1 + 2 by omega)) ≫
          pairOldMap (j + 1) (c + 1))) :=
  (π₀_mk_exchangeCorner hk hc).trans (by rw [turnedPairCorner_eq])

end CobordismGeneral.Values
