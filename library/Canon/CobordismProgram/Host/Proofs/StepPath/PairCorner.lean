import Canon.CobordismGeneral.Values.Proofs.StepPath.PairCorner
import Canon.CobordismProgram.Host.Proofs.Models.PairClasses
import Canon.CobordismProgram.Host.Proofs.StepPath.Path
import Canon.CobordismProgram.Host.Proofs.StepPath.PairEnd

/-!
# The end of the path at the corner of old data, in a host

The last corner of the path from the box of the exchange is the corner of the old data of the pairs
at the coordinate framing, so the box of the exchange is joined to that corner. This is shown here
in the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism HigherCat

open CobordismLow CobordismGeneral.Generation

open CobordismLow.Local (insertParam pairIndex)

open CobordismLow.Sites (pairGrid intervalReading)

open Canon (mapSpace)

open scoped unitInterval

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ} (hk : c + 2 ≤ j + 2) (hc : c ≤ j + 1)

/-- **The end of the path is the corner of the old data** at the coordinate framing. -/
theorem turnedPairCorner_eq :
    turnedPairCorner hk hc =
      Local.Sub.homOfLE (Local.part_mono (cubeCorner_le_old (j + 1))) ≫
        insertParam _ (coordinateFraming (show c + 1 + 1 ≤ j + 1 + 1 by omega)) ≫
          pairOldMap (j + 1) (c + 1) := by
  rw [← cancel_mono (filtration (j + 2) (c + 2)).ι, turnedPairCorner, Category.assoc,
    IsSaddleCorner.insertParam_map_eq_pairFamilies isSaddleCorner_turn (by omega) hc _
        intervalReading
      (read_pathVertex 1) (fun r x ↦ linearGrid_one (centredPairGrid Unit) (pairGrid Unit) r x)
      (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩)
      (fun z ↦ by simp [foldPlane, turnedProfile, Sites.pairProfile]; ring) rfl rfl rfl,
    ← pairFamiliesAll_eq]
  have e := insertParam_levelOld (j + 1) (c + 1)
    (coordinateFraming (show c + 1 + 1 ≤ j + 1 + 1 by omega))
  rw [levelSimplices_coordinateFraming] at e
  change _ = Local.Sub.homOfLE (Local.part_mono (cubeCorner_le_old (j + 1))) ≫
    (insertParam _ (coordinateFraming (show c + 1 + 1 ≤ j + 1 + 1 by omega)) ≫
      levelOld (j + 1) (c + 1)) ≫ oldInclusion (j + 1) (c + 1) ≫ pairFamiliesAll (j + 1) (c + 1)
  rw [e]
  exact NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- **The box of the exchange is joined to the corner of the old data.** -/
theorem π₀_mk_exchangeCorner_eq_pairOldMap :
    SSet.π₀.mk (mapSpace.ofHom (exchangeCorner hk hc)) = SSet.π₀.mk (mapSpace.ofHom
      (Local.Sub.homOfLE (Local.part_mono (cubeCorner_le_old (j + 1))) ≫
        insertParam _ (coordinateFraming (show c + 1 + 1 ≤ j + 1 + 1 by omega)) ≫
          pairOldMap (j + 1) (c + 1))) :=
  (π₀_mk_exchangeCorner hk hc).trans (by rw [turnedPairCorner_eq])

end CobordismProgram.Host
