import Canon.CobordismGeneral.Generation.Proofs.Models.PairClasses
import Canon.CobordismGeneral.Values.Proofs.Classes.CubeBoxes

/-!
# The regular boxes of the families of the steps

Every member of the family of old data of a step has regular boxes, as the configuration has no
critical points over them.

## Main results

* `CobordismGeneral.Values.hasRegularBoxes_pairOldMap`
-/

open CategoryTheory MonoidalCategory Opposite HigherCat CobordismLow
open CobordismGeneral.Generation (pairOldMap filtration monotone_filtration framingSimplices)

noncomputable section

namespace CobordismGeneral.Values

open Simplicial

variable (j k : ℕ)

/-- **The members of the family of a step have regular boxes.** -/
theorem hasRegularBoxes_pairOldMap (t : (framingSimplices (k + 1) (j + 2)) _⦋0⦌) :
    HasRegularBoxes
      (toLastTwo j (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
        Local.insertParam _ t ≫ pairOldMap j k))
      (Functor.whiskerLeft (lastTwo j)
        (Local.Sub.homOfLE (monotone_filtration (Nat.zero_le (k + 1))))) :=
  hasRegularBoxes_cubeSide _ _ fun _ hz ↦ Generation.pairOldMap_mem_filtration_zero j k _ hz

end CobordismGeneral.Values
