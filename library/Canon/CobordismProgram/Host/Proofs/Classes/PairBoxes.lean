import Canon.CobordismGeneral.Values.Proofs.Classes.PairBoxes
import Canon.CobordismProgram.Host.Proofs.Models.PairClasses

/-!
# The regular boxes of the families of the steps, in a host

Every member of the family of old data of a step has regular boxes, as the configuration has no
critical points over them. This is shown here in the classes of a host, for models level in the last
coordinate.
-/

open CategoryTheory MonoidalCategory Opposite HigherCat CobordismLow

open CobordismGeneral.Generation (framingSimplices)

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

open Simplicial

variable (j k : ℕ)

/-- **The members of the family of a step have regular boxes.** -/
theorem hasRegularBoxes_pairOldMap (t : (framingSimplices (k + 1) (j + 1)) _⦋0⦌) :
    HasRegularBoxes
      (toLastTwo j (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
        Local.insertParam _ t ≫ pairOldMap j k))
      (Functor.whiskerLeft (lastTwo j)
        (Local.Sub.homOfLE (monotone_filtration (Nat.zero_le (k + 1))))) :=
  hasRegularBoxes_cubeSide _ _ fun _ hz ↦ pairOldMap_mem_filtration_zero j k _ hz

end CobordismProgram.Host
