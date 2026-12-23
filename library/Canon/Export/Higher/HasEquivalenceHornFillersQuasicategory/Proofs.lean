import Canon.Bridge.Proofs.Export.Higher.QuasicategoryEdges
import Canon.Export.Higher.HasEquivalenceHornFillersQuasicategory.Statements

/-!
# Proof of the filling of special outer horns
-/

universe u

open CategoryTheory Simplicial

namespace Export

/-- Special left horns of a quasicategory have fillers.

Route: `Export.Higher.exists_extension_horn_zero`, which is the theorem
`SSet.hasEquivalenceHornFillers` after `SSet.nonempty_invStruct_of_isIso_homMk`. -/
theorem hasEquivalenceHornFillers_proved (S : SSet.{u}) [SSet.Quasicategory S] :
    HasLeftEquivalenceHornFillers S := fun _ f hf =>
  Higher.exists_extension_horn_zero f hf

end Export
