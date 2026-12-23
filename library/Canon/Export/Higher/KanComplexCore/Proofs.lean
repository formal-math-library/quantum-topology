import Canon.Bridge.Proofs.Export.Higher.QuasicategoryEdges
import Canon.Export.Higher.HasEquivalenceHornFillersQuasicategory.Proofs
import Canon.Export.Higher.KanComplexCore.Statements

/-!
# Proof that the core of a quasicategory is a Kan complex
-/

universe u

open CategoryTheory Simplicial

namespace Export

/-- The core of a quasicategory is a Kan complex.

Route: special left horns are filled by `hasEquivalenceHornFillers_proved` (Joyal's theorem),
then `Export.Higher.kanComplex_core`, which is the older theorem `SSet.kanComplex_core` with the
cores identified by `Export.Higher.core_eq`. -/
theorem kanComplex_core_proved (S : SSet.{u}) [SSet.Quasicategory S] :
    SSet.KanComplex (InfinityCat.core S : SSet.{u}) :=
  Higher.kanComplex_core (hasEquivalenceHornFillers_proved S)

end Export
