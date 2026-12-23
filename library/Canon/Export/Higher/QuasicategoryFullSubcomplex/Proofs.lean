import Canon.Bridge.Proofs.Export.Higher.QuasicategoryEdges
import Canon.Export.Higher.QuasicategoryFullSubcomplex.Statements

/-!
# Proof that full simplicial subsets of quasicategories are quasicategories
-/

universe u

open Simplicial

namespace Export

/-- A full simplicial subset of a quasicategory is a quasicategory.

Route: `Export.Higher.quasicategory_fullSubcomplex`, which is the older theorem
`SSet.quasicategory_fullSubcomplex` with the two subsets identified. -/
theorem quasicategory_fullSubcomplex_proved (X : SSet.{u}) [SSet.Quasicategory X]
    (S : Set (X _⦋0⦌)) : SSet.Quasicategory (InfinityCat.fullSubcomplex X S : SSet.{u}) :=
  Higher.quasicategory_fullSubcomplex S

end Export
