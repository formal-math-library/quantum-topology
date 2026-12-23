/-
The symmetric monoidal 3-category of conformal nets as a dicategory object.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.AssociatorStructures
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.CompositionCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityExpansionAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Invertible
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.SwitchIdentityAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VerticalCoherence

/-!
# The dicategory object of conformal nets

The operations and coherence cells of nets, defects and sectors satisfy the axioms of a dicategory
object in symmetric monoidal categories.

## Main definitions

* `FieldTheoryResults.ConformalNets.LawfulChoices.dicategory`: this dicategory object.
-/

open FieldTheoryResults.ConcreteTwoCategory (smc)

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- **The symmetric monoidal 3-category of finite conformal nets**, defects, sectors and
intertwiners, with the spatial tensor product: a dicategory object in symmetric monoidal
categories.

See more: Bartels, Douglas, Henriques, Conformal nets IV: The 3-category, pdf p. 5. -/
def LawfulChoices.dicategory (C : LawfulChoices) : Dicategory smc.{1, 0} where
  toTransformations := C.transformations
  leftId_invertible := C.leftId_invertible
  rightId_invertible := C.rightId_invertible
  vertical := C.verticalCoherence
  composition := C.compositionCoherence
  associator := C.associatorCoherence
  pentagon := C.pentagonCoherence
  pass := C.passCoherence
  switchIdentity := C.switchIdentityCoherence
  identityExpansion := C.identityExpansionCoherence

end FieldTheoryResults.ConformalNets

end
