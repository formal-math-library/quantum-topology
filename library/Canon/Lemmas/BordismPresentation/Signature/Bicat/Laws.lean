/-
The operations by chosen gluings satisfy the laws of a bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.LawsHorizontal
import Canon.Lemmas.BordismPresentation.Signature.Bicat.LawsInterchange
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Structural

/-!
# The laws of the operations

Where signatures are local, determine the classes and add along neutral pieces, the operations by
chosen gluings satisfy the laws from which the bicategory follows.

## Main results

* `BordismPresentation.Signature.GluingData.operationLaws`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature.GluingData

open BordismB BordismB.CSig

/-- The operations by chosen gluings satisfy the laws. -/
theorem operationLaws (G : GluingData) (hL : IsLocal) (hN : IsNeutral) (hZ : IsZeroGluing) :
    OperationLaws G.operations where
  determine := hL.determine
  structural := ⟨fun _ _ _ _ a => IsStructuralCell a, G.isClosedStructural hL hN hZ⟩
  id_vcomp := G.id_vcomp hL hN
  vcomp_id := G.vcomp_id hL hN
  vcomp_assoc := G.vcomp_assoc hL
  hcomp_vcomp := G.hcomp_vcomp hL
  hcomp_assoc := G.hcomp_assoc hL hN G.extendsOverBounding_assocDiffeo
  hcomp_leftUnit a := G.hcomp_leftUnit hL hN (G.extendsOverBounding_leftUnit _)
    (G.extendsOverBounding_leftUnit _) a
  hcomp_rightUnit a := G.hcomp_rightUnit hL hN (G.extendsOverBounding_rightUnit _)
    (G.extendsOverBounding_rightUnit _) a

end BordismPresentation.Signature.GluingData

end
