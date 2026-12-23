/-
The laws of disjoint union for the operations by chosen gluings.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.StructuralTensor
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SumHorizontal
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SumVertical

/-!
# The laws of disjoint union

Where signatures are local, determine the classes and add along neutral pieces, disjoint union
commutes with both compositions by chosen gluings.

## Main results

* `BordismPresentation.Signature.GluingData.sumLaws`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature.GluingData

open BordismB BordismB.CSig

/-- Disjoint union commutes with both compositions by chosen gluings. -/
theorem sumLaws (G : GluingData) (hL : IsLocal) (hN : IsNeutral) : SumLaws G.operations where
  sum_vcomp := G.sum_vcomp hL
  sum_hcomp := G.sum_hcomp hL hN fun f g f' g' =>
    (G.extendsOverBounding_sumGlueDiffeo f g f' g').symm

end BordismPresentation.Signature.GluingData

end
