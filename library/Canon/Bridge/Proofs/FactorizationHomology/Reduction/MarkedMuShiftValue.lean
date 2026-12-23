/-
The shift between a puncture and a marked point, with its laws.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMuTensor
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMuUnit
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPairValues
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedValueLinear
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SiteShift

/-!
# The marked shift of the gluing at a puncture

The punctured surface and the marked plane glue to the marked surface.  When each of the three has
one category as its value, the gluing is cocontinuous and linear in each variable, and with the
paths of the tensor, unit and loop laws it is a marked shift of the attachments at the puncture and
at the marked point.

* `FactorizationHomology.Bridge.isCocontinuousBilinear_markedMuSite`: the bilinearity.
* `markedMuShift`: the marked shift.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor IncreasingMap

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)

attribute [local instance] markedPreadditive markedLinear

variable {P Q T : Pr.{w, w, w + 1} k}
  (eO : readObj (markedData 𝔾) ⟨markedOne (unmarked S'), trivial⟩ = single P)
  (eN : readObj (markedData 𝔾) ⟨markedOne markedPlane.{w + 1}, trivial⟩ = single Q)
  (eT : readObj (markedData 𝔾) ⟨markedOne (ofChart e), trivial⟩ = single T)

include eO eN eT in
/-- The gluing at the puncture is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_markedMuSite
    (β : Path planesMulHom.{w + 1}
      (crossHom MarkedPointSurface.plane MarkedPointSurface.plane ≫ planesMulHom)) :
    Canon.IsCocontinuousBilinear k (markedMuSite hr h hG β).bifunctor :=
  isCocontinuousBilinear_along h hG eO eN eT (g := glueMu hr) fun i => by
    fin_cases i <;> exact Option.some_ne_none _

/-- **The marked shift** of the gluing of the punctured surface and the marked plane. -/
def markedMuShift :
    MarkedShift (attachmentPair (muOutSite hr h hG planesBraidPath) (muInSite h hG planesBraidPath))
      k ((markedReading 𝔾).obj ⟨markedOne (ofChart e), trivial⟩) :=
  (markedMuSite hr h hG planesBraidPath).toMarkedShift
    (isCocontinuousBilinear_markedMuSite hr h hG eO eN eT planesBraidPath)
    (markedMuUnitPaths hr h hG planesBraidPath) (markedMuLoopPaths hr h hG planesBraidPath)
    (markedMuTensorPaths hr h hG)

end FactorizationHomology.Bridge

end
