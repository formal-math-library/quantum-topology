/-
The pair of attachments at a puncture and at the marked point, along the standard isotopies.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSitePaths

/-!
# The attachments at a puncture and at a marked point

With the isotopies of `MarkedSitePaths`, planes attach along the collar of the puncture of a
punctured surface and at the end of the marked plane; with discs in the category of the plane this
is one pair of attachments.

* `FactorizationHomology.Bridge.punctureSite`, `pointSite`: the two sites.
* `punctureAttachments`: the pair.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)

/-- The site at the marked point. -/
abbrev pointSite : AttachSite (planeOperations h hG planesBraidPath) :=
  markedInSite h hG planesBraidPath dotAssocPath dotUnitPath dotLoopPath

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- The site at the puncture. -/
abbrev punctureSite : AttachSite (planeOperations h hG planesBraidPath) :=
  markedOutSite h hG planesBraidPath hr (insAssocPath hr) (insUnitPath hr) (insLoopPath hr)

/-- Discs in the category of the plane attached at the puncture and at the marked point. -/
abbrev punctureAttachments {A : Pr.{w, w, w + 1} k}
    (hA : readObj (markedData 𝔾) ⟨markedOne plane.{w + 1}, trivial⟩ = single A) :
    AttachmentPair A.carrier ((markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩)
      ((markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩) :=
  markedAttachments h hG planesBraidPath hA (punctureSite h hG hr) (pointSite h hG)

end FactorizationHomology.Bridge

end
