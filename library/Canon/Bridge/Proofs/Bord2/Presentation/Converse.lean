/-
The relations of the oriented bordism computad make cell data reduced.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Converse.Flips
import Canon.Bridge.Proofs.Bord2.Presentation.Converse.Swallowtails

/-!
# Cell data in which the relations of the oriented computad hold

Translated data in which the relations of `Bordism.bordTwoOrientedComputad` hold are reduced, so
coherent; conversely they hold in all reduced data.

## Main results

* `Canon.Bridge.OrientedDictionary.RelationsHold.isReduced`.
* `Canon.Bridge.OrientedDictionary.relationsHold_iff_isReduced`.
-/

open CategoryTheory Bicategory

namespace Canon.Bridge.OrientedDictionary

open Canon.Bord2.Oriented

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {D : CellData M}

/-- Cell data in which the translated relations hold are reduced. -/
theorem RelationsHold.isReduced (h : RelationsHold D) : D.IsReduced where
  cupSaddle := h.morse.1.1
  cupSaddleEv := h.morse.1.2
  saddleCap := h.morse.2.1
  saddleCapEv := h.morse.2.2
  swallowtail := h.swallowtails.1.1
  swallowtailRev := h.swallowtails.1.2
  swallowtailEv := h.swallowtails.2.1
  swallowtailEvRev := h.swallowtails.2.2
  cuspFlipPlusRev := h.cuspFlipPlusRev
  cuspFlipMinusRev := h.cuspFlipMinusRev
  cuspPlus_hom_inv := h.cusp_inverse.1.1
  cuspPlus_inv_hom := h.cusp_inverse.1.2
  cuspMinus_hom_inv := h.cusp_inverse.2.1
  cuspMinus_inv_hom := h.cusp_inverse.2.2

/-- The translated relations hold exactly in reduced cell data. -/
theorem relationsHold_iff_isReduced : RelationsHold D ↔ D.IsReduced :=
  ⟨fun h => h.isReduced, fun h => relationsHold_of_isReduced h⟩

end Canon.Bridge.OrientedDictionary
