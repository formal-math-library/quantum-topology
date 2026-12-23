/-
The structure cells are good and the circle pseudomonoid exists.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.NaturalGood
import Canon.Lemmas.BordismPresentation.Signature.Model.SegmentCells
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.Circle
import Canon.Lemmas.BordismPresentation.Signature.Proofs.WeightsDetermine

/-!
# The structure cells are good

The segment cells and the naturality squares of a componentwise-signature bordism bicategory
are good, so its cells of weight zero are closed and the circle pseudomonoid exists in it.

## Main results

* `BordismPresentation.Signature.hasGoodStructureCells`: every such bicategory has good structure
  cells.
* `BordismPresentation.Signature.exists_circlePseudomonoid`: it has a circle pseudomonoid.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

variable (B : ComponentwiseSignatureBordismBicategory)

/-- **The structure cells are good**, with their inverses. -/
theorem hasGoodStructureCells : HasGoodStructureCells B where
  tensorId := isGoodCell_tensorId
  assocNat := isGoodCell_assocNat
  assocCounit a b c := (isGoodCell_assocUnit a b c).2
  pentagonator := isGoodCell_pentagonator
  middleUnitor a b := (isGoodCell_twoUnitors a b).2.1
  braidingNat := isGoodCell_braidingNat
  braidingCounit a b := (isGoodCell_braidingUnit a b).2
  hexR a b c := (isGoodCell_hexagonators a b c).1
  hexS a b c := (isGoodCell_hexagonators a b c).2
  syllepsis := isGoodCell_syllepsis

/-- **The circle pseudomonoid exists** in every componentwise-signature bordism bicategory. -/
theorem exists_circlePseudomonoid :
    ∃ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P :=
  exists_isCirclePseudomonoid B (fun a b => weightsDetermine (B.obj a) (B.obj b))
    (hasGoodStructureCells B)

end BordismPresentation.Signature

end
