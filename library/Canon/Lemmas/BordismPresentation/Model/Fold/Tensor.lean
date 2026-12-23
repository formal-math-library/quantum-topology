/-
Shapes of 2-cells tensored with identities.
-/
import Canon.Lemmas.BordismPresentation.Model.ShapeGlue
import Canon.Lemmas.BordismPresentation.Model.ShapeReverseSum
import Canon.Lemmas.BordismPresentation.Model.StructureDiffeos

/-!
# Shapes of cells tensored with an identity

A cell tensored with an identity has the disjoint union of its shape and a product as a shape.
The counit of an adjunction tensored with an identity has the same shape, with the
source and the target read through the isomorphisms which regroup the pieces.  For a fold or a
cofold this is the fold space next to a product.

## Main results

* `BordismPresentation.Model.HasShape.leftTensorCounit`, `HasShape.rightTensorCounit`.
-/

open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation.Model

variable {m : ℕ} {X Y Z X' Y' : CobBicat m}

variable {f : Y ⟶ Y'} {g : Y' ⟶ Y}

/-- The shape of a counit tensored on the left with an identity. -/
theorem HasShape.leftTensorCounit (X : CobBicat m) {x : f ≫ g ⟶ 𝟙 Y}
    {Q : CellShape (glue f g) (cylinder Y.as)} (hx : HasShape x Q) :
    HasShape ((BordismBicat m).monoidal.leftTensorCounit X x)
      ((((cylinderShape (S := cylinder X.as) id).sum Q).relabelTgt
        (cylinderSumIso X.as Y.as).symm).relabelSrc (compLeftDiffeo X f g)) := by
  rw [leftTensorCounit_eq]
  exact (((hasShape_id (cylinder X.as)).sum hx).vcomp_ofDiffeo
    (cylinderSumIso X.as Y.as)).ofDiffeo_vcomp _

/-- The shape of a counit tensored on the right with an identity. -/
theorem HasShape.rightTensorCounit {x : f ≫ g ⟶ 𝟙 Y}
    {Q : CellShape (glue f g) (cylinder Y.as)} (hx : HasShape x Q) (X : CobBicat m) :
    HasShape ((BordismBicat m).monoidal.rightTensorCounit x X)
      (((Q.sum (cylinderShape (S := cylinder X.as) id)).relabelTgt
        (cylinderSumIso Y.as X.as).symm).relabelSrc (compRightDiffeo f g X)) := by
  rw [rightTensorCounit_eq]
  exact ((hx.sum (hasShape_id (cylinder X.as))).vcomp_ofDiffeo
    (cylinderSumIso Y.as X.as)).ofDiffeo_vcomp _

end BordismPresentation.Model
