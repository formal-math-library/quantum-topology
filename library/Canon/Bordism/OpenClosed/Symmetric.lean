/-
The symmetry of the open-closed cobordism category.
-/
import Canon.Bordism.OpenClosed.Monoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The exchange of two disjoint summands

The open-closed cobordism category is symmetric monoidal: the symmetry is the class of the
exchange of the two summands of a disjoint union.

## Main definitions

* `CompactOrientedCurve.symmetricCategory.exchange X Y`: the exchange of two summands.
* `CompactOrientedCurve.symmetricCategory`: the symmetric braiding.
-/

open CategoryTheory MonoidalCategory CompactOrientedCurve OpenClosedBordism

noncomputable section

namespace CompactOrientedCurve

/-- The exchange of the two summands of a disjoint union, as an isomorphism of the category. -/
def symmetricCategory.exchange (X Y : CompactOrientedCurve) : X.sum Y ≅ Y.sum X :=
  isoOfDiffeo (sumComm X Y) (preserves_sumComm X Y)

/-- The symmetric braiding of the open-closed cobordism category, given by the exchange of the
two summands of a disjoint union.

See more: lauda-pfeiffer-open-closed-strings p.16
Convention: one boundary label, as in `2Cob^ext`; all one-manifolds rather than sequences, and the inclusion of the category of sequences carries `OpenClosedWord.symmetricCategory` to this symmetry. -/
instance symmetricCategory : SymmetricCategory CompactOrientedCurve where
  braiding X Y := (symmetricCategory.exchange X Y : X ⊗ Y ≅ Y ⊗ X)
  braiding_naturality_right X _ _ f := Hom.tensor_comp_braiding (𝟙 X) f
  braiding_naturality_left f X := Hom.tensor_comp_braiding f (𝟙 X)
  hexagon_forward := Hom.hexagon_forward
  hexagon_reverse := Hom.hexagon_reverse
  symmetry X Y := Hom.ofDiffeo_comp_ofDiffeo_symm (sumComm X Y) _ _

end CompactOrientedCurve
