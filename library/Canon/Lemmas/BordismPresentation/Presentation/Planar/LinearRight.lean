/-
The twist II is linear for a multiplication on the right.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.RightLinear
import Canon.Lemmas.BordismPresentation.Presentation.Planar.SegmentSides
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# II is linear on the right

The two readings of II agree, so II and its inverse commute with a multiplication on the right
as the segment loops of the right Frobeniusator do.

## Main results

* `BordismPresentation.Planar.isLinearRight_dehnTwistII`, `isLinearRight_dehnTwistIIInv`.
-/

universe w v u

open CategoryTheory Bicategory

namespace BordismPresentation.Planar

variable {N : SymMonBicat.{w, v, u}} {D : ModularObjectData N}

/-- II is linear on the right. -/
theorem isLinearRight_dehnTwistII (h : D.IsRibbon) : IsLinearRight D D.dehnTwistII := by
  rw [dehnTwistII_eq, (segmentLoopLeft_eq_right h).1]
  exact isLinearRight_segmentLoopRight h _

/-- The inverse of II is linear on the right. -/
theorem isLinearRight_dehnTwistIIInv (h : D.IsRibbon) : IsLinearRight D D.dehnTwistIIInv :=
  IsLinearRight.inv (rigidityLaw_of_isRibbon h) (e :=
    { hom := D.dehnTwistII
      inv := D.dehnTwistIIInv
      hom_inv_id :=
        ModularObjectData.dehnTwistII_hom_inv_id (rigidityLaw_of_isRibbon h).1.1
            (rigidityLaw_of_isRibbon h).1.2
      inv_hom_id :=
        ModularObjectData.dehnTwistII_inv_hom_id (rigidityLaw_of_isRibbon h).1.1
            (rigidityLaw_of_isRibbon h).1.2 })
    (isLinearRight_dehnTwistII h)

end BordismPresentation.Planar
