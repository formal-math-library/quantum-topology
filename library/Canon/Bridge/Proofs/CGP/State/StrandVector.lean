/-
The vectors of the vertical arcs of a decorated surface read in the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.IdentityCylinder

/-!
# Vertical arcs over marked points

The reading of a decorated surface in the other part of the library frames the vertical arc at a marked point
by minus the vector of the point.

## Main results

* `CGP.DecoratedSurface.strandVector_toOther`.
-/

open scoped Manifold

noncomputable section

namespace CGP.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] (S : DecoratedSurface r)

/-- The vertical arc of the image at a point is framed by minus the vector of the point. -/
theorem strandVector_toOther (p : Fin (Nat.card S.marks)) :
    S.toOther.strandVector p = -((S.mark p).vec : EuclideanSpace ℝ (Fin 2)) := by
  show ((if (!(S.mark p).positive) = true then (1 : ℝ) else -1) •
    (if (S.mark p).positive then (S.mark p).vec else -(S.mark p).vec) :
      EuclideanSpace ℝ (Fin 2)) = _
  cases (S.mark p).positive
  · exact one_smul ℝ _
  · exact neg_one_smul ℝ _

end CGP.DecoratedSurface

end
