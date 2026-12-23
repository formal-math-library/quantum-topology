import Canon.Bridge.Proofs.CGP.State.Pants.Scalars
import Canon.Bridge.Proofs.CGP.State.Translation
import Canon.Bridge.Proofs.CGP.State.UnitBall

/-!
# The unit ball under the translation

The state translated from a unit ball of this library, relabelled to the reflected and recoloured
sphere of degree `0`, is the reflected and recoloured unit ball of the other part of the library.

## Main results

* `CGP.isDiffeomorphic_state_toOther_sphereImage`
-/

noncomputable section

open scoped Manifold ContDiff
open Canon (CobordismTransport)
open Canon.DecoratedSurface (gradingSphere)
open Canon.DecoratedCobordism (isDiffeomorphic_relabelIn_changeEmptyIn)

namespace CGP

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- The translated unit ball is the reflected, recoloured one. -/
theorem isDiffeomorphic_state_toOther_sphereImage
    (B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)) (hB : B.IsUnitBall)
    (Bu : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) (gradingSphere r 0))
    (hBu : Bu.IsUnitBall) :
    ((Translation.state (toOtherTranslation r) B).relabel (sphereImage r 0)).IsDiffeomorphic
      (((CobordismTransport.reflectRecolour (sigmaRecolouring r)).map Bu).relabelIn
        (CobordismTransport.reflectRecolour (sigmaRecolouring r)).empty) :=
  (UnitBall.isDiffeomorphic_relabel_of_isUnitBall hB B.isReading_toOther hBu (sigmaRecolouring r)
    (sigmaRecolouring_colour_highestWeightModule 0)).trans
      (isDiffeomorphic_relabelIn_changeEmptyIn _ _).symm

end CGP

end
