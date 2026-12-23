/-
The ball with the opposite orientation.
-/
import Canon.Lemmas.Bordism.SphereReflection
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Ball
import Canon.Lemmas.BordismPresentation.Signature.FourBound.IsoAlgebra
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# The reversed ball

A reflection of four-space carries the ball onto itself with the opposite orientation, so the
reversed ball is the ball with the end renamed by the reflection of the sphere.

## Main results

* `BordismPresentation.Signature.Filling.ballReflectionIso`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature.Filling

open BordismB

/-- The reflection of four-space carries the renamed ball onto the reversed ball. -/
def ballReflectionIso :
    Iso (ball.map (sphereReflection 3) (preserves_sphereReflection 3)) ball.reverse :=
  Iso.ofEnd (firstReflection 3).toContinuousLinearEquiv.toDiffeomorph
    (show (Manifold.Orientation.euclidean 4).Preserves (-Manifold.Orientation.euclidean 4)
        (firstReflection 3).toContinuousLinearEquiv from
      (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff _).2 (by
        show LinearMap.det ((firstReflection 3).toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0
        rw [det_firstReflection]
        norm_num))
    fun t y => by
      have hy := (coe_sphereReflection 3 ((sphereReflection 3).symm y)).symm.trans
        (congrArg Subtype.val ((sphereReflection 3).apply_symm_apply y))
      exact (congrArg (firstReflection 3) (ball_endMap t ((sphereReflection 3).symm y))).trans
        ((map_smul _ _ _).trans ((congrArg (Real.exp t • ·) hy).trans (ball_endMap t y).symm))

end BordismPresentation.Signature.Filling

end
