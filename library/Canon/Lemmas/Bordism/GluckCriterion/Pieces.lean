/-
The pieces of the product of two spheres cut along a torus.
-/
import Canon.Lemmas.Bordism.GluckCriterion.Models
import Canon.Lemmas.Bordism.PuncturedSphereDisc

/-!
# The pieces of the Gluck criterion

## Main definitions

* `BordismB.IsDiscBundle W ι`: `W` is `S² × D²`.
* `BordismB.IsTubeExterior R Q ι`: `Q` is the four-ball less the open small tube.
* `BordismB.IsDiscBundleTube R K C ι`: `C` is `S² × D²` less the open small tube, placed in it by
  the fibre ball.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open Manifold.CircleSurgery

/-- The bordism `W` from the empty manifold is `S² × D²`, the end being `(s, θ) ↦ (s, θ)`. -/
def IsDiscBundle (W : BordismB (ClosedOrientedManifold.empty 3) SphereCircle.manifold)
    (ι : W.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) W ι ∧
    range ι = univ ×ˢ closedBall 0 1 ∧
    ∀ y, ι (W.outEnd y) = SphereDiscModel.collar (0, y)

/-- The bordism `Q` to the three-sphere is the four-ball less the open small tube, the incoming
end being the boundary of the tube. -/
def IsTubeExterior (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (Q : BordismB SphereCircle.manifold (ClosedOrientedManifold.sphere 3))
    (ι : Q.carrier → EuclideanSpace ℝ (Fin 4)) : Prop :=
  IsDomain (Manifold.Orientation.euclidean 4) Q ι ∧
    range ι = closedBall 0 1 \ smallTube R '' {p | ‖p.1‖ < 1} ∧
    (∀ y, ι (Q.inEnd y) = smallTube R (torusCollar (0, y))) ∧
    ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ι (Q.outEnd z) = (z : EuclideanSpace ℝ (Fin 4))

/-- The bordism `C` from `S² × S¹` to itself is `S² × D²` less the image of the open small tube
under the fibre ball, the incoming end being the boundary of the tube. -/
def IsDiscBundleTube (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (K : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (C : BordismB SphereCircle.manifold SphereCircle.manifold)
    (ι : C.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) C ι ∧
    range ι = (univ ×ˢ closedBall 0 1) \ (fibreBall K ∘ smallTube R) '' {p | ‖p.1‖ < 1} ∧
    (∀ y, ι (C.inEnd y) = fibreBall K (smallTube R (torusCollar (0, y)))) ∧
    ∀ y, ι (C.outEnd y) = SphereDiscModel.collar (0, y)

end BordismB
