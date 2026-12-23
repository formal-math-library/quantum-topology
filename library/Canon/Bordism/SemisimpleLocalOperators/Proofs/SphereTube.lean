/-
The product of a closed 3-manifold with the circle, minus a tube about an embedded sphere.
-/
import Canon.Bordism.Domain
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.StableInvariance.Domain
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus

/-!
# Tubes about spheres in products with the circle

A band of spheres `β : ℝ × S² → K` in a closed 3-manifold gives in `K × S¹` the tube
`S² × ℝ² → K × S¹` about the sphere `β(0, S²) × {1}`.  The complement of the open tube of radius
one is a bordism from `S² × S¹` to the empty manifold.

## Main definitions

* `RefinedNotions.IsSphereBand K β`: a band of spheres.
* `RefinedNotions.sphereTube β`: the tube.
* `RefinedNotions.IsTubeExterior β C e κ`: `C` is the complement of the tube.
-/

open Set Function BordismB
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

/-- A band of spheres in a closed 3-manifold: an orientation-preserving open embedding of
`ℝ × S²`. -/
def IsSphereBand (K : ClosedOrientedManifold 3)
    (β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier) : Prop :=
  IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ β ∧ Injective β ∧
    (Manifold.lineOrientation.prod (Manifold.sphereOrientation 2)).Preserves K.orientation β

variable {K : ClosedOrientedManifold 3} {Y : ClosedOrientedManifold 3}

/-- The tube about the sphere `β(0, S²) × {1}` in `K × S¹`. -/
def sphereTube (β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    K.carrier × Circle :=
  (β (q.2 0, q.1), Circle.exp (q.2 1))

/-- The bordism `C` from `Y` to the empty manifold is `K × S¹` without the open tube of radius one:
the map `κ` realises it as this domain of `K × S¹`, the incoming end being the boundary of the
tube, read through the identification `e` of `Y` with `S² × S¹`. -/
def IsTubeExterior (β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier)
    (C : BordismB Y (ClosedOrientedManifold.empty 3))
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (κ : C.carrier → K.carrier × Circle) : Prop :=
  IsDomain (I := (𝓡 3).prod (𝓡 1)) (K.orientation.prod Surface.circleOrientation) C κ ∧
    range κ = (sphereTube β '' {q | ‖q.2‖ < 1})ᶜ ∧
    ∀ y, κ (C.inEnd y) =
      sphereTube β ((e y).1, Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))

/-- The complement of the tube is determined by the band. -/
theorem IsTubeExterior.mk_eq_mk
    {β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier}
    {C C' : BordismB Y (ClosedOrientedManifold.empty 3)}
    {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    {κ : C.carrier → K.carrier × Circle} {κ' : C'.carrier → K.carrier × Circle}
    (h : IsTubeExterior β C e κ) (h' : IsTubeExterior β C' e κ') : Hom.mk C = Hom.mk C' :=
  Hom.mk_eq_mk (h.1.equiv h'.1 (h.2.1.trans h'.2.1.symm)
    (fun y => (h.2.2 y).trans (h'.2.2 y).symm) fun y => isEmptyElim y)

end RefinedNotions
