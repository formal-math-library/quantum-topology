/-
The Gluck twist of `S² × S¹` and its action in a four-dimensional field theory.
-/
import Canon.Bordism.InducedMap
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The Gluck twist

The Gluck twist turns the sphere over the point `exp (2π i t)` of the circle through the angle
`2π t` about the third axis.

## Main definitions

* `BordismB.gluckTwist`: this map of `S² × S¹`.
* `BordismB.TQFT.GluckTwistActsTrivially Z`: its mapping cylinder goes to the identity.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace BordismB

/-- Rotation of `ℝ³` about the third axis through the angle of a point of the circle. -/
def axialRotation (z : Circle) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(z : ℂ).re * x 0 - (z : ℂ).im * x 1, (z : ℂ).im * x 0 + (z : ℂ).re * x 1, x 2]

/-- A rotation keeps the norm. -/
theorem norm_axialRotation (z : Circle) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖axialRotation z x‖ = ‖x‖ := by
  have h : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    linarith
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, axialRotation, Real.norm_eq_abs, sq_abs]
  simp
  linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * h

/-- The **Gluck twist** `(x, z) ↦ (ρ_z x, z)` of `S² × S¹`, where `ρ_z` is the rotation about the
third axis which multiplies `x₀ + i x₁` by `z`: over `z = exp (2π i t)` the sphere turns through
the angle `2π t`.

See more: reutter-semisimple-4-dimensional p.19
Convention: the fixed axis is the third one and the turn is counterclockwise about it. -/
def gluckTwist (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  (⟨axialRotation p.2 p.1, by
    rw [mem_sphere_zero_iff_norm, norm_axialRotation, norm_eq_of_mem_sphere]⟩, p.2)

namespace TQFT

/-- The Gluck twist **acts trivially** in the four-dimensional theory `Z`: on every closed
oriented 3-manifold `Y` identified with `S² × S¹`, a diffeomorphism `τ` which is the Gluck twist
under the identification has as induced map, the value of its mapping cylinder, the identity of
`Z(Y)`.

See more: reutter-semisimple-4-dimensional p.3
Convention: the map of a diffeomorphism is `BordismB.TQFT.inducedMap`; the Gluck twist is `BordismB.gluckTwist`, and `S² × S¹` has the product orientation. -/
def GluckTwistActsTrivially {k : Type u} [Field k] (Z : TQFT 3 (ModuleCat.{u} k)) : Prop :=
  ∀ (Y : ClosedOrientedManifold 3)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (τ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hτ : Y.orientation.Preserves Y.orientation τ),
    Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e →
      (∀ y, e (τ y) = gluckTwist (e y)) → Z.inducedMap τ hτ = LinearMap.id

end TQFT

end BordismB
