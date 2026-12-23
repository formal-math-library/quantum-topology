/-
Isotopy in the 2-sphere of plane diagrams.
-/
import Canon.Diagram.PlaneIsotopy
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Diagrams on the 2-sphere

A diagram on the sphere `S² = ℝ² ∪ {∞}` that avoids the point at infinity is a plane diagram.  An
isotopy of the sphere may sweep a diagram across that point, so it identifies more plane diagrams
than an isotopy of the plane does.

## Main definitions

* `Diagram.PlaneDiagram.SphereIsotopic D D'`: an ambient isotopy of the sphere carries `D` onto
  `D'`, with directions and overcrossings.
-/

namespace Diagram

open scoped Manifold ContDiff

open Metric

/-- The vector `(2x, 2y, x² + y² - 1)` of `ℝ³`, on the ray through the point of the unit sphere
that lies over the point `(x, y)` of the plane. -/
noncomputable def twoSphereVec (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * x 0, 2 * x 1, x 0 ^ 2 + x 1 ^ 2 - 1]

/-- The vector `twoSphereVec x` is never zero. -/
theorem twoSphereVec_ne_zero (x : EuclideanSpace ℝ (Fin 2)) : twoSphereVec x ≠ 0 := by
  intro h
  have h0 : twoSphereVec x 0 = 0 := by rw [h]; rfl
  have h1 : twoSphereVec x 1 = 0 := by rw [h]; rfl
  have h2 : twoSphereVec x 2 = 0 := by rw [h]; rfl
  simp [twoSphereVec] at h0 h1 h2
  rw [h0, h1] at h2
  norm_num at h2

/-- The plane inside the unit sphere of `ℝ³`, as the complement of the pole `(0, 0, 1)`: the
inverse stereographic projection from that pole. -/
noncomputable def toTwoSphere (x : EuclideanSpace ℝ (Fin 2)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨‖twoSphereVec x‖⁻¹ • twoSphereVec x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (twoSphereVec_ne_zero x))]⟩

namespace PlaneDiagram

/-- Two plane diagrams are isotopic as diagrams on the sphere `S² = ℝ² ∪ {∞}`: there are a
bijection `σ` of the components, orientation preserving changes of parameter `φ i` of the circles,
and a smooth family of diffeomorphisms of the sphere, starting at the identity, whose last member
carries the curve `t ↦ D (σ i) (φ i t)` onto the curve `D' i`, the overcrossings of `D'` being the
images of those of `D`.  The plane lies in the sphere by inverse stereographic projection from a
pole, and in between the curves may pass through the pole.

See more: birman-brendle-braids-survey p.13
Convention: diagrams on the sphere are represented by plane diagrams, that is by diagrams avoiding one point ∞, the pole (0, 0, 1) of the unit sphere; the numbering and the parametrizations are immaterial and the directions are kept. -/
def SphereIsotopic {n : ℕ} (D D' : PlaneDiagram n) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (φ : Fin n → ℝ → ℝ), (∀ i, IsCircleReparam (φ i)) ∧
    Knot.SmoothAmbientIsotopic (𝓡 2)
      (fun x : Fin n × ℝ => toTwoSphere (D (σ x.1) (φ x.1 x.2)))
      (fun x : Fin n × ℝ => toTwoSphere (D' x.1 x.2)) ∧
    ∀ i t, D'.IsOver i t ↔ D.IsOver (σ i) (φ i t)

end PlaneDiagram

end Diagram
