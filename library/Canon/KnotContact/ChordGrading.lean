/-
The grading of the Reeb chords of conormal tori by Maslov indices.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading
import Canon.KnotContact.Conormal
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Path

/-!
# The grading of the Legendrian algebra

`ST*ℝ³` is the 1-jet space of the sphere, and its Lagrangian projection to `T*S²` is the one along
the lines of the Reeb flow.  It takes the tangent planes of the lift of a knot to Lagrangian planes.
The tangent space of `T*S²` over a point of the sphere is the complexified tangent plane of the
sphere, in which the horizontal vectors are real and the vertical ones imaginary.

## Main definitions

* `KnotContact.lagrangianProjection`: the projection.
* `KnotContact.projectedPlane K x`: the tangent plane of the projected lift.
* `KnotContact.ReebChord.HasGrading c k`: the chord `c` has degree `k` in the Legendrian algebra.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The Lagrangian projection `(q, p) ↦ (p, q - ⟪q, p⟫ p)` of `ST*ℝ³` to `T*S²`.

See more: eens-knot-contact-homology p.9
Convention: a cotangent vector of the sphere is a vector of `ℝ³` normal to the point; off `ST*ℝ³` the formula is the same. -/
def lagrangianProjection (x : Phase) : Phase :=
  (x.2, x.1 - ⟪x.1, x.2⟫ • x.2)

/-- A tangent vector of `T*S²` over the point `p` of the sphere, as a vector of the complexified
tangent plane of the sphere: its horizontal part plus `i` times its vertical part. -/
def complexVector (p : Space) (v : Phase) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun j => ⟨v.1 j, (v.2 - ⟪v.2, p⟫ • p) j⟩

/-- The complexified tangent plane of the sphere at `p`. -/
def sphereTangent (p : Space) : Set (EuclideanSpace ℂ (Fin 3)) :=
  {ζ | ∑ j, (p j : ℂ) * ζ j = 0}

/-- The complex area form of the complexified tangent plane of the sphere at `p`, which is the
determinant with first column `p`. -/
def sphereVolume (p : Space) : EuclideanSpace ℂ (Fin 3) [⋀^Fin 2]→ₗ[ℂ] ℂ :=
  AlternatingMap.curryLeft (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.det
    (WithLp.toLp 2 fun j => (p j : ℂ))

/-- The tangent plane of the Lagrangian projection of the lift of the knot, at the point `x` of the
lift. -/
def projectedPlane (K : SpaceKnot) (x : Phase) : Submodule ℝ (EuclideanSpace ℂ (Fin 3)) :=
  Submodule.span ℝ ((fun v => complexVector x.2 (fderiv ℝ lagrangianProjection x v)) ''
    tangentConeAt ℝ (unitConormal K) x)

/-- The chord has degree `k` in the Legendrian algebra.  The tangent planes of the projected lift
along a path on the lift from the end of the chord to its start are closed to a loop by the positive
rotation of the last plane to the first one, and `k` is the Maslov index of this loop minus one.
Here `θ` lifts the squared phases of the planes along the path.

See more: eens-knot-contact-homology p.13
Convention: the two endpoint paths are one path, and the index does not depend on it; positive for the structure on `T*S²` that is compatible with the contact form, `i` times a horizontal vector being vertical. -/
def ReebChord.HasGrading {K : SpaceKnot} (c : ReebChord K) (k : ℤ) : Prop :=
  ∃ (γ : Path c.finish c.start) (θ : unitInterval → ℝ), Continuous θ ∧
    (∀ t, γ t ∈ unitConormal K ∧ EmbeddedKahler.HasSquaredPhase (sphereVolume (γ t).2)
      (projectedPlane K (γ t)) (Circle.exp (2 * Real.pi * θ t))) ∧
    EmbeddedKahler.HasMaslovDegree (sphereTangent c.start.2) 0 (projectedPlane K c.finish) (θ 0)
      (projectedPlane K c.start) (θ 1) (k + 1)

end KnotContact

end
