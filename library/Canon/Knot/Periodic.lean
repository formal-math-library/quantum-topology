/-
Periodic links in the 3-sphere.
-/
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Manifold.Orientation.Sphere
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Periodic links

A link in the 3-sphere is periodic when a cyclic group of diffeomorphisms of the sphere, with an
unknotted circle of fixed points away from the link, carries it to itself.

## Main definitions

* `Knot.Link.IsPeriodicSymmetry p L h`: `h` is a symmetry of period `p` of the set of points of
  `L`.
* `Knot.Link.IsPreservedBy L h`: `h` carries `L` to itself with its orientation.
* `Knot.Link.IsPeriodic p L`: the link `L` in `S³` has period `p`; its orientation is not read.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The rotation of `ℝ⁴` by the angle `θ` in the plane of the first two coordinates.  It carries
`S³` to itself and fixes the great circle in the plane of the last two coordinates. -/
noncomputable def fourTurnBy (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2, x 3]

namespace Link

variable {n : ℕ}

/-- The map `h` generates a symmetry of period `p` of the link `L` in `S³`: it is an orientation
preserving diffeomorphism of `S³` of order exactly `p`, the points fixed by it form an unknotted
circle, so that `h` is a rotation through a multiple of `2π / p` about this circle (in suitable
smooth coordinates on `S³` it is a rotation of the standard sphere; this clause follows from the
others, see `Checks.isPeriodicSymmetry_iff_fixedPoints`), this circle does not meet `L`, and the
set of points of `L` is invariant.  The orientation of `L` plays no part: a symmetry may exchange
components against their directions, and that it keeps them is the further condition
`Knot.Link.IsPreservedBy`.

See more: politarczyk-equivariant-jones-polynomials p.5
Convention: the action is given by a generator, a smooth orientation preserving map of exact order `p ≥ 1`; invariance is that of the point set; unknotted means isotopic to the round circle, either parametrized; the action is a rotation in some oriented coordinates, as on the source's p.2 (Smith conjecture). -/
def IsPeriodicSymmetry (p : ℕ) (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  0 < p ∧ (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h ∧
    (⇑h)^[p] = id ∧ (∀ k, 0 < k → k < p → (⇑h)^[k] ≠ id) ∧
    (∃ A : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      A.IsotopicB unknot.toSphere ∧ A.carrier = {x | h x = x}) ∧
    (∃ (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k : ℕ),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ ∧ k.Coprime p ∧
        ∀ x, (φ (h x) : EuclideanSpace ℝ (Fin 4)) =
          fourTurnBy (2 * Real.pi * k / p) (φ x)) ∧
    (∀ x ∈ L.carrier, h x ≠ x) ∧
    h '' L.carrier = L.carrier

/-- The diffeomorphism `h` carries the oriented link `L` to itself with its orientation: the image
of `L` is `L`, and where a point goes, the image of the tangent direction of `L` points forwards
along `L`.  The components may be permuted.

See more: standard textbooks
Convention: the orientation of a component is the direction of its parametrization; nothing is asked of the order of `h` or of its effect on the orientation of the ambient manifold. -/
def IsPreservedBy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (L : Link I M n) (h : M ≃ₘ⟮I, I⟯ M) : Prop :=
  h '' L.carrier = L.carrier ∧
    ∀ i t j s, h (L i t) = L j s → ∃ r : ℝ, 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ) I (fun u => h (L i u)) t (1 : ℝ) =
        r • mfderiv 𝓘(ℝ, ℝ) I (L j) s (1 : ℝ)

/-- The link `L` in `S³` has period `p`: some diffeomorphism of `S³` is a symmetry of period `p`
of it (`Knot.Link.IsPeriodicSymmetry`): it has order `p`, it is a rotation about an unknotted
circle of fixed points off `L`, and it leaves the set of points of `L` invariant.

See more: politarczyk-equivariant-jones-polynomials p.5
Convention: the action is given by a generator, a smooth orientation preserving map of exact order `p ≥ 1`; invariance is that of the point set; unknotted means isotopic to the round circle, either parametrized; the action is a rotation in some oriented coordinates, as on the source's p.2 (Smith conjecture). -/
def IsPeriodic (p : ℕ) (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Prop :=
  ∃ h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    L.IsPeriodicSymmetry p h

end Link

end Knot
