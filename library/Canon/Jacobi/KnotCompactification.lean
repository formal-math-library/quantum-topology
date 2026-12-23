/-
The compactified configuration space of a diagram on a knot.
-/
import Canon.Jacobi.KnotIntegral
import Canon.Knot.Stereographic

/-!
# The compactification of the configurations on a knot

Put `ℝ³` in `S³ ⊆ ℝ⁴` by the inverse stereographic projection and let the pole stand for one
further, fixed, point at infinity.  For every set of these points, their differences with the
barycentre, normalised to a unit vector, are a point of the blow-up of the corresponding diagonal.
The configurations are embedded by the points and all these unit vectors, and the closure is the
compactification of Fulton–MacPherson and Axelrod–Singer: it records how fast, and from which
directions, points run together, into one another on the knot, or off to infinity.

## Main definitions

* `Jacobi.knotTupleDomain γ`: the configurations of distinct points, the legs in any order.
* `Jacobi.knotGaussMap D γ h`: the direction of an edge.
* `Jacobi.knotBlowupMap γ`: the points and the blow-up coordinates of a configuration.
* `Jacobi.knotCompactification t s γ`: the closure of their values.
-/

open scoped Classical

noncomputable section

namespace Jacobi

variable {t s : ℕ}

/-- The restricted configuration space of `t` free points and `s` points on a knot, given as a
closed curve `γ` of period `2π`: parameters in `[0, 2π)` for the points on the knot, in any order,
and points of space for the free ones, all `s + t` points of space being distinct.

See more: poirier-configuration-space-integral p.4
See more: thurston-integral-expressions-vassiliev p.11
Convention: a point of the circle is its parameter in `[0, 2π)`; the curve is meant to be a knot, and any curve gives the same formula; no order of the points on the knot is prescribed, so for a diagram with a cyclic order `Jacobi.Diagram.knotConfigurationDomain` is an open part of it. -/
def knotTupleDomain (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Set ((Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :=
  {c | (∀ l, c.1 l ∈ Set.Ico 0 (2 * Real.pi)) ∧
    Function.Injective (Diagram.knotPosition γ c)}

/-- The Gauss map `φ_h` of the edge that starts at the half-edge `h` of a diagram: the unit vector
from the point of the vertex of `h` towards that of the other end.

See more: poirier-configuration-space-integral p.4
Convention: an edge and one of its two orientations are given by the half-edge at the tail; where the two ends have one point it is the zero vector. -/
def knotGaussMap (D : Diagram (Fin t) (Fin s)) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (h : (Fin t × Fin 3) ⊕ Fin s) (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖Diagram.knotPosition γ c (Diagram.vertexOf (D.pair h)) -
      Diagram.knotPosition γ c (Diagram.vertexOf h)‖⁻¹ •
    (Diagram.knotPosition γ c (Diagram.vertexOf (D.pair h)) -
      Diagram.knotPosition γ c (Diagram.vertexOf h))

/-- The blow-up coordinate of the points `p` at the set `A`: the differences with the barycentre
of `A`, scaled so that the sum of their squares is one, and zero outside `A`. -/
def diagonalDirection {ι : Type*} (A : Finset ι) (p : ι → EuclideanSpace ℝ (Fin 4)) :
    ι → EuclideanSpace ℝ (Fin 4) := fun i =>
  if i ∈ A then
    (Real.sqrt (∑ j ∈ A, ‖p j - (A.card : ℝ)⁻¹ • ∑ l ∈ A, p l‖ ^ 2))⁻¹ •
      (p i - (A.card : ℝ)⁻¹ • ∑ l ∈ A, p l)
  else 0

/-- The images in `S³ ⊆ ℝ⁴` of the vertices of a configuration, with the pole for `none`. -/
def spherePosition (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)
  | none => EuclideanSpace.single 3 1
  | some v => (Knot.stereoInv (Diagram.knotPosition γ c v) : EuclideanSpace ℝ (Fin 4))

/-- The map that embeds configurations into the product of the blow-ups of all diagonals: the
points of the vertices in `S³`, a further point being fixed at the pole, and for every set of
these points the unit vector of their differences with their barycentre.

See more: poirier-configuration-space-integral p.4
See more: thurston-integral-expressions-vassiliev p.11
See more: axelrod-singer-chern-simons-perturbation p.20
Convention: the manifold is `S³`, the unit sphere of `ℝ⁴`, with the further point `∞` its pole `(0, 0, 0, 1)`, `Knot.stereoInv`; a point off the small diagonal of a blow-up is recorded by its positions and the unit vector from their barycentre, which extends to the normal directions on the diagonal; a set with at most one point, or with equal points, gets the zero vector. -/
def knotBlowupMap (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    (Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)) ×
      (Finset (Option (Fin t ⊕ Fin s)) → Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)) :=
  (spherePosition γ c, fun A => diagonalDirection A (spherePosition γ c))

/-- The compactification of the restricted configuration space, of Fulton–MacPherson and
Axelrod–Singer type: its closure in the compactified configurations in `S³` of all the points and
`∞`, these being realised by the blow-up coordinates of all diagonals.

See more: poirier-configuration-space-integral p.4
See more: thurston-integral-expressions-vassiliev p.11
See more: axelrod-singer-chern-simons-perturbation p.20
Convention: a set, the compactified configurations in `S³` being a closure in the product of the blow-ups; all orders of the points on the knot are kept; that it is a manifold with corners is a theorem. -/
def knotCompactification (t s : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Set ((Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)) ×
      (Finset (Option (Fin t ⊕ Fin s)) → Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4))) :=
  closure (knotBlowupMap γ '' knotTupleDomain γ)

end Jacobi

end
