/-
The volume of a truncated hyperbolic tetrahedron and the hyperbolic 6-tuples.
-/
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron

/-!
# Volumes and angles of truncated tetrahedra

A truncated tetrahedron is given by the inward normals of its four faces and by its four vertices
outside the ball, in the projective model; its six dihedral angles
`UpperHalfSpace.TruncatedTetrahedron.angles` belong to the edges `e₀, …, e₅` cut out by the pairs
of faces `01, 02, 12, 23, 13, 03`.

## Main definitions

* `UpperHalfSpace.TruncatedTetrahedron.HasDihedralAngles`: the six dihedral angles are given.
* `UpperHalfSpace.TruncatedTetrahedron.volume`: the hyperbolic volume.
* `UpperHalfSpace.TruncatedTetrahedron.IsIsometric`: equal up to an isometry of hyperbolic space.
* `UpperHalfSpace.TruncatedTetrahedron.IsHyperideal`: all six edges meet hyperbolic space.
* `UpperHalfSpace.IsHyperbolicAngleTuple`: the 6-tuples of hyperbolic type, by inequalities.
* `UpperHalfSpace.IsHyperidealAngleTuple`: the truncated tetrahedron of a 6-tuple.
-/

noncomputable section

open Real

namespace UpperHalfSpace

namespace TruncatedTetrahedron

/-- The dihedral angle of the truncated tetrahedron at the edge `eᵢ` is `α i`.  Here `eᵢ` and
`eᵢ₊₃` are opposite and the edges of each of the triads `{0, 1, 2}`, `{0, 4, 5}`, `{1, 3, 5}`,
`{2, 3, 4}` meet at one vertex.

See more: costantino-6j-hyperbolic-volume p.4
Convention: the edges `e₀, …, e₅` are the intersections of the pairs of faces `01`, `02`, `12`, `23`, `13`, `03`; the angle is the interior one, and `0` where two faces are tangent at infinity. -/
def HasDihedralAngles (T : TruncatedTetrahedron) (α : Fin 6 → ℝ) : Prop := T.angles = α

/-- The hyperbolic volume of the truncated tetrahedron.

See more: costantino-6j-hyperbolic-volume p.2
Convention: the measure `dx dy dz / z³` of the upper half-space model, as a real number; it is finite for every truncated tetrahedron. -/
def volume (T : TruncatedTetrahedron) : ℝ := (hyperbolicMeasure T.toSet).toReal

/-- Two truncated tetrahedra differ by an isometry of hyperbolic space: a bijection of the space
that preserves the distance, whose hyperbolic cosine is the Minkowski pairing of the vectors of
two points, carries one onto the other.

See more: costantino-6j-hyperbolic-volume p.4
Convention: isometries reversing the orientation are allowed. -/
def IsIsometric (T T' : TruncatedTetrahedron) : Prop :=
  ∃ f : UpperHalfSpace ≃ UpperHalfSpace,
    (∀ p q, minkowskiPairing (toMinkowski (f p)) (toMinkowski (f q)) =
      minkowskiPairing (toMinkowski p) (toMinkowski q)) ∧ f '' T.toSet = T'.toSet

/-- The truncated tetrahedron comes from a hyperideal tetrahedron: each of the six edges has
points in hyperbolic space, so that no two faces are tangent at infinity.  The four vertices are
outside the closed ball in any case.

See more: costantino-6j-hyperbolic-volume p.2
See more: costantino-6j-hyperbolic-volume p.4
Convention: a hyperideal tetrahedron has its edges through the open ball; the limit case of an edge that touches the sphere, with dihedral angle `0`, is excluded. -/
def IsHyperideal (T : TruncatedTetrahedron) : Prop :=
  ∀ i j : Fin 4, i ≠ j → (T.edge i j).Nonempty

end TruncatedTetrahedron

/-- The conditions that hyperbolic type puts on three of the numbers: `R`-admissibility (each is
less than the sum of the other two), a sum strictly between `1` and `2`, and each sum of two less
the third below `1`. -/
def IsHyperbolicAngleTriple (a b c : ℝ) : Prop :=
  (c < a + b ∧ b < a + c ∧ a < b + c) ∧ (1 < a + b + c ∧ a + b + c < 2) ∧
    (a + b - c < 1 ∧ a + c - b < 1 ∧ b + c - a < 1)

/-- A 6-tuple `θ` of numbers in `[0, 1]` is of hyperbolic type if the four triples `(θ₀, θ₁, θ₂)`,
`(θ₀, θ₄, θ₅)`, `(θ₃, θ₁, θ₅)`, `(θ₃, θ₄, θ₂)` are `R`-admissible and for each of them, written
`(θᵢ, θⱼ, θₖ)`, one has `1 < θᵢ + θⱼ + θₖ < 2` and `0 < θᵢ + θⱼ - θₖ < 1`, also after permuting
the indices.  These are the `θ` for which a truncated tetrahedron has the dihedral angles
`|2π(θᵢ - 1/2)|`.

See more: costantino-6j-hyperbolic-volume p.8
See more: costantino-6j-hyperbolic-volume p.7
Convention: the third triple is `(θ₃, θ₁, θ₅)`, as in the page's admissible 6-tuples and its triangle `T₂`, rather than the `(θ₃, θ₂, θ₅)` that we read in the list in the definition; `θᵢ = 1/2` is allowed, the limit case of a tetrahedron with the angle `0`. -/
def IsHyperbolicAngleTuple (θ : Fin 6 → ℝ) : Prop :=
  (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) ∧
    IsHyperbolicAngleTriple (θ 0) (θ 1) (θ 2) ∧ IsHyperbolicAngleTriple (θ 0) (θ 4) (θ 5) ∧
    IsHyperbolicAngleTriple (θ 3) (θ 1) (θ 5) ∧ IsHyperbolicAngleTriple (θ 3) (θ 4) (θ 2)

/-- The truncated tetrahedron `T` is the tetrahedron `T(α)` that belongs to the 6-tuple `θ`: its
internal dihedral angle at each edge `eᵢ` is `αᵢ = |2π(θᵢ - 1/2)|`.

See more: costantino-6j-hyperbolic-volume p.2
Convention: `T(α)` is unique up to isometry, and every tetrahedron with these angles counts as one; the limit case `θᵢ = 1/2` of p.4 and Def. 3.2, two faces tangent at infinity with the angle `0`, is included; `θᵢ`, `1 - θᵢ` give one angle. -/
def IsHyperidealAngleTuple (θ : Fin 6 → ℝ) (T : TruncatedTetrahedron) : Prop :=
  T.HasDihedralAngles fun i => |2 * π * (θ i - 1 / 2)|

end UpperHalfSpace
