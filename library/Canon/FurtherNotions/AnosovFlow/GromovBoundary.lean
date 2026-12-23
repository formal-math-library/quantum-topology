/-
The boundary at infinity of a group with a word metric.
-/
import Canon.FockGoncharov.HigherTeichmuller.Anosov
import Mathlib.Topology.Constructions

/-!
# The Gromov boundary of a group

In the word metric of a set of generators the distance of two elements `g` and `h` of a group is the
word length of `g⁻¹ h`.  A geodesic ray is a sequence of elements whose distances are those of their
indices.  The rays, up to bounded distance, are the points of the group at infinity.

## Main definitions

* `FurtherNotions.GeodesicRay S`: the geodesic rays in the word metric of `S`.
* `FurtherNotions.GromovBoundary S`: the boundary at infinity, a topological space with an action of the
  group.
-/

open FockGoncharov

namespace FurtherNotions

variable {G : Type*} [Group G]

/-- A **geodesic ray** of the group `G` in the word metric of `S`: a sequence of elements of which
those with the indices `i` and `i + j` have the distance `j`. -/
def GeodesicRay (S : Set G) : Type _ :=
  {r : ℕ → G // ∀ i j, wordLength S ((r i)⁻¹ * r (i + j)) = j}

/-- The topology of pointwise convergence on the geodesic rays, for the discrete topology of `G`. -/
instance instTopologicalSpaceGeodesicRay (S : Set G) : TopologicalSpace (GeodesicRay S) :=
  .induced Subtype.val (@Pi.topologicalSpace ℕ (fun _ => G) fun _ => ⊥)

/-- The action of the group on its geodesic rays by left translations. -/
instance instMulActionGeodesicRay (S : Set G) : MulAction G (GeodesicRay S) where
  smul g r := ⟨fun n => g * r.1 n, fun i j => by simpa [mul_assoc] using r.2 i j⟩
  one_smul r := Subtype.ext (funext fun n => one_mul (r.1 n))
  mul_smul g h r := Subtype.ext (funext fun n => mul_assoc g h (r.1 n))

/-- The **Gromov boundary** of the group `G` with the word metric of `S`: the geodesic rays of `G`,
two of which are the same point when they stay at a bounded distance from each other.

Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Kapovich–Benakli, Boundaries of hyperbolic groups, arXiv:math/0202286, Definitions 2.7 and
2.12; Guilbault, Ends, shapes, and boundaries in manifold topology and geometric group theory,
arXiv:1210.6741
Convention: this is the set of points, whose topology is the instance defined with it; a ray runs through elements of the group, the vertices of its Cayley graph, and starts at any of them; S is meant to be finite and to generate G, for otherwise elements of different cosets have distance 0. -/
def GromovBoundary (S : Set G) : Type _ :=
  Quot fun r r' : GeodesicRay S => ∃ C, ∀ n, wordLength S ((r.1 n)⁻¹ * r'.1 n) ≤ C

/-- The **topology of the Gromov boundary**: the quotient of the topology of pointwise convergence of
the geodesic rays, `G` being discrete.

Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Kapovich–Benakli, Boundaries of hyperbolic groups, arXiv:math/0202286, Definitions 2.7 and
2.12; Guilbault, Ends, shapes, and boundaries in manifold topology and geometric group theory,
arXiv:1210.6741
Convention: the rays may start at any element of the group. -/
instance instTopologicalSpaceGromovBoundary (S : Set G) : TopologicalSpace (GromovBoundary S) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The action of the group on its boundary by left translations. -/
instance instMulActionGromovBoundary (S : Set G) : MulAction G (GromovBoundary S) where
  smul g := Quot.map (g • ·) fun r r' ⟨C, h⟩ => ⟨C, fun n => by
    have : (g * r.1 n)⁻¹ * (g * r'.1 n) = (r.1 n)⁻¹ * r'.1 n := by group
    exact (congrArg (wordLength S) this).trans_le (h n)⟩
  one_smul x := by
    induction x using Quot.ind with
    | mk r => exact congrArg (Quot.mk _) (one_smul G r)
  mul_smul g h x := by
    induction x using Quot.ind with
    | mk r => exact congrArg (Quot.mk _) (mul_smul g h r)

end FurtherNotions
