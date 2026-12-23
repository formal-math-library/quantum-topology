import Canon.Cluster.Scattering.Wall
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Data.Finsupp.Weight

/-!
# Scattering diagrams

Scattering diagrams in the sense of Gross, Hacking, Keel and Kontsevich, as sets of the walls
of `Canon.Cluster.Scattering.Wall`, with their support and their singular locus.

## Main definitions

* `Cluster.ScatteringDiagram`: a set of walls, finitely many of them non-trivial to each order.
* `Cluster.ScatteringDiagram.support`: the union of the supports of the walls.
* `Cluster.ScatteringDiagram.singularLocus`: the union of the joints.
-/

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- The wall function is not `1` modulo the terms of degree greater than `N`, where the
monomial `X ^ j` of the wall function has the degree `j * d(n₀)` and `d(n₀)` is the sum of the
entries of the normal `n₀`. -/
def Wall.NontrivialAt (W : Wall B k) (N : ℕ) : Prop :=
  ∃ j, 0 < j ∧ j * W.normal.degree ≤ N ∧ PowerSeries.coeff j W.series ≠ 0

/-- A scattering diagram for fixed data whose skew-symmetric form has the matrix `B`, over `k`:
a set of walls such that, for every degree `N`, only finitely many of them have a wall function
that is not `1` modulo the terms of degree greater than `N`.

See more: ghkk-canonical-bases-cluster p.20
Convention: the degree is that of the linear function `d(n) = ∑ j, n j` on `N`; every linear function that is positive on `N⁺` gives the same notion. -/
structure ScatteringDiagram (B : Matrix ι ex ℤ) (k : Type*) [CommRing k] where
  /-- The walls of the diagram. -/
  walls : Set (Wall B k)
  /-- Finitely many walls are non-trivial to each order. -/
  finite_nontrivialAt : ∀ N, {W | W ∈ walls ∧ W.NontrivialAt N}.Finite

namespace ScatteringDiagram

/-- The support of a scattering diagram: the union of the supports of its walls.

See more: ghkk-canonical-bases-cluster p.20 -/
def support (𝔇 : ScatteringDiagram B k) : Set (ι → ℝ) :=
  ⋃ W ∈ 𝔇.walls, W.support

/-- The singular locus of a scattering diagram: the union of the relative boundaries of its
walls and of the intersections of two walls that have codimension two.

See more: ghkk-canonical-bases-cluster p.20 -/
def singularLocus (𝔇 : ScatteringDiagram B k) : Set (ι → ℝ) :=
  (⋃ W ∈ 𝔇.walls, intrinsicFrontier ℝ W.support) ∪
    ⋃ W₁ ∈ 𝔇.walls, ⋃ W₂ ∈ 𝔇.walls,
      {x | x ∈ W₁.support ∩ W₂.support ∧
        Module.finrank ℝ (Submodule.span ℝ (W₁.support ∩ W₂.support)) + 2 = Fintype.card ι}

end ScatteringDiagram

end Cluster
