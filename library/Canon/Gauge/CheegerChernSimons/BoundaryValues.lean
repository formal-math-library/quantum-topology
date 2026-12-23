/-
Connections whose restriction to the boundary takes its values in a given set.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Gauge.Connection

/-!
# Boundary values of a connection

Let `A` be a connection on the trivial bundle over a manifold `M` with boundary, a one-form on `M`
with values in an algebra of matrices. Its restriction to the boundary is a one-form on `∂M`, and
boundary conditions ask that the values of this restriction lie in a given set, such as the Lie
algebra of a subgroup `H`; the part `∂M × H` of the bundle is then carried to itself by the
parallel transport of `A` along paths in the boundary.

## Main definitions

* `FurtherTheory.HasBoundaryValuesIn A S`: the restriction of `A` to the boundary takes its values
  in `S`.
* `FurtherTheory.strictlyUpperTriangular n`: the strictly upper triangular matrices, the Lie algebra
  of the group of upper unitriangular matrices.
-/

open scoped Manifold ContDiff

namespace FurtherTheory

variable {m : ℕ} [NeZero m] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace m) M] [IsManifold (𝓡∂ m) ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The restriction of the connection `A` to the boundary of `M` takes its values in the set `S`:
at each boundary point the form `A` maps the vectors tangent to the boundary into `S`.

See more: standard textbooks
Convention: a vector at a boundary point is tangent to the boundary when its coordinate `0` in the chart at the point vanishes. -/
def HasBoundaryValuesIn (A : Gauge.Connection (𝓡∂ m) M G) (S : Set 𝔸) : Prop :=
  ∀ x ∈ (𝓡∂ m).boundary M, ∀ v : EuclideanSpace ℝ (Fin m), v 0 = 0 → A x ![v] ∈ S

/-- The strictly upper triangular complex matrices of size `n`: all entries on and below the
diagonal vanish.

See more: standard textbooks -/
def strictlyUpperTriangular (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | ∀ i j : Fin n, j ≤ i → X i j = 0}

end FurtherTheory
