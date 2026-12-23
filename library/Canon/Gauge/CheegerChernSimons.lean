/-
The Cheeger–Chern–Simons value of a connection.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Gauge.CheegerChernSimons.BoundaryValues
import Canon.Gauge.ChernSimons

/-!
# The Cheeger–Chern–Simons value of a connection

For a flat connection `A` on the trivial `SL(n, ℂ)`-bundle over an oriented three-manifold the
Cheeger–Chern–Simons value is the class of `(1/2) ∫ trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` in
`ℂ / 4π²ℤ`. A boundary-unipotent representation of a compact connected manifold with boundary is
the holonomy of flat connections whose restriction to the boundary has strictly upper triangular
values, so that the trivialisation reduces the bundle over the boundary to an `N`-bundle, `N` the
group of upper unitriangular matrices; the value of these connections is the invariant of the
representation, `i` times its complex volume.

## Main definitions

* `Gauge.cheegerChernSimons o A`: the value of a connection.
* `Gauge.Connection.IsUnipotentOnBoundary A`: the trivialisation reduces the `SL(n, ℂ)`-bundle
  with the connection `A` over the boundary to an `N`-bundle.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The Cheeger–Chern–Simons value of the connection `A` for the orientation `o`: the class in
`ℂ / 4π²ℤ` of `(1/2) ∫_M trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`, which is `4π²` times the
Chern–Simons functional.

See more: gtz-complex-volume-sl p.3 ; gtz-complex-volume-sl p.10
Convention: the formula is meant for flat connections on compact three-manifolds and is written for every connection; outside dimension three it is zero, and without compactness the integral is `Manifold.integral`, with its default. -/
def cheegerChernSimons (o : Manifold.Orientation I M) (A : Connection I M G) :
    ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2) :=
  QuotientAddGroup.mk (4 * (π : ℂ) ^ 2 * chernSimons o A)

section Boundary

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {n : ℕ}

/-- For a connection `A` on the trivial bundle `E = M × SL(n, ℂ)`, with `N` the group of upper
unitriangular matrices: the part `∂M × N` is a reduction of `E` restricted to `∂M` to an
`N`-bundle that `A` preserves. This is the condition that the boundary values of `A` lie in the Lie
algebra of `N`, the strictly upper triangular matrices; it says that the parallel transports along
paths in the boundary lie in `N`. It is a property of a bundle with connection and not of a
representation; for the latter see `FundamentalGroup.IsUnipotentOn`.

See more: gtz-complex-volume-sl p.16 ; gtz-complex-volume-sl p.6
Convention: reductions of the bundle over the boundary to an `H`-bundle are taken for `H = N` and read in the trivialisation, and `A` need not be flat. -/
def Connection.IsUnipotentOnBoundary
    (A : Connection (𝓡∂ 3) M
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) ℂ →* ℂ))) : Prop :=
  FurtherTheory.HasBoundaryValuesIn A (FurtherTheory.strictlyUpperTriangular n)

end Boundary

end Gauge

end
