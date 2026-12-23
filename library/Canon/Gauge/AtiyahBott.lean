/-
The Atiyah–Bott symplectic form on the connections of the product `SU(2)`-bundle over a surface.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.InnerProductSpace.Continuous
import Canon.Gauge.Connection
import Canon.Manifold.Integral

/-!
# The Atiyah–Bott symplectic form

Let `Σ` be a closed oriented surface.  The group `SU(2)` is the group of quaternions of norm
one, and its Lie algebra is the space of quaternions with zero real part, spanned by `i`, `j`,
`k`.  A connection on the product principal `SU(2)`-bundle over `Σ` is a one-form on `Σ` with
values in this Lie algebra.  The Atiyah–Bott form pairs two connections `a` and `b`:
`ω (a, b) = ∫_Σ ⟨a ∧ b⟩`, where `⟨X, Y⟩ = (X, Y) / (2 π ^ 2)` and `(·, ·)` is the inner product
for which `i`, `j`, `k` are orthonormal.

## Main definitions

* `Gauge.atiyahBottForm o a b`: the number `ω (a, b)`, for the orientation `o` of the surface.
-/

open scoped Manifold ContDiff Quaternion

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The **Atiyah–Bott symplectic form** `ω (a, b) = ∫_Σ ⟨a ∧ b⟩` of two connections `a`, `b` on
the product principal `SU(2)`-bundle over an oriented surface `Σ`.  The group `SU(2)` is the
group of quaternions of norm one, so that a connection is a smooth one-form on `Σ` with values
in the quaternions with zero real part, the span of `i`, `j`, `k`.  The pairing is
`⟨X, Y⟩ = (X, Y) / (2 π ^ 2)`, where `(·, ·)` is the inner product of the quaternions, for which
`i`, `j`, `k` are orthonormal, and `⟨a ∧ b⟩` is the real two-form whose value on tangent
vectors `u`, `v` is `⟨a u, b v⟩ - ⟨a v, b u⟩`.

See more: marche-sqrt-minus-one p.7
See more: marche-sqrt-minus-one p.6; marche-sqrt-minus-one p.7
Convention: `SU(2)` is `unitary ℍ[ℝ]`, the quaternions of norm one. `M` is any oriented manifold: the value is zero unless its dimension is two, and it is the value of the formula of `Manifold.integral` when `⟨a ∧ b⟩` does not vanish outside a compact set. -/
def atiyahBottForm (o : Manifold.Orientation I M) (a b : Connection I M (unitary ℍ[ℝ])) : ℝ :=
  1 / (2 * Real.pi ^ 2) *
    Manifold.integral I o (Manifold.wedgeOne I (innerSL ℝ) a.toFun b.toFun)

end Gauge
