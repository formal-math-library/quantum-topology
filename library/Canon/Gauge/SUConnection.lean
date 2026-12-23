/-
Connections on the trivial principal bundle whose structure group is a special unitary group.
-/
import Canon.Gauge.Connection
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Connections on the trivial `SU(n)`-bundle

For the group `SU(n)` of unitary complex `n × n` matrices of determinant one, sitting in the
algebra of complex matrices, a connection on the trivial principal bundle `M × SU(n)` over a
manifold `M` is a smooth one-form on `M` whose values are skew-Hermitian matrices of trace zero.

## Main definitions

* `Gauge.IsSUConnection I M n η`: the matrix-valued one-form `η` on `M` is a connection on the
  trivial principal `SU(n)`-bundle over `M`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A one-form `η` on a manifold `M` with values in the complex `n × n` matrices is a connection
on the trivial principal `SU(n)`-bundle `M × SU(n)` over `M` when it is the form of a connection
in the sense of `Gauge.Connection` for the group `SU(n)` of unitary matrices of determinant one,
a subgroup of the invertible elements of the algebra of matrices: `η` is a smooth one-form with
values in the Lie algebra of `SU(n)`, the skew-Hermitian matrices of trace zero.  In other words
`η` is a matrix of complex-valued one-forms that is skew-Hermitian and has vanishing trace.

See more: freed-remarks-chern-simons p.5
See more: freed-remarks-chern-simons p.5
Convention: `M` is any smooth manifold and `n` any natural number, where the sources take a closed oriented three-manifold and `n ≥ 2`; the algebra of matrices carries the operator norm of Euclidean space, and smoothness of a form does not depend on the norm of this finite dimensional algebra. -/
def IsSUConnection (n : ℕ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ), A.toFun = η

end Gauge
