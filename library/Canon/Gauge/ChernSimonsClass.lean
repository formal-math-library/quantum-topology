/-
The Chern–Simons functional of an `SL(2, ℂ)`-connection, reduced modulo the integers.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Canon.Gauge.Connection
import Canon.Manifold.Integral

/-!
# The Chern–Simons class of an `SL(2, ℂ)`-connection

Let `M` be an oriented smooth manifold of dimension three.  An `SL(2, ℂ)`-connection on `M` is a
smooth one-form `A` on `M` with values in the complex `2 × 2` matrices of trace zero
(`Gauge.Connection`, for the group of matrices of determinant one).  The formula of the
Chern–Simons functional of a compact group gives the complex number

`CS(A) = 1 / (8 π²) ∫_M trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`,

and the value attached to `A` is the class of this number in `ℂ / ℤ`.

## Main definitions

* `Gauge.chernSimonsClass.form A`: the complex three-form
  `trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` on `M`.
* `Gauge.chernSimonsClass o A`: the class in `ℂ / ℤ` of the Chern–Simons functional of the
  `SL(2, ℂ)`-connection `A`.

## Implementation notes

The group `SL(2, ℂ)` is the submonoid `MonoidHom.mker Matrix.detMonoidHom` of the complex
`2 × 2` matrices, and `ℂ / ℤ` is `AddCircle (1 : ℂ)`.  Matrices carry the operator norm
(`Matrix.Norms.L2Operator`), which makes them a real normed algebra; any other norm would give
the same smooth forms.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- The complex Chern–Simons three-form `trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` of an
`SL(2, ℂ)`-connection `A`, a differential form of degree three on `M` with complex values.  The
wedge products of the matrices of forms are combined with matrix multiplication, and `trace` is
the trace of `2 × 2` matrices. -/
def chernSimonsClass.form
    (A : Connection I M
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))) :
    (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℂ := fun x =>
  (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin 2) ℝ ℂ)).compContinuousAlternatingMap
    ((Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) A.toFun
        (Manifold.extDeriv I A.toFun) +
      (2 / 3 : ℝ) • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
        A.toFun
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) A.toFun
          A.toFun)) x)

/-- The Chern–Simons class of an `SL(2, ℂ)`-connection `A` on the oriented manifold `M`: the
class in `ℂ / ℤ` of the complex number

`CS(A) = 1 / (8 π²) ∫_M trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`.

The connection is a one-form on `M` with values in the Lie algebra of `SL(2, ℂ)`, the complex
`2 × 2` matrices of trace zero; the wedge products are combined with matrix multiplication,
`trace` is the matrix trace, and the integral is taken for the orientation `o`.  The number
`CS(A)` changes under gauge transformations, and the class is what the source attaches to the
gauge equivalence class of `A`.

See more: ohtsuki-problems-invariants p.111
See more: ohtsuki-problems-invariants p.111
Convention: a function of the connection `A`; that gauge equivalent connections on a closed 3-manifold have the same class is the source's assertion, no part of the definition; zero when the dimension of `M` is not three; on a manifold that is not compact the integral is `Manifold.integral`, with its default. -/
def chernSimonsClass (o : Manifold.Orientation I M)
    (A : Connection I M
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))) :
    AddCircle (1 : ℂ) :=
  ((1 / (8 * Real.pi ^ 2) * Manifold.integral I o (chernSimonsClass.form A) : ℂ) :
    AddCircle (1 : ℂ))

end Gauge
