/-
The Chern–Simons action of a connection on the trivial `SU(n)`-bundle over a three-manifold.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Canon.Gauge.Connection
import Canon.Manifold.Integral

/-!
# The Chern–Simons action of an `SU(n)`-connection

For a connection `A` on the trivial principal `SU(n)`-bundle over an oriented three-manifold `X`,
a matrix of one-forms with values in the trace-free skew-Hermitian matrices, the Chern–Simons
action is the real number

`S(A) = 1 / (8 π²) ∫_X trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`.

The functional `Gauge.chernSimons` is given by the same formula for an arbitrary group of complex
matrices, where its value is a complex number; for `SU(n)` the two agree.

## Main definitions

* `Gauge.chernSimonsAction.form A`: the real three-form
  `Re trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` on `X`.
* `Gauge.chernSimonsAction o A`: the Chern–Simons action of the `SU(n)`-connection `A`, a real
  number.

## Implementation notes

Matrices carry the operator norm (`Matrix.Norms.L2Operator`), which makes them a real normed
algebra; any other norm would give the same smooth forms.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- The real Chern–Simons three-form `Re trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` of a connection `A`
on the trivial `SU(n)`-bundle, a differential form of degree three on `M` with real values.  The
wedge products of the matrices of forms are combined with matrix multiplication, and the trace
of the resulting matrix of three-forms, which is real for `SU(n)`, is read as a real form. -/
def chernSimonsAction.form (A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)) :
    (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ := fun x =>
  (Complex.reCLM ∘L LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin n) ℝ ℂ)).compContinuousAlternatingMap
    ((Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
        (Manifold.extDeriv I A.toFun) +
      (2 / 3 : ℝ) • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        A.toFun
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
          A.toFun)) x)

/-- The Chern–Simons action (the classical Chern–Simons invariant)
`S(A) = 1 / (8 π²) ∫_X trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` of a connection `A` on the trivial
`SU(n)`-bundle over the oriented manifold `X`, a real number.  The connection is a matrix of
one-forms with values in the Lie algebra of `SU(n)`, the trace-free skew-Hermitian matrices; the
wedge products are combined with matrix multiplication, so that the integrand is a three-form
on `X`, and the integral is taken for the orientation `o`.

See more: freed-remarks-chern-simons p.5
See more: freed-remarks-chern-simons p.6
See more: freed-remarks-chern-simons p.5
Convention: the integrand is the real part of the trace, which is real for `SU(n)`; the value is zero when the dimension of `X` is not three, and on a manifold that is not compact the integral has the default of `Manifold.integral`; every `n ≥ 0` is allowed. -/
def chernSimonsAction (o : Manifold.Orientation I M)
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)) : ℝ :=
  1 / (8 * Real.pi ^ 2) * Manifold.integral I o (chernSimonsAction.form A)

end Gauge
