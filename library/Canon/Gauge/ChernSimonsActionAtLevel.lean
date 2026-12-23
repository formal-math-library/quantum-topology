/-
The Chern–Simons action at level `k` of a gauge field with values in a Lie algebra of matrices.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Canon.Gauge.Connection
import Canon.Manifold.Integral

/-!
# The Chern–Simons action at level `k`

Let `M` be an oriented smooth manifold of dimension three and let `G` be a group of complex
`n × n` matrices, with Lie algebra `𝔤`.  A gauge field is a smooth one-form `A` on `M` with
values in `𝔤` (`Gauge.Connection`), and the Chern–Simons action at the level `k` assigns to it
the number

`CS(A) = k / (4 π) ∫_M trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`,

where the products of forms are taken with the matrix multiplication of the coefficients.

## Main definitions

* `Gauge.chernSimonsActionAtLevel.form A`: the complex three-form
  `trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` on `M`.
* `Gauge.chernSimonsActionAtLevel o k A`: the Chern–Simons action at level `k` of the gauge
  field `A`.

## Implementation notes

The Lie algebra is that of a group of matrices, `Gauge.lieAlgebra G`: for `SU(n)` the
skew-Hermitian matrices of trace zero, for `SL(n, ℂ)` the matrices of trace zero.  Matrices
carry the operator norm (`Matrix.Norms.L2Operator`), which makes them a real normed algebra; any
other norm would give the same smooth forms.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- The three-form `trace (A dA + (2 / 3) A³)` of a gauge field `A`, a differential form of
degree three on `M` with complex values: `A dA` is `A ∧ dA` and `A³` is `A ∧ A ∧ A`, the
coefficients being multiplied as matrices. -/
def chernSimonsActionAtLevel.form (A : Connection I M G) :
    (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℂ := fun x =>
  (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin n) ℝ ℂ)).compContinuousAlternatingMap
    ((Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
        (Manifold.extDeriv I A.toFun) +
      (2 / 3 : ℝ) • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        A.toFun
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
          A.toFun)) x)

/-- The Chern–Simons action at level `k` of a gauge field `A` on the oriented manifold `M`,

`CS(A) = k / (4 π) ∫_M trace (A dA + (2 / 3) A³)`.

The gauge field is a one-form on `M` with values in the Lie algebra of the group `G` of complex
matrices; `A dA` stands for `A ∧ dA` and `A³` for `A ∧ A ∧ A`, with the coefficients multiplied
as matrices, `trace` is the matrix trace, and the integral is taken for the orientation `o`.

See more: alekseev-grosse-schomerus-i p.3
See more: alekseev-grosse-schomerus-i p.3
Convention: a group of complex matrices in its given representation, semisimple or not; values are complex, real for unitary matrices; the level is a natural number; zero at level zero and when `M` is not of dimension three; on a non-compact manifold the integral is `Manifold.integral`, with its default. -/
def chernSimonsActionAtLevel (o : Manifold.Orientation I M) (k : ℕ) (A : Connection I M G) : ℂ :=
  k / (4 * Real.pi) * Manifold.integral I o (chernSimonsActionAtLevel.form A)

end Gauge
