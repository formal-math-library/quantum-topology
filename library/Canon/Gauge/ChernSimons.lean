/-
The Chern–Simons functional of a connection on the trivial bundle over a three-manifold.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Canon.Gauge.Connection
import Canon.Manifold.Integral

/-!
# The Chern–Simons functional

Let `M` be an oriented smooth manifold of dimension three and let `G` be a group of complex
`n × n` matrices, such as `SU(n)` or `SL(n, ℂ)`.  A connection `A` on the trivial principal
`G`-bundle over `M` is a matrix of one-forms (`Gauge.Connection`), and its Chern–Simons
functional is the complex number

`CS(A) = 1 / (8 π²) ∫_M trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`,

where the wedge products are combined with matrix multiplication.

## Main definitions

* `Gauge.chernSimons o A`: the Chern–Simons functional of the connection `A`, a complex number,
  which is real when `G` consists of unitary matrices.

## Implementation notes

Matrices carry the operator norm (`Matrix.Norms.L2Operator`), which makes them a real normed
algebra; any other norm would give the same smooth forms.

The trace depends on the matrices by which the group is given: the matrices `diag (g, g)`, for `g`
in `SU(2)`, have twice the functional of `SU(2)`.  The set of values on flat connections is formed
with the basic inner product of the Lie algebra instead, which depends on the group alone: see
`Gauge.flatChernSimonsValues`.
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
/-- The Chern–Simons three-form `trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` of the connection `A`, a
differential form of degree three on `M` with complex values.  The wedge products are combined
with matrix multiplication. -/
def chernSimons.form (A : Connection I M G) :
    (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℂ := fun x =>
  (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin n) ℝ ℂ)).compContinuousAlternatingMap
    ((Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
        (Manifold.extDeriv I A.toFun) +
      (2 / 3 : ℝ) • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        A.toFun
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
          A.toFun)) x)

/-- The Chern–Simons functional `CS(A) = 1 / (8 π²) ∫_M trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` of a
connection `A` on the trivial principal bundle over the oriented manifold `M`, whose structure
group `G` is a group of complex `n × n` matrices, for instance `SU(n)` or `SL(n, ℂ)`.  The
connection is a matrix of one-forms, the wedge products are combined with matrix multiplication,
and the integral is taken for the orientation `o`.  The value is a complex number; it is real
when `G` consists of unitary matrices.

See more: ohtsuki-problems-invariants p.99 ; freed-remarks-chern-simons p.5
Convention: the value is a complex number, as the source has it for `SL(2, ℂ)`; for a group of unitary matrices, as `SU(n)`, it is the real number of the source; it is zero when the dimension of `M` is not three; on a manifold that is not compact the integral is `Manifold.integral`, with its default. -/
def chernSimons (o : Manifold.Orientation I M) (A : Connection I M G) : ℂ :=
  1 / (8 * Real.pi ^ 2) * Manifold.integral I o (chernSimons.form A)

end Gauge
