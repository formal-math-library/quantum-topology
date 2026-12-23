/-
The Chern–Simons invariant term of a spin connection and a vielbein on a three-manifold.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Canon.Gauge.Connection
import Canon.Manifold.Integral

/-!
# The Chern–Simons invariant term `I_CS`

Let `M` be an oriented smooth manifold of dimension three and let `G` be a group of complex
matrices with Lie algebra `𝔤`, a real form of a complex gauge group.  A connection one-form `A`
with values in the complexified Lie algebra is split as `A = w + i e`, where the spin connection
`w` and the vielbein `e` are one-forms on `M` with values in `𝔤`.  The Chern–Simons invariant
term of the pair is the real number

`I_CS(w, e) = 1 / (4 π) ∫_M trace (w ∧ dw - e ∧ de + (2 / 3) w ∧ w ∧ w - 2 w ∧ e ∧ e)`,

where the products of forms are taken with the matrix multiplication of the coefficients.

## Main definitions

* `Gauge.chernSimonsInvariantTerm.form w e`: the real three-form
  `Re trace (w ∧ dw - e ∧ de + (2 / 3) w ∧ w ∧ w - 2 w ∧ e ∧ e)` on `M`.
* `Gauge.chernSimonsInvariantTerm o w e`: the Chern–Simons invariant term of the pair.

## Implementation notes

A one-form with values in the Lie algebra of `G` is a `Gauge.Connection`; this is the type of
the spin connection and of the vielbein.  Matrices carry the operator norm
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
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- The real three-form `Re trace (w ∧ dw - e ∧ de + (2 / 3) w ∧ w ∧ w - 2 w ∧ e ∧ e)` of two
one-forms `w` and `e` with values in a Lie algebra of matrices.  The wedge products are
combined with matrix multiplication, and `w ∧ w ∧ w` and `w ∧ e ∧ e` are `w ∧ (w ∧ w)` and
`w ∧ (e ∧ e)`. -/
def chernSimonsInvariantTerm.form (w e : Connection I M G) :
    (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ := fun x =>
  (Complex.reCLM ∘L LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin n) ℝ ℂ)).compContinuousAlternatingMap
    ((Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) w.toFun
        (Manifold.extDeriv I w.toFun) -
      Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) e.toFun
        (Manifold.extDeriv I e.toFun) +
      (2 / 3 : ℝ) • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        w.toFun
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) w.toFun
          w.toFun) -
      (2 : ℝ) • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        w.toFun
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) e.toFun
          e.toFun)) x)

/-- The Chern–Simons invariant term of a spin connection `w` and a vielbein `e` on the oriented
manifold `M`, the real number

`I_CS(w, e) = 1 / (4 π) ∫_M trace (w ∧ dw - e ∧ de + (2 / 3) w ∧ w ∧ w - 2 w ∧ e ∧ e)`.

Both `w` and `e` are one-forms on `M` with values in the Lie algebra of the group `G` of
complex matrices, the real and the imaginary part of the connection form `w + i e`; the wedge
products are combined with matrix multiplication, `trace` is the matrix trace, and the integral
is taken for the orientation `o`.  There is no level in it.

See more: gukov-a-polynomial p.4
See more: gukov-a-polynomial p.4
Convention: the Lie algebra is that of a group of complex matrices in its given matrix representation; the integrand is the real part of the trace; the term is zero when the dimension of `M` is not three; on a manifold that is not compact the integral is `Manifold.integral`, with its default. -/
def chernSimonsInvariantTerm (o : Manifold.Orientation I M) (w e : Connection I M G) : ℝ :=
  1 / (4 * Real.pi) * Manifold.integral I o (chernSimonsInvariantTerm.form w e)

end Gauge
