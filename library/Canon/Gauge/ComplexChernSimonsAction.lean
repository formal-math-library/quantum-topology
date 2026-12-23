/-
The Chern–Simons action for a complex gauge group, with its holomorphic and antiholomorphic terms.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Canon.Gauge.Connection
import Canon.Manifold.DifferentialForm
import Canon.Manifold.ChartFrame
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The Chern–Simons action for a complex gauge group

Let `M` be an oriented smooth manifold of dimension three, let `G_ℂ` be a complex group of
`n × n` matrices with a real form `G`, and let `T_a` be generators of the Lie algebra `𝔤` of `G`:
a real basis of `𝔤`, orthonormal up to sign for the matrix trace, hence a complex basis of the
Lie algebra `𝔤_ℂ` of `G_ℂ`.  A gauge connection is a one-form `A = ∑ A^a T_a` with values in
`𝔤_ℂ`, whose components `A^a` are complex one-forms, and its conjugate is
`Ā = ∑ conj (A^a) T_a`.  For complex numbers `k` and `s`, with the coupling constants
`t = k + i s` and `t̄ = k - i s`, the Chern–Simons action of `A` is

`I(A) = t / (8 π) ∫_M trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)
  + t̄ / (8 π) ∫_M trace (Ā ∧ dĀ + (2 / 3) Ā ∧ Ā ∧ Ā)`,

where the products of forms are taken with the matrix multiplication of the coefficients.

## Main definitions

* `Gauge.componentForm T A`: the one-form `∑ A^a T_a` with the components `A^a`.
* `Gauge.complexChernSimonsAction.form T A`: the complex three-form
  `trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` of the matrix-valued one-form `A = ∑ A^a T_a`.
* `Gauge.complexChernSimonsAction.Generators G_ℂ G ι`: the families of generators `T_a`,
  indexed by `ι`, of the Lie algebra of a real form `G` of the complex group `G_ℂ`.
* `Gauge.complexChernSimonsAction.integral o α`: the integral of an integrable form of top
  degree, with compact support or not.
* `Gauge.complexChernSimonsAction.ofFamily o T k s A`: the value of the formula for the action,
  written for any family `T` of matrices.
* `Gauge.complexChernSimonsAction o T k s A`: the Chern–Simons action of the gauge connection
  with the components `A^a` with respect to generators `T` of the Lie algebra of a real form.

## Implementation notes

The groups are multiplicative submonoids of the matrices, as for `Gauge.Connection`, and their
Lie algebras are the sets `Gauge.lieAlgebra`.  The formula for the action involves the generators
only; `Gauge.complexChernSimonsAction.ofFamily` is this formula, and computations are made with
it.  Matrices carry the operator norm (`Matrix.Norms.L2Operator`), which makes them a real normed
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
  {n : ℕ} {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
/-- The one-form `∑ A^a T_a` with values in a complex normed space `V`, such as the complex
matrices, whose components with respect to the vectors `T_a` are the complex one-forms `A^a`: on
a tangent vector `v` its value is `∑ A^a (v) • T_a`. -/
def componentForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (T : ι → V)
    (A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) :
    (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V := fun x =>
  ∑ a, ((ContinuousLinearMap.id ℝ ℂ).smulRight (T a)).compContinuousAlternatingMap (A a x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- The three-form `trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` of the one-form `A = ∑ A^a T_a` with
values in complex matrices, a differential form of degree three on `M` with complex values; the
coefficients of the wedge products are multiplied as matrices. -/
def complexChernSimonsAction.form (T : ι → Matrix (Fin n) (Fin n) ℂ)
    (A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) :
    (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℂ := fun x =>
  (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin n) ℝ ℂ)).compContinuousAlternatingMap
    ((Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        (componentForm T A) (Manifold.extDeriv I (componentForm T A)) +
      (2 / 3 : ℝ) • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        (componentForm T A)
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
          (componentForm T A) (componentForm T A))) x)

/-- The families of generators of the Lie algebra of a real form `G` of a complex group `G_ℂ`
of `n × n` matrices, indexed by `ι`.  Such a family `T` consists of matrices `T_a` with the
following properties: the group `G` is contained in `G_ℂ`; the `T_a` are a real basis of the Lie
algebra `𝔤` of `G`, that is, they are linearly independent over the real numbers and their real
span is `𝔤`; they are a complex basis of the Lie algebra `𝔤_ℂ` of `G_ℂ`, that is, they are
linearly independent over the complex numbers and their complex span is `𝔤_ℂ`, so that `𝔤` is a
real form of `𝔤_ℂ`; and they are orthonormal up to sign for the matrix trace: `trace (T_a T_a)`
is `1` or `-1` for every `a`, and `trace (T_a T_b) = 0` for `a ≠ b`.  The Lie algebra of a group
of matrices is the set `Gauge.lieAlgebra` of the matrices whose one-parameter group lies in the
group. -/
def complexChernSimonsAction.Generators (G_C G : Submonoid (Matrix (Fin n) (Fin n) ℂ))
    (ι : Type*) : Type _ :=
  {T : ι → Matrix (Fin n) (Fin n) ℂ //
    G ≤ G_C ∧
      (LinearIndependent ℝ T ∧
        (Submodule.span ℝ (Set.range T) : Set (Matrix (Fin n) (Fin n) ℂ)) = lieAlgebra G) ∧
      (LinearIndependent ℂ T ∧
        (Submodule.span ℂ (Set.range T) : Set (Matrix (Fin n) (Fin n) ℂ)) = lieAlgebra G_C) ∧
      (∀ a, (T a * T a).trace = 1 ∨ (T a * T a).trace = -1) ∧
      ∀ a b, a ≠ b → (T a * T b).trace = 0}

/-- The integral over `M`, for the orientation `o`, of a differential form of top degree which is
integrable, its support compact or not: the sum of the series, over the points `c` of `M`, of the
integrals in the preferred chart at `c` of the form weighted by the function of index `c` of the
partition of unity `Manifold.chartPartition`, with the frame of the chart and its sign for `o`.
Only countably many terms are nonzero.  For an integrable form the series converges and does not
depend on the partition of unity; it is zero for a form of another degree.  When the series
diverges its value is Mathlib's default zero. -/
def complexChernSimonsAction.integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (o : Manifold.Orientation I M) {k : ℕ} (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) :
    F :=
  if h : k = Module.finrank ℝ E then
    ∑' c : M, ∫ y in (extChartAt I c).target,
      ((Manifold.chartPartition I M).1 c ((extChartAt I c).symm y) *
          Manifold.frameSign (o.toFun ((extChartAt I c).symm y))
            (Manifold.chartFrame I c ((extChartAt I c).symm y))) •
        α ((extChartAt I c).symm y)
          (fun i => Manifold.chartFrame I c ((extChartAt I c).symm y) (Fin.cast h i))
      ∂(Module.finBasis ℝ E).addHaar
  else 0

/-- The formula for the Chern–Simons action for a complex gauge group, written for any finite
family `T` of complex matrices and any family `A` of complex one-forms: the number

`t / (8 π) ∫_M trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)
  + t̄ / (8 π) ∫_M trace (Ā ∧ dĀ + (2 / 3) Ā ∧ Ā ∧ Ā)`

for the one-forms `A = ∑ A^a T_a` and `Ā = ∑ conj (A^a) T_a` with values in the matrices and the
numbers `t = k + i s` and `t̄ = k - i s`; the integrals are taken for the orientation `o`. -/
def complexChernSimonsAction.ofFamily (o : Manifold.Orientation I M)
    (T : ι → Matrix (Fin n) (Fin n) ℂ) (k s : ℂ)
    (A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) : ℂ :=
  (k + Complex.I * s) / (8 * Real.pi) *
      complexChernSimonsAction.integral o (complexChernSimonsAction.form T A) +
    (k - Complex.I * s) / (8 * Real.pi) *
      complexChernSimonsAction.integral o (complexChernSimonsAction.form T fun a x =>
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (A a x))

/-- The **Chern–Simons action for a complex gauge group**,

`I(A) = t / (8 π) ∫_M trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)
  + t̄ / (8 π) ∫_M trace (Ā ∧ dĀ + (2 / 3) Ā ∧ Ā ∧ Ā)`,

of the gauge connection `A = ∑ A^a T_a` on the oriented manifold `M`, with the coupling constants
`t = k + i s` and `t̄ = k - i s` for complex numbers `k` and `s`.  Here `G_ℂ` is a complex group
of `n × n` matrices and `G` is a real form of it, with the Lie algebras `𝔤_ℂ` and `𝔤`, and the
matrices `T_a` are generators of `𝔤` (`Gauge.complexChernSimonsAction.Generators`): a real basis
of `𝔤` that is a complex basis of `𝔤_ℂ` and is orthonormal up to sign for the matrix trace,
`trace (T_a T_b) = ± δ_ab`.  The components `A^a` of the connection, a one-form with values in
`𝔤_ℂ`, are complex one-forms, and `Ā = ∑ conj (A^a) T_a` is the conjugate of `A`.  The
coefficients of the wedge products are multiplied as matrices, `trace` is the matrix trace, and
the integrals are taken for the orientation `o`.  The number `t̄` is the complex conjugate of `t`
only when `k` and `s` are real.

See more: gukov-a-polynomial p.2
Convention: the groups are submonoids of the complex matrices, closed or not, with `Gauge.lieAlgebra` as Lie algebra, which makes sense for each of them; the components need not be smooth, and `dA` is zero where `A` is not differentiable; `∫` is `Gauge.complexChernSimonsAction.integral`, the integral of integrable forms, which is `Manifold.integral` for compact supports; zero is its default for the others and for `dim M ≠ 3`. -/
def complexChernSimonsAction (o : Manifold.Orientation I M)
    {G_C G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (T : complexChernSimonsAction.Generators G_C G ι) (k s : ℂ)
    (A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) : ℂ :=
  complexChernSimonsAction.ofFamily o T.val k s A

end Gauge
