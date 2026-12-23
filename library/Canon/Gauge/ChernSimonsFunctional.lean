/-
The Chern–Simons functional of a connection on the trivial bundle, for an invariant form on the
Lie algebra.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Canon.Gauge.Connection
import Canon.Manifold.Integral

/-!
# The Chern–Simons functional for an invariant form on the Lie algebra

Let `M` be an oriented smooth manifold of dimension three, `G` a group of matrices and `A` a
connection on the trivial principal `G`-bundle over `M`, a one-form with values in the Lie
algebra of `G` (`Gauge.Connection`).  Let `Tr` be an invariant quadratic form on the Lie algebra,
given by its polarisation: a bilinear form `⟨X, Y⟩` on the matrices, such as the form
`trace (X Y)` or a multiple of it, which on the Lie algebra is symmetric and invariant under the
adjoint action of `G`.  The Chern–Simons functional of `A` is the real number

`CS(A) = 1 / (8 π²) ∫_M Tr (A ∧ dA + (2 / 3) A ∧ A ∧ A)`,

in which `Tr (A ∧ dA)` is the wedge product of `A` and `dA` combined with the form, and
`Tr (A ∧ A ∧ A)` is the wedge product, combined with the form, of `A` and of the two-form
`A ∧ A`, whose values are combined with the multiplication of matrices.

## Main definitions

* `Gauge.chernSimonsFunctional.IsInvariantForm G B`: the bilinear form `B` is symmetric and
  invariant under the adjoint action of `G` on the Lie algebra of `G`.
* `Gauge.chernSimonsFunctional.form B A`: the three-form `Tr (A ∧ dA + (2 / 3) A ∧ A ∧ A)`.
* `Gauge.chernSimonsFunctional B hB o A`: the Chern–Simons functional of the connection `A` for
  the invariant form `B` and the orientation `o`, a real number.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The bilinear form `B` on the algebra `𝔸` of matrices is an invariant form for the group `G`:
on the Lie algebra of `G` it is symmetric, `B (X, Y) = B (Y, X)`, and it is invariant under the
adjoint action of `G`, `B (g X g⁻¹, g Y g⁻¹) = B (X, Y)` for `X`, `Y` in the Lie algebra and
every `g` in `G` whose inverse `g⁻¹` lies in `G`.  So `X ↦ B (X, X)` is a quadratic form on the
Lie algebra that is invariant under the adjoint action, and `B` is its polarisation there. -/
def chernSimonsFunctional.IsInvariantForm (G : Submonoid 𝔸) (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ) : Prop :=
  (∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G, B X Y = B Y X) ∧
    ∀ g ∈ G, ∀ h ∈ G, g * h = 1 → h * g = 1 →
      ∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G, B (g * X * h) (g * Y * h) = B X Y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- The Chern–Simons three-form `Tr (A ∧ dA + (2 / 3) A ∧ A ∧ A)` of the connection `A` for the
bilinear form `B`, a differential form of degree three on `M` with real values: the sum of the
wedge product of `A` and `dA`, combined with `B`, and of `2 / 3` times the wedge product,
combined with `B`, of `A` and the two-form `A ∧ A`, in which the values of `A` are
multiplied. -/
def chernSimonsFunctional.form (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ) (A : Connection I M G) :
    (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ :=
  Manifold.wedgeOne I B A.toFun (Manifold.extDeriv I A.toFun) +
    (2 / 3 : ℝ) • Manifold.wedgeOne I B A.toFun
      (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸) A.toFun A.toFun)

/-- The Chern–Simons functional
`CS(A) = 1 / (8 π²) ∫_M Tr (A ∧ dA + (2 / 3) A ∧ A ∧ A)` of a connection `A` on the trivial
principal `G`-bundle over the oriented manifold `M`, a real number.  The group `G` of matrices
is given, as for `Gauge.Connection`, by a multiplicative submonoid of a real normed algebra `𝔸`,
the matrices.  The connection is a one-form with values in the Lie algebra of `G`, and `Tr` is
an invariant quadratic form on the Lie algebra, given by its polarisation: a bilinear form `B`
on `𝔸` which on the Lie algebra is symmetric and invariant under the adjoint action of `G`
(`Gauge.chernSimonsFunctional.IsInvariantForm`).  Here `Tr (A ∧ dA)` is the wedge product of
`A` and `dA` combined with `B`, and `Tr (A ∧ A ∧ A)` is the wedge product, combined with `B`, of
`A` and the two-form `A ∧ A`, in which the values of `A` are multiplied as matrices.  For
`B (X, Y) = trace (X Y)` this is the trace of the matrix of three-forms
`A ∧ dA + (2 / 3) A ∧ A ∧ A`.  The integral is taken for the orientation `o`.

See more: ohtsuki-problems-invariants p.99
See more: le-murakami-ohtsuki p.2
See more: ohtsuki-problems-invariants p.111; ohtsuki-problems-invariants p.99
Convention: `Tr` is given by its polarisation `B`, a bilinear form on `𝔸` that is symmetric and invariant under the adjoint action of `G` on the Lie algebra; `Tr (A ∧ A ∧ A)` is `B` on `A` and `A ∧ A`; `G` is any submonoid of `𝔸`; zero unless `dim M = 3`; off compact `M` the integral has its default. -/
def chernSimonsFunctional (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ)
    (_hB : chernSimonsFunctional.IsInvariantForm G B) (o : Manifold.Orientation I M)
    (A : Connection I M G) : ℝ :=
  1 / (8 * Real.pi ^ 2) * Manifold.integral I o (chernSimonsFunctional.form B A)

end Gauge
