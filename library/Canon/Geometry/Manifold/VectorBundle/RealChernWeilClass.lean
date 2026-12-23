/-
The real Chern-Weil characteristic class of an invariant polynomial.
-/
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil
import Canon.Geometry.Manifold.VectorBundle.CurvatureTensor
import Canon.Manifold.DeRham
import Canon.Lemmas.Manifold.VectorBundle.EvenTwoForm
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-!
# Real Chern-Weil classes

Let `ξ` be a smooth real vector bundle of fibre dimension `n` over a smooth manifold `M`, with a
smooth connection `∇`, and let `P` be an invariant polynomial on the real `n × n` matrices.  The
curvature of `∇` is, at a point and in a basis of the fibre, a matrix `Ω` of real two-forms.  Its
entries commute in the exterior algebra of the cotangent space, so `P(Ω)` makes sense; it is a sum
of forms of even degree, the Chern-Weil form, whose components are closed.  Their de Rham classes
make up the Chern-Weil class of `P` in `H*(M; ℝ)`.

## Main definitions

* `ExteriorAlgebra.formComponent q`: helper, the alternating `q`-form given by the component of
  degree `q` of an element of the exterior algebra of a dual space.
* `CovariantDerivative.IsRealCurvatureTensor`: helper, the curvature tensor of a real connection.
* `CovariantDerivative.IsRealChernWeilForm`: helper, the Chern-Weil form of a real connection.
* `CovariantDerivative.IsRealChernWeilClass`: the Chern-Weil class of a real connection.
-/

open Bundle
open scoped Manifold ContDiff IsMulCommutative

set_option maxSynthPendingDepth 3

noncomputable section

/-- The component of degree `q` of an element of the exterior algebra of the dual of `T`, as an
alternating form: it takes a product `φ_1 ⋯ φ_q` of one-forms to `(v_1, …, v_q) ↦ det (φ_j v_i)`,
so `φ ψ` to `(v, w) ↦ φ v ψ w - φ w ψ v`, and vanishes on the products of another length. -/
def ExteriorAlgebra.formComponent {T : Type*} [AddCommGroup T] [Module ℝ T] (q : ℕ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ T) →ₗ[ℝ] T [⋀^Fin q]→ₗ[ℝ] ℝ :=
  ExteriorAlgebra.liftAlternating (Function.update 0 q
    (exteriorPower.alternatingMapLinearEquiv.symm.toLinearMap.compAlternatingMap
      (exteriorPower.alternatingMapToDual ℝ T q)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

namespace CovariantDerivative

/-- The two-form `K` with values in the real endomorphisms of the fibres is the curvature tensor
of the connection `∇` of a smooth bundle: on every open set, for fields `X`, `Y` and a section `s` smooth there,
`K (X, Y) s` is smooth and equals `∇_X ∇_Y s - ∇_Y ∇_X s - ∇_[X, Y] s`. -/
def IsRealCurvatureTensor [ContMDiffVectorBundle ∞ F V I] (cov : CovariantDerivative I F V)
    (K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[ℝ] V x)) : Prop :=
  ∀ (U : TopologicalSpace.Opens M) (X Y : (x : M) → TangentSpace I x) (s : (x : M) → V x),
    CMDiff[(U : Set M)] ∞ (T% X) → CMDiff[(U : Set M)] ∞ (T% Y) →
      CMDiff[(U : Set M)] ∞ (T% s) →
        CMDiff[(U : Set M)] ∞ (T% (fun x => K x ![X x, Y x] (s x))) ∧
          ∀ x ∈ U, K x ![X x, Y x] (s x) = cov.extDerivOneForm (cov s) X Y x

/-- The family `η`, one real form in each degree, is the Chern-Weil form `P(K)` of the smooth
connection `∇`: `P` is invariant, and with `K` the curvature tensor, in every basis `s` of a fibre
and every basis `e` of the tangent space, `η q` is the component of degree `q` of `P(Ω)`, where
`K (v, w) s_i = Σ_j Ω_ij (v, w) s_j` and `Ω_ij = ½ Σ_{a, b} Ω_ij (e_a, e_b) e^a e^b`. -/
def IsRealChernWeilForm [FiniteDimensional ℝ E] [ContMDiffVectorBundle ∞ F V I] {ι : Type*}
    [Fintype ι]
    (cov : CovariantDerivative I F V) (P : MvPolynomial (ι × ι) ℝ)
    (η : (q : ℕ) → (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ContMDiffCovariantDerivative cov ∞ ∧ Matrix.IsInvariantPolynomial P ∧
    (∀ x, Nonempty (Module.Basis ι ℝ (V x))) ∧
    ∃ K, cov.IsRealCurvatureTensor K ∧
      ∀ (q : ℕ) (x : M) (d : ℕ) (e : Module.Basis (Fin d) ℝ (TangentSpace I x))
        (s : Module.Basis ι ℝ (V x)),
        (η q x).toAlternatingMap = ExteriorAlgebra.formComponent q
          ((MvPolynomial.aeval (fun ij : ι × ι =>
            (2 : ℝ)⁻¹ • ∑ a, ∑ b, s.repr (K x ![e a, e b] (s ij.1)) ij.2 •
              (CliffordAlgebra.even.ι
                (0 : QuadraticForm ℝ (Module.Dual ℝ (TangentSpace I x)))).bilin
                (e.coord a) (e.coord b)) P :
            CliffordAlgebra.even (0 : QuadraticForm ℝ (Module.Dual ℝ (TangentSpace I x)))) :
            ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace I x)))

/-- The real Chern-Weil characteristic class `⟨P(K)⟩ ∈ H*(M; ℝ)` of an invariant polynomial `P`
on the real `n × n` matrices, for a connection `∇` on a smooth real vector bundle of fibre
dimension `n`, the rows and columns being indexed by a type `ι` with `n` elements.  The statement
`cov.IsRealChernWeilClass P c` says that the Chern-Weil form `P(K)`
(`CovariantDerivative.IsRealChernWeilForm`) has closed smooth components `η q`, and that `c q` is
the class of `η q` in the de Rham cohomology of each degree `q`.

Near a point a local basis of sections restricts to a basis of each fibre, and every basis of a
fibre occurs so; the value of `P(Ω)` at a point uses the values of the sections there alone.  The
class is determined by the polynomial and the connection.

See more: standard textbooks
Convention: `H*(M; ℝ)` is de Rham cohomology, one class in each degree; `φ ∧ ψ` is `(v, w) ↦ φ v ψ w - φ w ψ v`; the connection takes smooth sections to smooth one-forms; that `P(K)` is closed is asked, so there is a class only where it holds, and none unless `P` is invariant; `dim M` finite. -/
def IsRealChernWeilClass [FiniteDimensional ℝ E] [ContMDiffVectorBundle ∞ F V I] {ι : Type*}
    [Fintype ι]
    (cov : CovariantDerivative I F V) (P : MvPolynomial (ι × ι) ℝ)
    (c : (q : ℕ) → Manifold.deRhamCohomology I M q) : Prop :=
  ∃ η : (q : ℕ) → LinearMap.ker (Manifold.extDerivLinear I M q),
    cov.IsRealChernWeilForm P (fun q => (η q).1.1) ∧ ∀ q, c q = Submodule.Quotient.mk (η q)

end CovariantDerivative
