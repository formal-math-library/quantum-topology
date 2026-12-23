/-
The Chern-Weil form of a connection and an invariant polynomial.
-/
import Canon.Geometry.Manifold.VectorBundle.CurvatureTensor
import Canon.Lemmas.Manifold.VectorBundle.EvenTwoForm

/-!
# The Chern-Weil form `P(K)`

Let `ζ` be a smooth complex vector bundle with fibres of dimension `n` over a smooth manifold
`M`, let `∇` be a connection on `ζ` with curvature tensor `K`, and let `P` be an invariant
polynomial on the complex `n × n` matrices.  In terms of a basis `s_1, …, s_n` of the fibre at a
point the curvature is a matrix `Ω = [Ω_ij]` of complex-valued two-forms, with
`K s_i = Σ_j Ω_ij ⊗ s_j`.  Exterior forms of even degree commute with each other, so the entries
of `Ω` can be put in place of the indeterminates of `P`.  The value `P(Ω)` is an exterior form of
mixed even degree, and it is the same for all bases, since `P` is invariant.  These forms at the
points of `M` make up the Chern-Weil form `P(K)`.

## Main definitions

* `ComplexVectorBundle.Connection.IsChernWeilForm cov P θ`: the family `θ` of exterior forms on
  the tangent spaces of `M` is the form `P(K)` of the connection `cov`.
-/

open Bundle
open scoped Manifold ContDiff IsMulCommutative

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- The Chern-Weil form `P(K)` of a connection `∇` on a smooth complex vector bundle `ζ` over a
smooth manifold `M`, for a polynomial `P` in the entries of a square matrix whose rows and
columns are indexed by the finite type `ι`.  A differential form on `M` is given as a family `θ`
of elements `θ x` of the exterior algebra over `ℂ` of the space of the real linear maps
`T_x M → ℂ`, the complex-valued one-forms at `x`.  The statement `cov.IsChernWeilForm P θ` says
that

* `P` is an invariant polynomial (`Matrix.IsInvariantPolynomial`);
* every fibre of `ζ` has a basis indexed by `ι`, so that the fibre dimension is the number of
  elements of `ι`;
* the connection has a curvature tensor `K` (`ComplexVectorBundle.Connection.IsCurvatureTensor`)
  and, at every point `x`, for every basis `s` of the fibre of `ζ` at `x` and every basis
  `e_1, …, e_d` of the tangent space at `x`, `θ x = P(Ω)`.  Here `Ω = [Ω_ij]` is the matrix of the
  two-forms at `x` with `K (v, w) s_i = Σ_j Ω_ij (v, w) s_j`.  With `e^p` the one-forms dual to
  the basis, the two-form `Ω_ij` is taken as the element `½ Σ_{p, q} Ω_ij (e_p, e_q) e^p e^q` of
  the even part of the exterior algebra, the sum being over all pairs of indices; the even part
  is a commutative algebra, and `P(Ω)` is the value of `P` at the entries of `Ω` in it.

A local basis of sections of `ζ` near `x` gives a basis of the fibre at `x`, and every basis of
the fibre comes from one; since `K` is a tensor, the matrix `Ω` at `x` is given by the values of
the sections at `x`.  The two-form `φ ∧ ψ`, with `(φ ∧ ψ)(v, w) = φ v ψ w - φ w ψ v`, is taken
as the product `φ ψ` of the one-forms.  The equation gives the value `θ x` at every point; on a
Hausdorff manifold, where the curvature tensor is unique, the form `θ` is unique.

See more: freed-remarks-chern-simons p.28
See more: freed-remarks-chern-simons p.29
Convention: a form is a family of elements `θ x` of the exterior algebras over `ℂ` of the one-forms `T_x M → ℂ`; a two-form `α` is `½ Σ_{p, q} α (e_p, e_q) e^p e^q`, so `φ ∧ ψ` is the product `φ ψ`; bases of the fibre at `x` stand for local bases of sections; `dim M` finite; no form unless `P` is invariant. -/
def ComplexVectorBundle.Connection.IsChernWeilForm [FiniteDimensional ℝ E] {ι : Type*}
    [Fintype ι] (cov : ComplexVectorBundle.Connection I F V) (P : MvPolynomial (ι × ι) ℂ)
    (θ : (x : M) → ExteriorAlgebra ℂ (TangentSpace I x →ₗ[ℝ] ℂ)) : Prop :=
  Matrix.IsInvariantPolynomial P ∧ (∀ x, Nonempty (Module.Basis ι ℂ (V x))) ∧
    ∃ K, cov.IsCurvatureTensor K ∧
      ∀ (x : M) (d : ℕ) (e : Module.Basis (Fin d) ℝ (TangentSpace I x))
        (s : Module.Basis ι ℂ (V x)),
        θ x = (MvPolynomial.aeval (fun ij : ι × ι =>
          (2 : ℂ)⁻¹ • ∑ p, ∑ q, s.repr (K x ![e p, e q] (s ij.1)) ij.2 •
            (CliffordAlgebra.even.ι 0).bilin (Complex.ofRealCLM.toLinearMap ∘ₗ e.coord p)
              (Complex.ofRealCLM.toLinearMap ∘ₗ e.coord q)) P :
            CliffordAlgebra.even (0 : QuadraticForm ℂ (TangentSpace I x →ₗ[ℝ] ℂ)))
