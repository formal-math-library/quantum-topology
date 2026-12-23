/-
The connection matrix and the curvature matrix of a connection relative to a local basis of
sections.
-/
import Canon.Geometry.Manifold.VectorBundle.ComplexConnection
import Canon.Manifold.DifferentialForm

/-!
# The curvature matrix of a connection

Let `ζ` be a smooth complex vector bundle over a smooth manifold `M` with a connection `∇`
(`ComplexVectorBundle.Connection`), and let `s_1, …, s_n` be sections of `ζ` which are smooth on
an open subset `U` of `M` and form a basis of the fibre of `ζ` at every point of `U`.  On `U` the
covariant derivatives of the `s_i` are combinations `∇ s_i = Σ_j ω_ij ⊗ s_j` with complex-valued
one-forms `ω_ij`, the entries of the connection matrix `ω`, and the curvature matrix is the
matrix `Ω = dω - ω ∧ ω` of complex-valued two-forms.

## Main definitions

* `ComplexVectorBundle.Connection.IsCurvatureMatrix cov U s ω Ω`: relative to the sections `s`,
  which form a basis over the open set `U`, the connection `cov` has the connection matrix `ω`
  and the curvature matrix `Ω` on `U`.
-/

open Bundle
open scoped Manifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle (⊤ : ℕ∞) F V I]

/-- The connection matrix and the curvature matrix of a connection `∇` on a smooth complex
vector bundle `ζ` over `M`, relative to a local basis of sections.  Let `U` be an open subset of
`M` and `s_i`, for `i` in a finite type `ι`, sections of `ζ`.  The statement
`cov.IsCurvatureMatrix U s ω Ω` says that

* the sections `s_i` are smooth on `U`, and at every point of `U` their values form a basis of
  the fibre of `ζ`;
* `ω = [ω_ij]` is the connection matrix on `U`: the complex-valued one-forms `ω_ij` satisfy
  `∇ s_i = Σ_j ω_ij ⊗ s_j` on `U` for every `i`, that is `∇_v s_i = Σ_j ω_ij(v) s_j` for every
  tangent vector `v` at a point of `U`;
* `Ω = [Ω_ij]` is the curvature matrix on `U`: the complex-valued two-forms `Ω_ij` are
  `Ω_ij = dω_ij - Σ_a ω_ia ∧ ω_aj` on `U`, in matrix notation `Ω = dω - ω ∧ ω`.

Here `d` is the exterior derivative of forms on `M` (`Manifold.extDeriv`) and `∧` is the wedge
product of complex-valued one-forms, `(α ∧ β)(v, w) = α(v) β(w) - α(w) β(v)`
(`Manifold.wedgeOne`).

See more: standard textbooks
Convention: the basis is indexed by a finite type `ι`; sections and forms are given at all points of `M`, and only their values on `U` matter; forms are families of alternating maps on the tangent spaces; the wedge product has no factorial factor. -/
def ComplexVectorBundle.Connection.IsCurvatureMatrix {ι : Type*} [Fintype ι]
    (cov : ComplexVectorBundle.Connection I F V) (U : TopologicalSpace.Opens M)
    (s : ι → (x : M) → V x)
    (ω : Matrix ι ι ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ))
    (Ω : Matrix ι ι ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)) : Prop :=
  (∀ i, CMDiff[(U : Set M)] (⊤ : ℕ∞) (T% (s i))) ∧
    (∀ x ∈ U, LinearIndependent ℂ (fun i => s i x) ∧
      Submodule.span ℂ (Set.range fun i => s i x) = ⊤) ∧
    (∀ i, ∀ x ∈ U, ∀ v : TangentSpace I x,
      cov.toCovariantDerivative (s i) x v = ∑ j, ω i j x ![v] • s j x) ∧
    ∀ i j, ∀ x ∈ U, Ω i j x = Manifold.extDeriv I (ω i j) x
      - ∑ a, Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ ℂ) (ω i a) (ω a j) x
