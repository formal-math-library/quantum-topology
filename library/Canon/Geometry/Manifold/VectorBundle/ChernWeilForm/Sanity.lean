/-
Tests for the Chern-Weil form of a connection.
-/
import Canon.Geometry.Manifold.VectorBundle.ChernWeilForm
import Canon.Lemmas.Manifold.VectorBundle.ChernWeilForm
import Canon.Lemmas.Manifold.VectorBundle.CurvatureMatrix

/-!
# Tests for the Chern-Weil form `P(K)`

General facts, for a connection on a smooth complex vector bundle over a finite-dimensional
manifold:

* a Chern-Weil form asks for an invariant polynomial, for fibres of the dimension of the matrices
  and for a curvature tensor;
* the value `P(Ω)` is the same for all bases of the tangent space and of the fibre, with any
  finite index types, and the form lies in the even part of the exterior algebra;
* on a Hausdorff manifold the form is unique, and it exists as soon as the connection has a
  curvature tensor and the polynomial is invariant;
* the assignment `P ↦ P(K)` takes constants to constants, sums to sums and products to products;
* over a vector space, in a local basis of sections with curvature matrix `Ω = dA - A ∧ A`, the
  form is the value of `P` at the entries of `Ω`.

Examples:

* the trivial connection on a product bundle has the constant forms `P(0)`;
* on the trivial line bundle over the plane the connection `d + γ x dy`, with curvature
  `γ dx ∧ dy`, has the forms `P(γ dx dy)`: `γ dx dy` for `P = X`, zero for `P = X²`, and
  `1 + γ dx dy`, of mixed degree, for `P = 1 + X`; for `γ = i` the form of `X` is neither zero nor
  `-i dx dy`;
* in higher rank, on the product bundle `ℝ² × ℂⁿ` the connection `d + x A dy` of a matrix `A`,
  with curvature `A dx ∧ dy`, has the form `tr(A) dx dy` for the trace; for the two by two matrix
  with the rows `(1, 2)`, `(3, 4)` this is `5 dx dy` and not `4 dx dy`, and the form of the
  determinant, of degree four, is zero;
* the polynomial `X₀₁` on the two by two matrices, which is not invariant, has no form.
-/

namespace ComplexVectorBundle.Connection

open Bundle Bundle.Trivial
open scoped Manifold ContDiff IsMulCommutative

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {ι : Type*} [Fintype ι] {cov : ComplexVectorBundle.Connection I F V}
  {P Q : MvPolynomial (ι × ι) ℂ}
  {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[ℂ] V x)}
  {θ θ' : (x : M) → ExteriorAlgebra ℂ (TangentSpace I x →ₗ[ℝ] ℂ)}

/-- **Only invariant polynomials have a Chern-Weil form.** -/
theorem isInvariantPolynomial_of_isChernWeilForm (h : cov.IsChernWeilForm P θ) :
    Matrix.IsInvariantPolynomial P :=
  h.1

/-- **The fibre dimension is the size of the matrices.**  When a polynomial in the entries of
the matrices indexed by `ι` has a Chern-Weil form, every fibre of the bundle has dimension the
number of elements of `ι`. -/
theorem finrank_eq_card_of_isChernWeilForm (h : cov.IsChernWeilForm P θ) (x : M) :
    Module.finrank ℂ (V x) = Fintype.card ι := by
  obtain ⟨s⟩ := h.2.1 x
  exact Module.finrank_eq_card_basis s

/-- A connection with a Chern-Weil form has a curvature tensor. -/
theorem IsChernWeilForm.exists_isCurvatureTensor (h : cov.IsChernWeilForm P θ) :
    ∃ K, cov.IsCurvatureTensor K := by
  obtain ⟨-, -, K, hK, -⟩ := h
  exact ⟨K, hK⟩

/-- **The form does not depend on the bases.**  On a Hausdorff manifold, let `K` be the
curvature tensor of the connection.  At every point, the Chern-Weil form is the value of `P` at
the curvature matrix in any basis of the tangent space and any basis of the fibre, whatever
finite type indexes the basis of the tangent space; the entries of the matrix are the elements
of the coefficient two-forms `Ω_ij`, with `K (v, w) s_i = Σ_j Ω_ij (v, w) s_j`. -/
theorem IsChernWeilForm.apply_eq [T2Space M] (h : cov.IsChernWeilForm P θ)
    (hK : cov.IsCurvatureTensor K) {κ : Type*} [Fintype κ] (x : M)
    (e : Module.Basis κ ℝ (TangentSpace I x)) (s : Module.Basis ι ℂ (V x)) :
    θ x = (MvPolynomial.aeval (fun ij : ι × ι =>
      e.evenOfTwoForm fun v w => s.repr (K x ![v, w] (s ij.1)) ij.2) P :
        CliffordAlgebra.even (0 : QuadraticForm ℂ (TangentSpace I x →ₗ[ℝ] ℂ))) := by
  obtain ⟨hP, -, K', hK', h⟩ := h
  obtain rfl := hK.unique hK'
  rw [h x _ (tangentFinBasis I x) s]
  exact congrArg Subtype.val
    (hP.aeval_evenOfTwoForm_alternating_eq (K x) e (tangentFinBasis I x) s s)

/-- **The form is even.**  The values of a Chern-Weil form lie in the even part of the exterior
algebra. -/
theorem IsChernWeilForm.mem_even (h : cov.IsChernWeilForm P θ) (x : M) :
    θ x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (TangentSpace I x →ₗ[ℝ] ℂ)) := by
  obtain ⟨-, hV, K, -, h⟩ := h
  obtain ⟨s⟩ := hV x
  rw [h x _ (tangentFinBasis I x) s]
  exact Subtype.property _

/-- **Uniqueness.**  On a Hausdorff manifold a connection has at most one Chern-Weil form for a
given polynomial. -/
theorem IsChernWeilForm.eq [T2Space M] (h : cov.IsChernWeilForm P θ)
    (h' : cov.IsChernWeilForm P θ') : θ = θ' :=
  h.unique h'

/-- **Existence.**  When the connection has a curvature tensor and every fibre has a basis
indexed by `ι`, every invariant polynomial has a Chern-Weil form: the values of `P` on the
curvature matrices in the various bases agree. -/
theorem exists_isChernWeilForm_of_isCurvatureTensor (hK : cov.IsCurvatureTensor K)
    (hP : Matrix.IsInvariantPolynomial P) (hV : ∀ x, Nonempty (Module.Basis ι ℂ (V x))) :
    ∃ θ, cov.IsChernWeilForm P θ :=
  hK.exists_isChernWeilForm hP hV

/-- **Constants.**  The Chern-Weil form of the constant polynomial `a` is the constant `a`, a
form of degree zero. -/
theorem IsCurvatureTensor.isChernWeilForm_C (hK : cov.IsCurvatureTensor K)
    (hV : ∀ x, Nonempty (Module.Basis ι ℂ (V x))) (a : ℂ) :
    cov.IsChernWeilForm (MvPolynomial.C a : MvPolynomial (ι × ι) ℂ)
      fun x => algebraMap ℂ (ExteriorAlgebra ℂ (TangentSpace I x →ₗ[ℝ] ℂ)) a := by
  refine ⟨fun X Y => by simp, hV, K, hK, fun x d e s => ?_⟩
  rw [MvPolynomial.aeval_C]
  rfl

/-- **Sums.**  On a Hausdorff manifold, `(P + Q)(K) = P(K) + Q(K)`. -/
theorem IsChernWeilForm.add [T2Space M] (h : cov.IsChernWeilForm P θ)
    (h' : cov.IsChernWeilForm Q θ') : cov.IsChernWeilForm (P + Q) fun x => θ x + θ' x := by
  obtain ⟨hP, hV, K, hK, h⟩ := h
  obtain ⟨hQ, -, K', hK', h'⟩ := h'
  obtain rfl := hK.unique hK'
  refine ⟨fun X Y => by rw [map_add, map_add, hP X Y, hQ X Y], hV, K, hK, fun x d e s => ?_⟩
  change θ x + θ' x = _
  rw [h x d e s, h' x d e s, map_add]
  rfl

/-- **Products.**  On a Hausdorff manifold, `(P Q)(K) = P(K) Q(K)`, the product in the exterior
algebra. -/
theorem IsChernWeilForm.mul [T2Space M] (h : cov.IsChernWeilForm P θ)
    (h' : cov.IsChernWeilForm Q θ') : cov.IsChernWeilForm (P * Q) fun x => θ x * θ' x := by
  obtain ⟨hP, hV, K, hK, h⟩ := h
  obtain ⟨hQ, -, K', hK', h'⟩ := h'
  obtain rfl := hK.unique hK'
  refine ⟨fun X Y => by rw [map_mul, map_mul, hP X Y, hQ X Y], hV, K, hK, fun x d e s => ?_⟩
  change θ x * θ' x = _
  rw [h x d e s, h' x d e s, map_mul]
  rfl

end General

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : E → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {ι : Type*} [Fintype ι] {cov : ComplexVectorBundle.Connection 𝓘(ℝ, E) F V}
  {P : MvPolynomial (ι × ι) ℂ}
  {θ : (x : E) → ExteriorAlgebra ℂ (TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℂ)}
  {U : TopologicalSpace.Opens E} {s : ι → (x : E) → V x}
  {A : Matrix ι ι ((x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ)}
  {Ω : Matrix ι ι ((x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℂ)}

/-- **The form in a local basis of sections.**  Over a finite-dimensional vector space, let
`s_1, …, s_n` be a local basis of sections over the open set `U`, with the curvature matrix
`Ω = dA - A ∧ A` of two-forms (`ComplexVectorBundle.Connection.IsCurvatureMatrix`).  At the
points of `U` the Chern-Weil form is the value of `P` at the entries of `Ω`, each two-form taken
as an element of the exterior algebra, in any basis of the tangent space. -/
theorem IsChernWeilForm.apply_eq_of_isCurvatureMatrix (h : cov.IsChernWeilForm P θ)
    (hΩ : cov.IsCurvatureMatrix U s A Ω) {x : E} (hx : x ∈ U) {κ : Type*} [Fintype κ]
    (e : Module.Basis κ ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    θ x = (MvPolynomial.aeval (fun ij : ι × ι =>
      e.evenOfTwoForm fun v w => Ω ij.1 ij.2 x ![v, w]) P :
        CliffordAlgebra.even (0 : QuadraticForm ℂ (TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℂ))) := by
  classical
  obtain ⟨K, hK⟩ := h.exists_isCurvatureTensor
  have hb := hΩ.2.1 x hx
  have hrepr : ∀ (i j : ι) (v w : TangentSpace 𝓘(ℝ, E) x),
      (Module.Basis.mk hb.1 hb.2.ge).repr (K x ![v, w] (Module.Basis.mk hb.1 hb.2.ge i)) j =
        Ω i j x ![v, w] := by
    intro i j v w
    rw [Module.Basis.mk_apply, hK.apply_eq_sum hΩ hx i v w]
    have h1 : ∑ j, Ω i j x ![v, w] • s j x =
        ∑ j, Ω i j x ![v, w] • Module.Basis.mk hb.1 hb.2.ge j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Module.Basis.mk_apply]
    rw [h1, Module.Basis.repr_sum_self]
  rw [h.apply_eq hK x e (Module.Basis.mk hb.1 hb.2.ge)]
  simp only [hrepr]

end Frame

section Examples

/-- **The trivial connection.**  On a product bundle over a finite-dimensional normed space, with
a fibre which has a basis indexed by `ι`, the trivial connection `d` has the Chern-Weil form
`P(0)`, the constant term of `P`, for every invariant polynomial `P`, and no other. -/
theorem isChernWeilForm_trivialConnection_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {ι : Type*} [Fintype ι] (s₀ : Module.Basis ι ℂ F)
    (P : MvPolynomial (ι × ι) ℂ)
    (θ : (x : E) → ExteriorAlgebra ℂ (TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℂ)) :
    (productConnection (fun _ : E => (0 : E →L[ℝ] F →L[ℝ] F)) (fun _ _ _ _ => by simp)
      contDiff_const).IsChernWeilForm P θ ↔
      Matrix.IsInvariantPolynomial P ∧
        ∀ x, θ x = algebraMap ℂ _ (MvPolynomial.constantCoeff P) :=
  isChernWeilForm_productConnection_zero_iff s₀ P θ

/-- **The curvature form of a line bundle.**  On the trivial line bundle over the plane, the
connection `d + γ x dy` has the curvature `γ dx ∧ dy`, and the Chern-Weil form of the polynomial
`X` is `γ dx dy`, the multiple of the product of the one-forms `dx` and `dy` in the exterior
algebra. -/
theorem isChernWeilForm_planeConnection_X (γ : ℂ) :
    (planeConnection 0 0 (γ • ContinuousLinearMap.id ℂ ℂ)).IsChernWeilForm
      (MvPolynomial.X ((), ()) : MvPolynomial (Unit × Unit) ℂ)
      fun _ => γ • (ExteriorAlgebra.ι ℂ planeDx * ExteriorAlgebra.ι ℂ planeDy) := by
  refine (isChernWeilForm_planeConnection_iff γ _ _).2 fun p => ?_
  rw [MvPolynomial.aeval_X]
  rfl

/-- The product `dx dy` in the exterior algebra of the one-forms on the plane is not zero. -/
theorem ι_planeDx_mul_ι_planeDy_ne_zero :
    ExteriorAlgebra.ι ℂ planeDx * ExteriorAlgebra.ι ℂ planeDy ≠ 0 :=
  planeArea_coe_ne_zero

/-- **Top degree.**  Over the plane the Chern-Weil form of `X²` for the connection `d + γ x dy`
is zero: it has degree four. -/
theorem isChernWeilForm_planeConnection_X_sq (γ : ℂ) :
    (planeConnection 0 0 (γ • ContinuousLinearMap.id ℂ ℂ)).IsChernWeilForm
      (MvPolynomial.X ((), ()) ^ 2 : MvPolynomial (Unit × Unit) ℂ) fun _ => 0 := by
  refine (isChernWeilForm_planeConnection_iff γ _ _).2 fun p => ?_
  rw [map_pow, MvPolynomial.aeval_X, pow_two, smul_mul_smul_comm, planeArea_mul_self, smul_zero]
  rfl

/-- **A form of mixed degree.**  The Chern-Weil form of `1 + X` for the connection `d + γ x dy`
is `1 + γ dx dy`. -/
theorem isChernWeilForm_planeConnection_one_add_X (γ : ℂ) :
    (planeConnection 0 0 (γ • ContinuousLinearMap.id ℂ ℂ)).IsChernWeilForm
      (1 + MvPolynomial.X ((), ()) : MvPolynomial (Unit × Unit) ℂ)
      fun _ => (1 + γ • (ExteriorAlgebra.ι ℂ planeDx * ExteriorAlgebra.ι ℂ planeDy) :
        ExteriorAlgebra ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ)) := by
  refine (isChernWeilForm_planeConnection_iff γ _ _).2 fun p => ?_
  rw [map_add, map_one, MvPolynomial.aeval_X]
  rfl

/-- **Something that is not the Chern-Weil form**: the connection `d + i x dy` is not flat, and
the zero form is not its Chern-Weil form for the polynomial `X`. -/
theorem not_isChernWeilForm_planeConnection_I_zero :
    ¬ (planeConnection 0 0 (Complex.I • ContinuousLinearMap.id ℂ ℂ)).IsChernWeilForm
      (MvPolynomial.X ((), ()) : MvPolynomial (Unit × Unit) ℂ) fun _ => 0 := by
  intro h
  have h1 := congrFun (h.unique (isChernWeilForm_planeConnection_X Complex.I)) (0, 0)
  rcases smul_eq_zero.1 h1.symm with h2 | h2
  · exact Complex.I_ne_zero h2
  · exact ι_planeDx_mul_ι_planeDy_ne_zero h2

/-- **The sign matters**: the form `-i dx dy` is not the Chern-Weil form of `X` for the
connection `d + i x dy`. -/
theorem not_isChernWeilForm_planeConnection_I_neg :
    ¬ (planeConnection 0 0 (Complex.I • ContinuousLinearMap.id ℂ ℂ)).IsChernWeilForm
      (MvPolynomial.X ((), ()) : MvPolynomial (Unit × Unit) ℂ)
      fun _ => -(Complex.I • (ExteriorAlgebra.ι ℂ planeDx * ExteriorAlgebra.ι ℂ planeDy)) := by
  intro h
  have h1 := congrFun (h.unique (isChernWeilForm_planeConnection_X Complex.I)) (0, 0)
  have h2 : (2 : ℂ) • (Complex.I • (ExteriorAlgebra.ι ℂ planeDx * ExteriorAlgebra.ι ℂ planeDy)) =
      0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact two_ne_zero h3
  · rcases smul_eq_zero.1 h3 with h4 | h4
    · exact Complex.I_ne_zero h4
    · exact ι_planeDx_mul_ι_planeDy_ne_zero h4

/-- **Higher rank: the trace of the curvature.**  On the product bundle `ℝ² × ℂⁿ` the connection
`d + x A dy` of a complex matrix `A` has the curvature `A dx ∧ dy`, and the Chern-Weil form of the
trace `∑ i, X_ii` is `tr(A) dx dy`. -/
theorem isChernWeilForm_planeConnection_trace {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    (planeConnection 0 0 (LinearMap.toContinuousLinearMap (Matrix.toLin' A))).IsChernWeilForm
      (∑ i : n, MvPolynomial.X (i, i))
      fun _ => A.trace • (ExteriorAlgebra.ι ℂ planeDx * ExteriorAlgebra.ι ℂ planeDy) := by
  refine (isChernWeilForm_planeConnection_trace_iff (Pi.basisFun ℂ n) _ _).2 fun p => ?_
  rw [LinearMap.coe_toContinuousLinearMap, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ n),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  rfl

/-- **A value in rank two.**  For the matrix with the rows `(1, 2)` and `(3, 4)` the Chern-Weil
form of the trace is `5 dx dy`. -/
theorem isChernWeilForm_planeConnection_trace_fin_two :
    (planeConnection 0 0 (LinearMap.toContinuousLinearMap
        (Matrix.toLin' !![(1 : ℂ), 2; 3, 4]))).IsChernWeilForm
      (∑ i : Fin 2, MvPolynomial.X (i, i))
      fun _ => (5 : ℂ) • (ExteriorAlgebra.ι ℂ planeDx * ExteriorAlgebra.ι ℂ planeDy) := by
  have h := isChernWeilForm_planeConnection_trace !![(1 : ℂ), 2; 3, 4]
  have h5 : Matrix.trace !![(1 : ℂ), 2; 3, 4] = 5 := by
    rw [Matrix.trace_fin_two_of]
    norm_num
  rwa [h5] at h

/-- **Not the last entry alone**: for the matrix with the rows `(1, 2)` and `(3, 4)` the form
`4 dx dy` is not the Chern-Weil form of the trace. -/
theorem not_isChernWeilForm_planeConnection_trace_fin_two :
    ¬ (planeConnection 0 0 (LinearMap.toContinuousLinearMap
        (Matrix.toLin' !![(1 : ℂ), 2; 3, 4]))).IsChernWeilForm
      (∑ i : Fin 2, MvPolynomial.X (i, i))
      fun _ => (4 : ℂ) • (ExteriorAlgebra.ι ℂ planeDx * ExteriorAlgebra.ι ℂ planeDy) := by
  intro h
  have h1 := congrFun (h.unique isChernWeilForm_planeConnection_trace_fin_two) (0, 0)
  have h2 : ((5 : ℂ) - 4) • (ExteriorAlgebra.ι ℂ planeDx * ExteriorAlgebra.ι ℂ planeDy) = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.2 h1.symm
  rcases smul_eq_zero.1 h2 with h3 | h3
  · norm_num at h3
  · exact ι_planeDx_mul_ι_planeDy_ne_zero h3

/-- **Top degree in rank two.**  On the product bundle `ℝ² × ℂ²` the Chern-Weil form of the
determinant `X₀₀ X₁₁ - X₀₁ X₁₀` for the connection `d + x A dy` is zero: it has degree four. -/
theorem isChernWeilForm_planeConnection_det_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (planeConnection 0 0 (LinearMap.toContinuousLinearMap (Matrix.toLin' A))).IsChernWeilForm
      (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) : MvPolynomial (Fin 2 × Fin 2) ℂ)
      fun _ => 0 :=
  (isChernWeilForm_planeConnection_det_fin_two_iff (Pi.basisFun ℂ (Fin 2)) _ _).2 fun _ => rfl

/-- **A polynomial which is not invariant has no Chern-Weil form**: for no connection on a bundle
is there a form for the entry `X₀₁` of the two by two matrices. -/
theorem not_isChernWeilForm_X_zero_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    [ContMDiffVectorBundle ∞ F V I] (cov : ComplexVectorBundle.Connection I F V)
    (θ : (x : M) → ExteriorAlgebra ℂ (TangentSpace I x →ₗ[ℝ] ℂ)) :
    ¬ cov.IsChernWeilForm (MvPolynomial.X ((0, 1) : Fin 2 × Fin 2)) θ := by
  intro h
  have h1 := isInvariantPolynomial_of_isChernWeilForm h !![1, 0; 0, 0] !![0, 1; 0, 0]
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1

end Examples

end ComplexVectorBundle.Connection
