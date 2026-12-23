/-
Tests for the connection matrix and the curvature matrix of a connection.
-/
import Canon.Lemmas.Manifold.VectorBundle.PlaneCurvatureMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for the curvature matrix of a connection

General facts, for a connection `∇` on a smooth complex vector bundle and sections `s_1, …, s_n`
with connection matrix `ω` and curvature matrix `Ω` over an open set `U`:

* `n` is the fibre dimension of the bundle;
* every family of sections which is smooth on `U` and a basis of the fibres over `U` has a
  connection matrix and a curvature matrix, and these are determined on `U`; only the values of
  the sections and of the forms on `U` matter;
* the entries `ω_ij(v)` are the coordinates of `∇_v s_i` in the basis `s_j`.

Over a finite-dimensional vector space:

* the forms `ω_ij` are smooth on `U`;
* if `K` is the curvature tensor of `∇`, then `K(v, w) s_i = Σ_j Ω_ij(v, w) s_j` on `U`, and
  the entries `Ω_ij(v, w)` are the coordinates of `(∇(∇ s_i))(v, w)` in the basis `s_j`.

On the product bundle over the plane, for the connection `d + a dx + (b + x c) dy`:

* in a constant basis `e` of the fibre, `ω_ij = (a e_i)_j dx + ((b + x c) e_i)_j dy` and
  `Ω_ij = ((c + [a, b + x c]) e_i)_j dx ∧ dy`; for `d + E₁₂ dx + E₁₁ dy` on `ℝ² × ℂ²` the form
  `Ω_21` is `-dx ∧ dy` although `dω = 0`;
* on the line bundle with `d + i x dy`: in the basis `1`, `ω = i x dy` and `Ω = i dx ∧ dy`; in
  the basis `x`, over an open set where `x ≠ 0`, `ω = dx / x + i x dy` and again
  `Ω = i dx ∧ dy`; the zero form is not the curvature matrix, and `x` is not a basis over an
  open set meeting the line `x = 0`.
-/

namespace ComplexVectorBundle.Connection

open Bundle Bundle.Trivial
open scoped Manifold

section General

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
  {ι : Type*} [Fintype ι] {cov : ComplexVectorBundle.Connection I F V}
  {U : TopologicalSpace.Opens M} {s : ι → (x : M) → V x}
  {ω ω' : Matrix ι ι ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ)}
  {Ω Ω' : Matrix ι ι ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)}

/-- **The matrices are `n × n` for the fibre dimension `n`.**  If the sections `s_i`, indexed by
`ι`, have a connection matrix and a curvature matrix over a nonempty open set, then the number
of elements of `ι` is the dimension of the fibre `F` of the bundle. -/
theorem IsCurvatureMatrix.card_eq (h : cov.IsCurvatureMatrix U s ω Ω) {x : M} (hx : x ∈ U) :
    Fintype.card ι = Module.finrank ℂ F :=
  h.card_eq_finrank hx

/-- **Existence.**  Sections which are smooth on an open set `U` and form a basis of the fibre
at every point of `U` have a connection matrix and a curvature matrix on `U`. -/
theorem exists_connectionMatrix_curvatureMatrix (cov : ComplexVectorBundle.Connection I F V)
    (U : TopologicalSpace.Opens M) {s : ι → (x : M) → V x}
    (hs : ∀ i, CMDiff[(U : Set M)] (⊤ : ℕ∞) (T% (s i)))
    (hb : ∀ x ∈ U, LinearIndependent ℂ (fun i => s i x) ∧
      Submodule.span ℂ (Set.range fun i => s i x) = ⊤) :
    ∃ ω Ω, cov.IsCurvatureMatrix U s ω Ω :=
  exists_isCurvatureMatrix cov U hs hb

/-- **The connection matrix is determined on `U`** by the connection and the sections. -/
theorem IsCurvatureMatrix.connectionMatrix_unique (h : cov.IsCurvatureMatrix U s ω Ω)
    (h' : cov.IsCurvatureMatrix U s ω' Ω') {x : M} (hx : x ∈ U) (i j : ι) :
    ω i j x = ω' i j x :=
  h.connectionMatrix_eq h' hx i j

/-- **The curvature matrix is determined on `U`** by the connection and the sections. -/
theorem IsCurvatureMatrix.curvatureMatrix_unique (h : cov.IsCurvatureMatrix U s ω Ω)
    (h' : cov.IsCurvatureMatrix U s ω' Ω') {x : M} (hx : x ∈ U) (i j : ι) :
    Ω i j x = Ω' i j x :=
  h.curvatureMatrix_eq h' hx i j

/-- **Only the values on `U` matter.**  Matrices of forms which agree on `U` with a connection
matrix and a curvature matrix are a connection matrix and a curvature matrix. -/
theorem IsCurvatureMatrix.of_eqOn (h : cov.IsCurvatureMatrix U s ω Ω)
    (hω : ∀ i j, ∀ x ∈ U, ω' i j x = ω i j x) (hΩ : ∀ i j, ∀ x ∈ U, Ω' i j x = Ω i j x) :
    cov.IsCurvatureMatrix U s ω' Ω' :=
  h.congr hω hΩ

/-- **Only the values of the sections on `U` matter.**  Sections which agree on `U` with
sections `s_i` have the same connection matrix and the same curvature matrix over `U`. -/
theorem IsCurvatureMatrix.of_section_eqOn (h : cov.IsCurvatureMatrix U s ω Ω)
    {s' : ι → (x : M) → V x} (hs : ∀ i, ∀ x ∈ U, s' i x = s i x) :
    cov.IsCurvatureMatrix U s' ω Ω :=
  h.congr_section hs

/-- **The connection matrix in coordinates.**  At a point of `U`, `ω_ij(v)` is the `j`-th
coordinate of `∇_v s_i` in the basis of the fibre formed by the values of the sections. -/
theorem IsCurvatureMatrix.connectionMatrix_eq_repr (h : cov.IsCurvatureMatrix U s ω Ω) {x : M}
    (hx : x ∈ U) (hli : LinearIndependent ℂ fun i => s i x)
    (hsp : ⊤ ≤ Submodule.span ℂ (Set.range fun i => s i x)) (v : TangentSpace I x) (i j : ι) :
    ω i j x ![v] = (Module.Basis.mk hli hsp).repr (cov.toCovariantDerivative (s i) x v) j :=
  h.apply_eq_repr hx i j v

end General

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : E → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle (⊤ : ℕ∞) F V 𝓘(ℝ, E)]
  {ι : Type*} [Fintype ι] {cov : ComplexVectorBundle.Connection 𝓘(ℝ, E) F V}
  {U : TopologicalSpace.Opens E} {s : ι → (x : E) → V x}
  {ω : Matrix ι ι ((x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ)}
  {Ω : Matrix ι ι ((x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℂ)}

/-- **The connection forms are smooth.**  For a bundle over a finite-dimensional vector space,
the entries of a connection matrix over `U` are smooth one-forms on `U`. -/
theorem IsCurvatureMatrix.contDiffOn_connectionMatrix (h : cov.IsCurvatureMatrix U s ω Ω)
    (i j : ι) : ContDiffOn ℝ (⊤ : ℕ∞) (F := E [⋀^Fin 1]→L[ℝ] ℂ) (ω i j) (U : Set E) :=
  h.contDiffOn i j

/-- **The curvature matrix describes the curvature tensor.**  For a bundle over a
finite-dimensional vector space, if `K` is the curvature tensor of the connection and `Ω` the
curvature matrix relative to the sections `s_1, …, s_n` over `U`, then
`K(v, w) s_i = Σ_j Ω_ij(v, w) s_j` at every point of `U`. -/
theorem IsCurvatureMatrix.curvatureTensor_apply (h : cov.IsCurvatureMatrix U s ω Ω)
    {K : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] (V x →L[ℂ] V x)}
    (hK : cov.IsCurvatureTensor K) {x : E} (hx : x ∈ U) (i : ι) (v w : E) :
    K x ![v, w] (s i x) = ∑ j, Ω i j x ![v, w] • s j x :=
  hK.apply_eq_sum h hx i v w

/-- **The curvature matrix in coordinates.**  For a bundle over a finite-dimensional vector
space, at a point of `U` the value `Ω_ij(v, w)` is the `j`-th coordinate of `(∇(∇ s_i))(v, w)`,
for the constant vector fields `v` and `w`, in the basis of the fibre formed by the sections. -/
theorem IsCurvatureMatrix.curvatureMatrix_eq_repr (h : cov.IsCurvatureMatrix U s ω Ω) {x : E}
    (hx : x ∈ U) (hli : LinearIndependent ℂ fun i => s i x)
    (hsp : ⊤ ≤ Submodule.span ℂ (Set.range fun i => s i x)) (v w : E) (i j : ι) :
    Ω i j x ![v, w] = (Module.Basis.mk hli hsp).repr
      (cov.toCovariantDerivative.extDerivOneForm (cov.toCovariantDerivative (s i))
        (fun _ => v) (fun _ => w) x) j := by
  have h1 : cov.toCovariantDerivative.extDerivOneForm (cov.toCovariantDerivative (s i))
      (fun _ => v) (fun _ => w) x = ∑ j, Ω i j x ![v, w] • (Module.Basis.mk hli hsp) j := by
    simp only [Module.Basis.mk_apply]
    exact h.extDerivOneForm_apply hx i v w
  rw [h1, Module.Basis.repr_sum_self]

end Space

section Plane

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {ι : Type*} [Fintype ι]

/-- **The matrices of `d + a dx + (b + x c) dy` in a constant basis.**  Relative to the constant
sections given by a basis `e_1, …, e_n` of the fibre `F`, the connection
`d + a dx + (b + x c) dy` on the product bundle over the plane has the connection matrix
`ω_ij = (a e_i)_j dx + ((b + x c) e_i)_j dy` and the curvature matrix
`Ω_ij = ((c + [a, b + x c]) e_i)_j dx ∧ dy`, where `z_j` is the `j`-th coordinate of a vector
`z` in the basis. -/
theorem isCurvatureMatrix_planeConnection_basis_iff (e : Module.Basis ι ℂ F)
    (a b c : F →L[ℂ] F)
    (ω : Matrix ι ι ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℂ))
    (Ω : Matrix ι ι ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ] ℂ)) :
    (planeConnection a b c).IsCurvatureMatrix ⊤ (fun i _ => e i) ω Ω ↔
      (∀ (i j : ι) (p v : ℝ × ℝ), ω i j p ![v] =
          v.1 * e.repr (a (e i)) j + v.2 * e.repr ((b + p.1 • c) (e i)) j) ∧
        ∀ (i j : ι) (p v w : ℝ × ℝ), Ω i j p ![v, w] =
          (v.1 * w.2 - v.2 * w.1) *
            e.repr ((c + (a ∘L (b + p.1 • c) - (b + p.1 • c) ∘L a)) (e i)) j :=
  isCurvatureMatrix_planeConnection_iff e a b c ω Ω

/-- **The wedge term matters.**  For the connection `d + E₁₂ dx + E₁₁ dy` on the product bundle
`ℝ² × ℂ²`, with the matrix units `E₁₂` and `E₁₁`, the connection matrix in the standard basis is
constant, so that `dω = 0`, and the entry `Ω_21` of the curvature matrix takes the value `-1` on
the coordinate vectors `(∂_x, ∂_y)`: it is the entry of `-ω ∧ ω`. -/
theorem IsCurvatureMatrix.apply_planeConnection_toLin'
    {ω : Matrix (Fin 2) (Fin 2) ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℂ)}
    {Ω : Matrix (Fin 2) (Fin 2) ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ] ℂ)}
    (h : (planeConnection
        (LinearMap.toContinuousLinearMap
          (Matrix.toLin' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)))
        (LinearMap.toContinuousLinearMap
          (Matrix.toLin' (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ))) 0).IsCurvatureMatrix ⊤
      (fun i _ => Pi.basisFun ℂ (Fin 2) i) ω Ω) (p : ℝ × ℝ) :
    Ω 1 0 p ![(1, 0), (0, 1)] = -1 ∧
      ∀ v w : ℝ × ℝ, Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) (ω 1 0) p ![v, w] = 0 := by
  obtain ⟨h1, h2⟩ := (isCurvatureMatrix_planeConnection_iff _ _ _ _ _ _).1 h
  refine ⟨?_, fun v w => ?_⟩
  · rw [h2]
    simp [Matrix.vecHead, Matrix.vecTail]
  · have h3 : ∀ (q v : ℝ × ℝ), ω 1 0 q ![v] =
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) v
          + (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ) q v := by
      intro q v
      rw [h1]
      simp
    rw [Manifold.extDeriv_apply_of_forall_apply_eq_add h3]
    simp

/-- **The line bundle with `d + i x dy`, in the basis `1`.**  The connection matrix is
`ω = i x dy` and the curvature matrix is `Ω = i dx ∧ dy`. -/
theorem isCurvatureMatrix_planeConnection_I_iff
    (ω : Matrix Unit Unit ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℂ))
    (Ω : Matrix Unit Unit ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ] ℂ)) :
    (planeConnection 0 0 (Complex.I • ContinuousLinearMap.id ℂ ℂ)).IsCurvatureMatrix ⊤
        (fun _ _ => (1 : ℂ)) ω Ω ↔
      (∀ p v : ℝ × ℝ, ω () () p ![v] = Complex.I * p.1 * v.2) ∧
        ∀ p v w : ℝ × ℝ, Ω () () p ![v, w] = Complex.I * (v.1 * w.2 - v.2 * w.1) := by
  have h := isCurvatureMatrix_planeConnection_iff (Module.Basis.singleton Unit ℂ) 0 0
    (Complex.I • ContinuousLinearMap.id ℂ ℂ) ω Ω
  simp only [Module.Basis.singleton_apply] at h
  rw [h]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p v => ?_, fun p v w => ?_⟩
    · rw [h1]
      simp
      ring
    · rw [h2]
      simp
      ring
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j p v => ?_, fun i j p v w => ?_⟩
    · rw [h1]
      simp
      ring
    · rw [h2]
      simp
      ring

/-- **Something that is not the curvature matrix**: relative to the basis `1` of the line
bundle with the connection `d + i x dy`, the curvature matrix is not zero. -/
theorem not_isCurvatureMatrix_planeConnection_I_zero
    (ω : Matrix Unit Unit ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℂ)) :
    ¬ (planeConnection 0 0 (Complex.I • ContinuousLinearMap.id ℂ ℂ)).IsCurvatureMatrix ⊤
      (fun _ _ => (1 : ℂ)) ω 0 := by
  intro h
  have h1 := ((isCurvatureMatrix_planeConnection_I_iff ω 0).1 h).2 (0, 0) (1, 0) (0, 1)
  have h2 : (0 : ℂ) = Complex.I := by simpa using h1
  exact Complex.I_ne_zero h2.symm

/-- **A basis which is not constant.**  On the line bundle with the connection `d + i x dy`,
the section `x` is a basis over every open set `U` on which `x` does not vanish.  Relative to
it the connection matrix is `dx / x + i x dy`, and the curvature matrix is again
`i dx ∧ dy`. -/
theorem isCurvatureMatrix_planeConnection_I_fst (U : TopologicalSpace.Opens (ℝ × ℝ))
    (hU : ∀ p ∈ U, p.1 ≠ 0)
    (ω : Matrix Unit Unit ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℂ))
    (Ω : Matrix Unit Unit ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ] ℂ)) :
    (planeConnection 0 0 (Complex.I • ContinuousLinearMap.id ℂ ℂ)).IsCurvatureMatrix U
        (fun _ p => (p.1 : ℂ)) ω Ω ↔
      (∀ p ∈ U, ∀ v : ℝ × ℝ, ω () () p ![v] = v.1 / p.1 + Complex.I * p.1 * v.2) ∧
        ∀ p ∈ U, ∀ v w : ℝ × ℝ, Ω () () p ![v, w] = Complex.I * (v.1 * w.2 - v.2 * w.1) :=
  isCurvatureMatrix_planeConnection_I_fst_iff U hU ω Ω

/-- **Not a basis.**  The section `x` of the product line bundle over the plane is not a basis
over an open set which meets the line `x = 0`: there it has no connection matrix and no
curvature matrix, for any connection. -/
theorem not_isCurvatureMatrix_of_fst_eq_zero
    (cov : ComplexVectorBundle.Connection 𝓘(ℝ, ℝ × ℝ) ℂ (Trivial (ℝ × ℝ) ℂ))
    (U : TopologicalSpace.Opens (ℝ × ℝ)) {p : ℝ × ℝ} (hp : p ∈ U) (hp0 : p.1 = 0)
    (ω : Matrix Unit Unit ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℂ))
    (Ω : Matrix Unit Unit ((p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ] ℂ)) :
    ¬ cov.IsCurvatureMatrix U (fun _ p => (p.1 : ℂ)) ω Ω :=
  not_isCurvatureMatrix_fst cov U hp hp0 ω Ω

end Plane

end ComplexVectorBundle.Connection
