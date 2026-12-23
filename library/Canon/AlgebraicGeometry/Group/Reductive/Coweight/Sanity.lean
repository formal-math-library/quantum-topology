import Canon.AlgebraicGeometry.Group.Reductive.Coweight
import Canon.AlgebraicGeometry.Group.Reductive.QuasiSplit.Sanity
import Canon.NumberTheory.Automorphic.ArithmeticSubgroup.Sanity
import Canon.NumberTheory.Automorphic.LGroup.Contragredient.Sanity
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open TensorProduct HopfAlgebra ReductivePinningSanity

noncomputable section

namespace ReductiveCoweightSanity

open Matrix.GeneralLinearGroup.AlgebraicSubgroup

/-- Every matrix is a point of `GL_n`. -/
theorem mem_points_generalLinear {n : ℕ} {A : Type} [CommRing A] [Algebra ℚ A] (g : GL (Fin n) A) :
    g ∈ (generalLinear n).points A := fun f hf => absurd hf (Set.notMem_empty f)

/-- `GL₁(A)` is commutative. -/
theorem gl_one_mul_comm {A : Type} [CommRing A] (a b : GL (Fin 1) A) : a * b = b * a :=
  Units.ext (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm])

/-- The determinant of an invertible matrix is nonzero. -/
theorem det_ne_zero_of_GL {n : ℕ} (g : GL (Fin n) ℝ) : (g : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply]
  exact Units.ne_zero _

/-- The identity component of a subgroup of `GL_n(ℝ)` has positive determinant. -/
theorem det_pos_of_mem_connectedComponentOfOne {n : ℕ} (S : Subgroup (GL (Fin n) ℝ)) {g : S}
    (hg : g ∈ Subgroup.connectedComponentOfOne S) :
    0 < ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det := by
  let f : S → ℝ := fun x => ((x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det
  have hc : Continuous f := (Units.continuous_val.comp continuous_subtype_val).matrix_det
  have hpc : IsPreconnected (f '' connectedComponent (1 : S)) :=
    isPreconnected_connectedComponent.image f hc.continuousOn
  have h1 : f 1 = 1 := by simp [f]
  by_contra hneg
  have hlt : f g < 0 := lt_of_le_of_ne (not_lt.mp hneg) (det_ne_zero_of_GL _)
  obtain ⟨x, -, hx⟩ := hpc.Icc_subset ⟨g, hg, rfl⟩ ⟨1, mem_connectedComponent, h1⟩
    ⟨hlt.le, zero_le_one⟩
  exact det_ne_zero_of_GL _ hx

/-- A real matrix central in `GL₂(ℂ)` is a nonzero scalar, so has positive determinant. -/
theorem det_pos_of_map_mem_center {z : GL (Fin 2) ℝ}
    (hz : Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) z ∈ Subgroup.center (GL (Fin 2) ℂ)) :
    0 < (z : Matrix (Fin 2) (Fin 2) ℝ).det := by
  obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hz
  have e : ∀ i j, ((z : Matrix (Fin 2) (Fin 2) ℝ) i j : ℂ) = Matrix.scalar (Fin 2) c i j :=
    fun i j => (congrFun (congrFun hc i) j).symm
  have h00 := e 0 0
  have h01 := e 0 1
  have h11 := e 1 1
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _
    (show (0 : Fin 2) ≠ 1 by decide)] at h00 h01 h11
  have h01' : (z : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by exact_mod_cast h01
  have h11' : (z : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (z : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
    Complex.ofReal_injective (h11.trans h00.symm)
  have hd := det_ne_zero_of_GL z
  rw [Matrix.det_fin_two, h01', h11', zero_mul, sub_zero] at hd ⊢
  exact lt_of_le_of_ne (mul_self_nonneg _) (Ne.symm hd)

/-- An eigenvalue `μ ∈ k` of `f` is a complex root of the characteristic polynomial of `f`. -/
theorem aeval_charpoly_eq_zero {k V : Type*} [Field k] [Algebra k ℂ] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (f : Module.End k V) (μ : k) (v : V) (hv : v ≠ 0)
    (h : f v = μ • v) : Polynomial.aeval (algebraMap k ℂ μ) f.charpoly = 0 := by
  have he : f.HasEigenvalue μ := Module.End.hasEigenvalue_iff.mpr
    ((Submodule.ne_bot_iff _).mpr ⟨v, Module.End.mem_eigenspace_iff.mpr h, hv⟩)
  have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).mp he
  rw [Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, hr.eq_zero, map_zero]

/-- `-1 ∈ ℂˣ` has finite order and is not `1`. -/
theorem neg_one_units : IsOfFinOrder (-1 : ℂˣ) ∧ (-1 : ℂˣ) ≠ 1 :=
  ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by simp⟩, fun h => by
    have := congrArg Units.val h
    norm_num at this⟩

/-- `diag(1, -1) ∈ GL₂(ℚ)`. -/
def diagOneNegOne : GL (Fin 2) ℚ :=
  ⟨Matrix.diagonal ![1, -1], Matrix.diagonal ![1, -1],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
       fin_cases i <;> simp,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
       fin_cases i <;> simp⟩

/-- `diag(2, -2) ∈ GL₂(ℚ)`. -/
def diagTwoNegTwo : GL (Fin 2) ℚ :=
  ⟨Matrix.diagonal ![2, -2], Matrix.diagonal ![1 / 2, -1 / 2],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
       fin_cases i <;> norm_num,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
       fin_cases i <;> norm_num⟩

/-- `GL(V)` over `ℝ`: no equations. -/
def realGeneralLinear (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    LinearMap.GeneralLinearGroup.AlgebraicSubgroup ℝ V where
  equations := ∅
  one_mem := by intro A _ _; simp [LinearMap.GeneralLinearGroup.zeroLocus]
  mul_mem := by intro A _ _ g h _ _; simp [LinearMap.GeneralLinearGroup.zeroLocus]
  inv_mem := by intro A _ _ g _; simp [LinearMap.GeneralLinearGroup.zeroLocus]

/-- `ℤˣ` acting on `ℤ` by multiplication (complex conjugation on `X_*(U(1)) = ℤ`). -/
def unitsRep : Representation ℤ ℤˣ ℤ where
  toFun σ := (σ : ℤ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' σ τ := by ext; simp [mul_assoc]

/-- `diag(2, 1) ∈ GL₂(ℚ)`. -/
def diagTwoOne : GL (Fin 2) ℚ :=
  ⟨Matrix.diagonal ![2, 1], Matrix.diagonal ![1 / 2, 1],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
       fin_cases i <;> norm_num,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
       fin_cases i <;> norm_num⟩

/-- The path `s ↦ diag(eˢ, 1)` in `GL₂(ℝ)`. -/
def expDiag (s : ℝ) : GL (Fin 2) ℝ :=
  ⟨Matrix.diagonal ![Real.exp s, 1], Matrix.diagonal ![Real.exp (-s), 1],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
       fin_cases i <;> simp [← Real.exp_add],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
       fin_cases i <;> simp [← Real.exp_add]⟩

/-- The path `s ↦ diag(eˢ, 1)` is continuous in `GL₂(ℝ)`. -/
theorem continuous_expDiag : Continuous expDiag := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩ <;> refine continuous_matrix fun i j => ?_ <;>
    fin_cases i <;> fin_cases j <;> simp [expDiag] <;> fun_prop

/-- `diag(eˢ, 1)` lies in the identity component of a subgroup of `GL₂(ℝ)` containing the whole
path (it is joined to `diag(e⁰, 1) = 1`). -/
theorem expDiag_mem_connectedComponentOfOne (S : Subgroup (GL (Fin 2) ℝ))
    (hS : ∀ s, expDiag s ∈ S) (s : ℝ) :
    (⟨expDiag s, hS s⟩ : S) ∈ Subgroup.connectedComponentOfOne S := by
  have hc : Continuous fun s => (⟨expDiag s, hS s⟩ : S) :=
    continuous_expDiag.subtype_mk _
  have h0 : (⟨expDiag 0, hS 0⟩ : S) = 1 := by
    refine Subtype.ext (Units.ext ?_)
    change Matrix.diagonal _ = 1
    rw [← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp
  have := (isPreconnected_range hc).subset_connectedComponent ⟨0, rfl⟩ ⟨s, rfl⟩
  simp only [h0] at this
  exact this

open Module.Free MvPolynomial

variable (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The coordinate matrix of `g ∈ GL(A ⊗ V)` in the basis `1 ⊗ bⱼ`. -/
def coordMat {A : Type} [CommRing A] [Algebra ℝ A]
    (g : LinearMap.GeneralLinearGroup A (A ⊗[ℝ] V)) :
    Matrix (ChooseBasisIndex ℝ V) (ChooseBasisIndex ℝ V) A :=
  Matrix.of fun i j => LinearMap.GeneralLinearGroup.coord A g (i, j)

open scoped Classical in
/-- The coordinate matrix is the matrix of `g` in the basis `1 ⊗ bⱼ`. -/
theorem coordMat_eq {A : Type} [CommRing A] [Algebra ℝ A]
    (g : LinearMap.GeneralLinearGroup A (A ⊗[ℝ] V)) :
    coordMat V g = LinearMap.toMatrix (Algebra.TensorProduct.basis A (chooseBasis ℝ V))
      (Algebra.TensorProduct.basis A (chooseBasis ℝ V)) (g : Module.End A (A ⊗[ℝ] V)) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  rfl

open scoped Classical in
/-- The coordinate matrix of `1` is `1`. -/
theorem coordMat_one {A : Type} [CommRing A] [Algebra ℝ A] :
    coordMat V (1 : LinearMap.GeneralLinearGroup A (A ⊗[ℝ] V)) = 1 := by
  rw [coordMat_eq, Units.val_one, LinearMap.toMatrix_one]

open scoped Classical in
/-- The coordinate matrix is multiplicative. -/
theorem coordMat_mul {A : Type} [CommRing A] [Algebra ℝ A]
    (g h : LinearMap.GeneralLinearGroup A (A ⊗[ℝ] V)) :
    coordMat V (g * h) = coordMat V g * coordMat V h := by
  rw [coordMat_eq, coordMat_eq, coordMat_eq, Units.val_mul, LinearMap.toMatrix_mul]

open scoped Classical in
/-- The equations `ᵗg g = 1` and `det g = 1` of `SO(V)` in the chosen basis of `V`. -/
def soEquations : Set (MvPolynomial (ChooseBasisIndex ℝ V × ChooseBasisIndex ℝ V) ℝ) :=
  insert ((Matrix.mvPolynomialX _ _ ℝ).det - 1)
    (Set.range fun ij : ChooseBasisIndex ℝ V × ChooseBasisIndex ℝ V =>
      ∑ l, X (l, ij.1) * X (l, ij.2) - C ((1 : Matrix _ _ ℝ) ij.1 ij.2))

open scoped Classical Matrix in
/-- `g` is a zero of the equations of `SO(V)` iff its coordinate matrix `C` has `ᵗC C = 1` and
`det C = 1`. -/
theorem mem_zeroLocus_so {A : Type} [CommRing A] [Algebra ℝ A]
    {g : LinearMap.GeneralLinearGroup A (A ⊗[ℝ] V)} :
    g ∈ LinearMap.GeneralLinearGroup.zeroLocus V (soEquations V) A ↔
      (coordMat V g)ᵀ * coordMat V g = 1 ∧ (coordMat V g).det = 1 := by
  simp only [LinearMap.GeneralLinearGroup.zeroLocus, soEquations, Set.mem_ofPred_eq,
    Set.forall_mem_insert, Set.forall_mem_range]
  have hdet : MvPolynomial.aeval (LinearMap.GeneralLinearGroup.coord A g)
      (Matrix.mvPolynomialX _ _ ℝ).det = (coordMat V g).det := by
    rw [AlgHom.map_det]
    exact congrArg Matrix.det (Matrix.mvPolynomialX_mapMatrix_aeval ℝ (coordMat V g))
  rw [map_sub, map_one, hdet, sub_eq_zero, and_comm]
  refine and_congr_left fun _ => Iff.trans ?_ Matrix.ext_iff
  rw [Prod.forall]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [map_sub, sub_eq_zero, Matrix.mul_apply, map_sum, aeval_C]
  simp only [map_mul, aeval_X, Matrix.transpose_apply]
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp <;> rfl

open scoped Classical Matrix in
/-- `SO(V) ⊆ GL(V)` over `ℝ`, for the inner product making the chosen basis of `V`
orthonormal. -/
def realSO : LinearMap.GeneralLinearGroup.AlgebraicSubgroup ℝ V where
  equations := soEquations V
  one_mem A _ _ := (mem_zeroLocus_so V).2 (by rw [coordMat_one]; simp)
  mul_mem A _ _ {g h} hg hh := by
    rw [mem_zeroLocus_so] at hg hh ⊢
    rw [coordMat_mul, Matrix.transpose_mul, Matrix.det_mul, hg.2, hh.2, mul_one,
      Matrix.mul_assoc, ← Matrix.mul_assoc (coordMat V g)ᵀ, hg.1, Matrix.one_mul, hh.1]
    exact ⟨rfl, rfl⟩
  inv_mem A _ _ {g} hg := by
    rw [mem_zeroLocus_so] at hg ⊢
    have hl : coordMat V g⁻¹ * coordMat V g = 1 := by
      rw [← coordMat_mul, inv_mul_cancel, coordMat_one]
    have hr : coordMat V g * coordMat V g⁻¹ = 1 := mul_eq_one_comm.1 hl
    have he : coordMat V g⁻¹ = (coordMat V g)ᵀ := by
      rw [← Matrix.mul_one (coordMat V g)ᵀ, ← hr, ← Matrix.mul_assoc, hg.1, Matrix.one_mul]
    rw [he, Matrix.transpose_transpose, Matrix.det_transpose]
    exact ⟨mul_eq_one_comm.1 hg.1, hg.2⟩

open scoped Classical Matrix in
/-- The orthogonal matrices of determinant one, as functions of their entries. -/
def soSet : Set (ChooseBasisIndex ℝ V × ChooseBasisIndex ℝ V → ℝ) :=
  {c | (Matrix.of fun i j => c (i, j))ᵀ * Matrix.of (fun i j => c (i, j)) = 1 ∧
    (Matrix.of fun i j => c (i, j)).det = 1}

open scoped Classical Matrix in
/-- The matrix entries of the points of `SO(V)(ℝ)` are exactly the orthogonal matrices of
determinant one. -/
theorem range_coord_realSO :
    (Set.range fun g : (realSO V).points ℝ =>
      LinearMap.GeneralLinearGroup.coord ℝ (g : LinearMap.GeneralLinearGroup ℝ (ℝ ⊗[ℝ] V))) =
      soSet V := by
  ext c
  constructor
  · rintro ⟨g, rfl⟩
    exact (mem_zeroLocus_so V).1 g.2
  · intro hc
    obtain ⟨M, rfl⟩ : ∃ M : Matrix (ChooseBasisIndex ℝ V) (ChooseBasisIndex ℝ V) ℝ,
        (fun ij => M ij.1 ij.2) = c := ⟨Matrix.of fun i j => c (i, j), rfl⟩
    have h1 : Mᵀ * M = 1 := hc.1
    have h2 : M * Mᵀ = 1 := mul_eq_one_comm.1 h1
    let b := Algebra.TensorProduct.basis ℝ (chooseBasis ℝ V)
    let g : LinearMap.GeneralLinearGroup ℝ (ℝ ⊗[ℝ] V) :=
      ⟨Matrix.toLin b b M, Matrix.toLin b b Mᵀ,
        by rw [Module.End.mul_eq_comp, ← Matrix.toLin_mul, h2, Matrix.toLin_one]; rfl,
        by rw [Module.End.mul_eq_comp, ← Matrix.toLin_mul, h1, Matrix.toLin_one]; rfl⟩
    have hg : coordMat V g = M := by
      rw [coordMat_eq]
      exact LinearMap.toMatrix_toLin b b M
    refine ⟨⟨g, (mem_zeroLocus_so V).2 (by rw [hg]; exact hc)⟩, ?_⟩
    funext ij
    exact congrFun (congrFun hg ij.1) ij.2

open scoped Classical Matrix in
/-- The orthogonal matrices of determinant one form a compact set: closed, with entries in
`[-1, 1]`. -/
theorem isCompact_soSet : IsCompact (soSet V) := by
  have hM : Continuous fun c : ChooseBasisIndex ℝ V × ChooseBasisIndex ℝ V → ℝ =>
      Matrix.of fun i j => c (i, j) :=
    continuous_matrix fun i j => continuous_apply (i, j)
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_eq (hM.matrix_transpose.matrix_mul hM) continuous_const).inter
      (isClosed_eq hM.matrix_det continuous_const)) ?_
  refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun c hc => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  rintro ⟨i, j⟩
  have hjj := congrFun (congrFun hc.1 j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
  have hle : c (i, j) * c (i, j) ≤ 1 := by
    rw [← hjj]
    exact Finset.single_le_sum (f := fun l => (Matrix.of fun i j => c (i, j))ᵀ j l *
      (Matrix.of fun i j => c (i, j)) l j) (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  exact abs_le_one_iff_mul_self_le_one.2 hle

/-- The rotation matrix `[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

open scoped Matrix in
/-- A rotation matrix is orthogonal. -/
theorem rotMat_transpose_mul (θ : ℝ) : (rotMat θ)ᵀ * rotMat θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq]

/-- A rotation matrix has determinant one. -/
theorem rotMat_det (θ : ℝ) : (rotMat θ).det = 1 := by
  simp [rotMat, Matrix.det_fin_two_of, ← sq, Real.cos_sq_add_sin_sq]

open scoped Classical Matrix in
/-- There are infinitely many orthogonal `2 × 2` matrices of determinant one: the rotations by
`θ ∈ [0, π]`, written in the chosen basis of `ℝ²`. -/
theorem infinite_soSet_fin_two : (soSet (Fin 2 → ℝ)).Infinite := by
  have hcard : Fintype.card (ChooseBasisIndex ℝ (Fin 2 → ℝ)) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  let f : ℝ → (ChooseBasisIndex ℝ (Fin 2 → ℝ) × ChooseBasisIndex ℝ (Fin 2 → ℝ) → ℝ) :=
    fun θ ij => (rotMat θ).submatrix e e ij.1 ij.2
  have hinj : Set.InjOn f (Set.Icc 0 Real.pi) := by
    intro a ha b hb hab
    have := congrFun hab (e.symm 0, e.symm 0)
    simp only [f, Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
    exact Real.injOn_cos ha hb (by simpa [rotMat] using this)
  refine ((Set.Icc_infinite Real.pi_pos).image hinj).mono ?_
  rintro _ ⟨θ, -, rfl⟩
  have hM : (Matrix.of fun i j => f θ (i, j)) = (rotMat θ).submatrix e e := rfl
  refine ⟨?_, ?_⟩
  · rw [hM, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, rotMat_transpose_mul,
      Matrix.submatrix_one_equiv]
  · rw [hM, Matrix.det_submatrix_equiv_self, rotMat_det]

open ReductivePinningSanity.GL2 DualityInvolutionSanity in
/-- `-s` on `X^*(T) = Hom(ℤ², ℤ)` of `GL₂`, `s` the simple reflection: `e₁ ↦ -e₂`, `e₂ ↦ -e₁`. -/
def negReflGL2 : XG ≃+ XG where
  toFun χ := -(sGL2 • χ)
  invFun χ := -(sGL2 • χ)
  left_inv χ := by
    refine LinearMap.ext fun v => ?_
    simp only [smul_neg, neg_neg, sGL2_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
    ring
  right_inv χ := by
    refine LinearMap.ext fun v => ?_
    simp only [smul_neg, neg_neg, sGL2_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
    ring
  map_add' χ ψ := by simp only [smul_add, neg_add]

open ReductivePinningSanity.GL2 DualityInvolutionSanity in
/-- `g ↦ det(g)⁻¹ g` acts on the diagonal torus through `-s`: `diag(a, b) ↦ diag(b⁻¹, a⁻¹)`. -/
theorem torus_comp_cAlg {k : Type} [CommRing k] : (torusAlgHom k).comp cAlg =
    (AddMonoidAlgebra.mapDomainBialgHom k (-DistribSMul.toAddMonoidHom XG sGL2) :
      AddMonoidAlgebra k XG →ₐ[k] AddMonoidAlgebra k XG).comp (torusAlgHom k) :=
  algHom_ext fun i j => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, cAlg_x, torusAlgHom_x]
    have h1 : (-DistribSMul.toAddMonoidHom XG sGL2) e₁ = -e₂ :=
      congrArg Neg.neg sGL2_smul_e₁
    have h2 : (-DistribSMul.toAddMonoidHom XG sGL2) e₂ = -e₁ :=
      congrArg Neg.neg sGL2_smul_e₂
    fin_cases i <;> fin_cases j <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_mul, torusAlgHom_x, torus_comp_dAlg.torus_dinv, neg_add_rev,
        AddMonoidAlgebra.single_mul_single, add_neg_cancel_left, add_neg_cancel_comm_assoc,
        mul_one, zero_mul, map_zero, BialgHom.coe_toAlgHom,
        AddMonoidAlgebra.mapDomainBialgHom_single, h1, h2]

open ReductivePinningSanity.GL2 DualityInvolutionSanity in
/-- `g ↦ det(g)⁻¹ g` fixes the simple root homomorphism: `u_α(y) ↦ u_α(y)`. -/
theorem rootHom_comp_cAlg {k : Type} [CommRing k] :
    (rootHomGL2 k true).comp cAlg = rootHomGL2 k true :=
  algHom_ext fun i j => by
    rw [AlgHom.comp_apply, cAlg_x]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, rootHomGL2_true_x,
        rootHom_true_dinv, mul_one]

open ReductivePinningSanity.GL2 DualityInvolutionSanity in
/-- `g ↦ det(g)⁻¹ g` is an involution of `k[GL₂]`, as a bialgebra map. -/
theorem pinnedChevalleyGL2_comp {k : Type} [CommRing k] :
    (pinnedChevalleyGL2 (k := k) : GL2 k →ₐc[k] GL2 k).comp
      (pinnedChevalleyGL2 (k := k) : GL2 k →ₐc[k] GL2 k) = BialgHom.id k (GL2 k) :=
  BialgHom.coe_toAlgHom_injective cAlg_cAlg

open ReductivePinningSanity.GL2 DualityInvolutionSanity in
/-- The automorphism `g ↦ det(g)⁻¹ g = J (gᵀ)⁻¹ J⁻¹` (`J = [[0, 1], [-1, 0]]`) of `GL₂`. -/
def chevalleyAutGL2 {k : Type} [CommRing k] :
    CategoryTheory.Aut (convPointsFunctor k (GL2 k)) :=
  AlgebraicGroup.Sanity.precompAut (pinnedChevalleyGL2 (k := k) : GL2 k →ₐc[k] GL2 k)
    pinnedChevalleyGL2_comp

open ReductivePinningSanity.GL2 DualityInvolutionSanity in
/-- `g ↦ det(g)⁻¹ g` is a pinned automorphism of `GL₂` acting on `X^*(T)` by `-s`: on the torus
`diag(a, b) ↦ diag(b⁻¹, a⁻¹)`, and it fixes `u_α(y) = [[1, y], [0, 1]]`. -/
theorem isPinnedAut_chevalleyAutGL2 {k : Type} [CommRing k] [IsDomain k] :
    (gl2Pinning (k := k)).IsPinnedAut chevalleyAutGL2 negReflGL2 := by
  constructor
  · intro R t
    refine point_ext fun i j => ?_
    change AddMonoidAlgebra.lift k R XG t (torusAlgHom k (cAlg (x i j))) =
      AddMonoidAlgebra.lift k R XG (t.comp (AddEquiv.toMultiplicative negReflGL2).toMonoidHom)
        (torusAlgHom k (x i j))
    rw [← AlgHom.comp_apply (torusAlgHom k), torus_comp_cAlg, AlgHom.comp_apply]
    have key : (AddMonoidAlgebra.lift k R XG t).comp
        (AddMonoidAlgebra.mapDomainBialgHom k (-DistribSMul.toAddMonoidHom XG sGL2) :
          AddMonoidAlgebra k XG →ₐ[k] AddMonoidAlgebra k XG) =
        AddMonoidAlgebra.lift k R XG (t.comp (AddEquiv.toMultiplicative negReflGL2).toMonoidHom) :=
      AddMonoidAlgebra.algHom_ext (fun χ => by
        simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom,
          AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.lift_single, one_smul]
        rfl) (Subsingleton.elim _ _)
    exact DFunLike.congr_fun key _
  · refine ⟨Equiv.refl _, fun ⟨i, hi⟩ R y => ?_⟩
    obtain rfl := eq_true_of_mem_support hi
    refine point_ext fun a b => ?_
    change Polynomial.aeval y (rootHomGL2 k true (cAlg (x a b))) =
      Polynomial.aeval y (rootHomGL2 k true (x a b))
    rw [← AlgHom.comp_apply (rootHomGL2 k true), rootHom_comp_cAlg]

open ReductivePinningSanity.GL2 in
/-- The Weyl group of `GL₂` fixes the determinant character `e₁ + e₂` (every reflection does:
`(e₁ + e₂)(±(1, -1)) = 0`). -/
theorem weyl_smul_det_gl2 {w : gl2Datum.Aut} (hw : w ∈ gl2Datum.weylGroup) :
    w • (e₁ + e₂ : XG) = e₁ + e₂ := by
  refine (Subgroup.closure_le (MulAction.stabilizer gl2Datum.Aut (e₁ + e₂ : XG))).mpr ?_ hw
  rintro _ ⟨i, rfl⟩
  refine LinearMap.ext fun v => ?_
  change (e₁ + e₂ : XG) v - ((e₁ + e₂ : XG) (gl2Datum.coroot i) • gl2Datum.root i) v = _
  cases i <;> (simp [gl2Datum]; exact Or.inl rfl)

/-- Test (`G^ad = 1`): for `G = GL₁`, `G(ℝ)⁺` is all of `G(ℝ) = ℝˣ`, including `-1`, which is not
in the identity component (fails if `G(ℝ)⁺` were the identity component of `G(ℝ)`).
Catalogue: nt-not-g-r-and-g-q-for-a-reductive-group-over-q. -/
theorem realPointsPlus_generalLinear_one : (generalLinear 1).realPointsPlus = ⊤ := by
  refine eq_top_iff.mpr fun g _ => Subgroup.mem_sup_right ⟨mem_points_generalLinear g, ?_⟩
  exact (Subgroup.mem_centralizer_iff.mpr fun h _ => gl_one_mul_comm h _ :
    Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) g ∈ Subgroup.centralizer _)

/-- Characterisation: every element of `GL₂(ℝ)⁺` has positive determinant.
Catalogue: nt-not-g-r-and-g-q-for-a-reductive-group-over-q. -/
theorem det_pos_of_mem_realPointsPlus {g : GL (Fin 2) ℝ}
    (hg : g ∈ (generalLinear 2).realPointsPlus) : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := by
  have hle : (generalLinear 2).realPointsPlus ≤ Matrix.GLPos (Fin 2) ℝ := by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [Matrix.mem_glpos, Matrix.GeneralLinearGroup.val_det_apply]
      exact det_pos_of_mem_connectedComponentOfOne _ hx
    · rintro z ⟨-, hz⟩
      rw [Matrix.mem_glpos, Matrix.GeneralLinearGroup.val_det_apply]
      refine det_pos_of_map_mem_center (Subgroup.mem_center_iff.mpr fun h => ?_)
      exact Subgroup.mem_centralizer_iff.mp hz h (mem_points_generalLinear h)
  have := hle hg
  rwa [Matrix.mem_glpos, Matrix.GeneralLinearGroup.val_det_apply] at this

/-- `diag(1, -1) ∉ GL₂(ℚ)⁺`; its determinant is negative (fails if `G(ℚ)⁺` were `G(ℚ)`).
Catalogue: nt-not-g-r-and-g-q-for-a-reductive-group-over-q. -/
theorem diagOneNegOne_not_mem_rationalPointsPlus :
    diagOneNegOne ∉ (generalLinear 2).rationalPointsPlus := by
  rintro ⟨-, h⟩
  have h1 := det_pos_of_mem_realPointsPlus h
  have h2 : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) diagOneNegOne : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
    change ((algebraMap ℚ ℝ).mapMatrix (diagOneNegOne : Matrix (Fin 2) (Fin 2) ℚ)).det = -1
    rw [← RingHom.map_det]
    simp [diagOneNegOne, Matrix.det_diagonal, Fin.prod_univ_two]
  linarith

/-- `-1 ∈ GL₁(ℚ)⁺` (`GL₁` is its own centre), though `-1 < 0`.
Catalogue: nt-not-g-r-and-g-q-for-a-reductive-group-over-q. -/
theorem neg_one_mem_rationalPointsPlus :
    (-1 : GL (Fin 1) ℚ) ∈ (generalLinear 1).rationalPointsPlus :=
  ⟨mem_points_generalLinear _, by
    show Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (-1 : GL (Fin 1) ℚ) ∈
      (generalLinear 1).realPointsPlus
    rw [realPointsPlus_generalLinear_one]; exact Subgroup.mem_top _⟩

/-- Test (the `⊇` half, at a non-central element): `diag(2, 1)`, of positive determinant and not
central, lies in `GL₂(ℚ)⁺`; its image in `GL₂(ℝ)` is joined to `1` by `s ↦ diag(eˢ, 1)`, so lies in
`GL₂(ℝ)°` (fails if `G(ℝ)⁺` dropped `G(ℝ)°` and kept only the centre `Z(ℝ)`).
Catalogue: nt-not-g-r-and-g-q-for-a-reductive-group-over-q. -/
theorem diagTwoOne_mem_rationalPointsPlus :
    diagTwoOne ∈ (generalLinear 2).rationalPointsPlus := by
  refine ⟨mem_points_generalLinear _, Subgroup.mem_sup_left ⟨_,
    expDiag_mem_connectedComponentOfOne _ (fun _ => mem_points_generalLinear _) (Real.log 2), ?_⟩⟩
  refine Units.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [expDiag, diagTwoOne, Real.exp_log two_pos, Matrix.GeneralLinearGroup.map]

/-- Degenerate case: an algebraic group in `GL(0)` (the trivial group, dimension zero) is compact.
Catalogue: nt-def-compact-algebraic-group-over-r. -/
theorem isRealCompact_of_dim_zero
    (G : LinearMap.GeneralLinearGroup.AlgebraicSubgroup ℝ (Fin 0 → ℝ)) : G.IsRealCompact := by
  have : IsEmpty (Module.Free.ChooseBasisIndex ℝ (Fin 0 → ℝ)) :=
    ⟨fun i => (Module.Free.chooseBasis ℝ (Fin 0 → ℝ)).ne_zero i (Subsingleton.elim _ _)⟩
  exact Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton

/-- `GL₁` over `ℝ` is not compact; `GL₁(ℝ) = ℝˣ` contains every scalar `t ≠ 0`.
Catalogue: nt-def-compact-algebraic-group-over-r. -/
theorem not_isRealCompact_generalLinear : ¬ (realGeneralLinear ℝ).IsRealCompact := by
  intro h
  obtain ⟨i⟩ := (Module.Free.chooseBasis ℝ ℝ).index_nonempty
  obtain ⟨B, hB⟩ := (h.image (continuous_apply (i, i))).bddAbove
  have ht : max B 0 + 1 ≠ 0 := by positivity
  let g : LinearMap.GeneralLinearGroup ℝ (ℝ ⊗[ℝ] ℝ) :=
    Units.map (algebraMap ℝ (Module.End ℝ (ℝ ⊗[ℝ] ℝ))).toMonoidHom (Units.mk0 _ ht)
  have hg : LinearMap.GeneralLinearGroup.coord ℝ g (i, i) = max B 0 + 1 := by
    simp [g, LinearMap.GeneralLinearGroup.coord, Module.algebraMap_end_apply]
  have hmem := hB ⟨_, ⟨⟨g, by
    simp [realGeneralLinear, LinearMap.GeneralLinearGroup.AlgebraicSubgroup.points,
    LinearMap.GeneralLinearGroup.zeroLocus]⟩, rfl⟩, hg⟩
  linarith [le_max_left B 0]

/-- Characterisation: `SO(V)` over `ℝ` is compact for every finite-dimensional `V`: its points are
the orthogonal matrices of determinant one, a closed set with entries in `[-1, 1]`.
Catalogue: nt-def-compact-algebraic-group-over-r. -/
theorem isRealCompact_realSO : (realSO V).IsRealCompact := by
  rw [LinearMap.GeneralLinearGroup.AlgebraicSubgroup.IsRealCompact, range_coord_realSO]
  exact isCompact_soSet V

/-- Test (the `U(1)` half): `SO(2) ⊆ GL(ℝ²)`, with `SO(2)(ℝ) ≅ U(1)` the circle, is compact, and
it is infinite (a compact group of positive dimension; fails if compactness were finiteness of
`G(ℝ)`, or if only the trivial group were compact).
Catalogue: nt-def-compact-algebraic-group-over-r. -/
theorem isRealCompact_so2_and_infinite : (realSO (Fin 2 → ℝ)).IsRealCompact ∧
    ((realSO (Fin 2 → ℝ)).points ℝ :
      Set (LinearMap.GeneralLinearGroup ℝ (ℝ ⊗[ℝ] (Fin 2 → ℝ)))).Infinite := by
  refine ⟨isRealCompact_realSO _, fun hfin => infinite_soSet_fin_two ?_⟩
  rw [← range_coord_realSO]
  refine (hfin.image fun g => LinearMap.GeneralLinearGroup.coord ℝ g).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨g.1, g.2, rfl⟩

/-- The identity automorphism is neat (its only eigenvalue is `1`).
Catalogue: nt-def-neat-element-neat-subgroup-of-an-algebraic-group. -/
theorem isNeat_one {k V : Type*} [Field k] [Algebra k ℂ] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] : (1 : LinearMap.GeneralLinearGroup k V).IsNeat := by
  intro z hz _
  refine Subgroup.mem_bot.mp ((Subgroup.closure_le _).mpr (fun u hu => ?_) hz)
  simp only [Set.mem_ofPred_eq, Units.val_one, LinearMap.charpoly_one, map_pow, map_sub,
    Polynomial.aeval_X, map_one] at hu
  exact Subgroup.mem_bot.mpr (Units.ext (sub_eq_zero.mp (pow_eq_zero_iff'.mp hu).1))

/-- `-1` on `ℚ¹`, a nontrivial automorphism of finite order, is not neat.
Catalogue: nt-def-neat-element-neat-subgroup-of-an-algebraic-group. -/
theorem not_isNeat_neg_one : ¬ (Matrix.GeneralLinearGroup.toLin (-1 : GL (Fin 1) ℚ)).IsNeat := by
  intro h
  have hr := aeval_charpoly_eq_zero
    ((Matrix.GeneralLinearGroup.toLin (-1 : GL (Fin 1) ℚ)) : Module.End ℚ (Fin 1 → ℚ)) (-1)
    (fun _ => 1) (fun h => one_ne_zero (congrFun h 0)) (by
      ext i; simp [Matrix.GeneralLinearGroup.coe_toLin])
  refine neg_one_units.2 (h _ (Subgroup.subset_closure ?_) neg_one_units.1)
  simpa using hr

/-- Non-instance: `diag(2, -2)` has infinite order and neither eigenvalue is a root of unity, yet
it is not neat: `-2 · 2⁻¹ = -1` (fails if only the eigenvalues, not the group they generate, were
tested).
Catalogue: nt-def-neat-element-neat-subgroup-of-an-algebraic-group. -/
theorem not_isNeat_diagTwoNegTwo : ¬ (Matrix.GeneralLinearGroup.toLin diagTwoNegTwo).IsNeat := by
  intro h
  have r2 := aeval_charpoly_eq_zero
    ((Matrix.GeneralLinearGroup.toLin diagTwoNegTwo) : Module.End ℚ (Fin 2 → ℚ)) 2
    (Pi.single (0 : Fin 2) (1 : ℚ)) (fun h => by simpa using congrFun h 0) (by
      ext i; fin_cases i <;> simp [Matrix.GeneralLinearGroup.coe_toLin, diagTwoNegTwo,
        Matrix.mulVec_diagonal])
  have rm2 := aeval_charpoly_eq_zero
    ((Matrix.GeneralLinearGroup.toLin diagTwoNegTwo) : Module.End ℚ (Fin 2 → ℚ)) (-2)
    (Pi.single (1 : Fin 2) (1 : ℚ)) (fun h => by simpa using congrFun h 1) (by
      ext i; fin_cases i <;> simp [Matrix.GeneralLinearGroup.coe_toLin, diagTwoNegTwo,
        Matrix.mulVec_diagonal])
  have key : Units.mk0 (-2 : ℂ) (by norm_num) * (Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ = -1 :=
    Units.ext (by simp)
  let S : Set ℂˣ := {u | Polynomial.aeval (u : ℂ)
    ((Matrix.GeneralLinearGroup.toLin diagTwoNegTwo) : Module.End ℚ (Fin 2 → ℚ)).charpoly = 0}
  have hm2 : Units.mk0 (-2 : ℂ) (by norm_num) ∈ S := by simpa [S] using rm2
  have h2 : Units.mk0 (2 : ℂ) two_ne_zero ∈ S := by simpa [S] using r2
  have hmem : Units.mk0 (-2 : ℂ) (by norm_num) * (Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ ∈
      Subgroup.closure S :=
    Subgroup.mul_mem _ (Subgroup.subset_closure hm2)
      (Subgroup.inv_mem _ (Subgroup.subset_closure h2))
  rw [key] at hmem
  exact neg_one_units.2 (h _ hmem neg_one_units.1)

/-- Degenerate case: the trivial subgroup of `GL_n(ℚ)` is neat.
Catalogue: nt-def-neat-element-neat-subgroup-of-an-algebraic-group. -/
theorem isNeatSubgroup_bot (n : ℕ) : (generalLinear n).IsNeatSubgroup ⊥ :=
  ⟨bot_le, fun g hg => by rw [Subgroup.mem_bot.mp hg, map_one]; exact isNeat_one⟩

/-- Non-instance: `GL₁(ℚ) = ℚˣ` is not a neat subgroup of itself, as it contains `-1` (fails if one
neat element sufficed).
Catalogue: nt-def-neat-element-neat-subgroup-of-an-algebraic-group. -/
theorem not_isNeatSubgroup_top : ¬ (generalLinear 1).IsNeatSubgroup ⊤ :=
  fun h => not_isNeat_neg_one (h.2 _ (Subgroup.mem_top _))

/-- Test (`π₁(GL₂) ≅ ℤ`): the class of `(a, b) ∈ X_*(T) = ℤ²` in `π₁(GL₂)` vanishes iff
`a + b = 0`, so `(a, b) ↦ a + b` identifies `π₁(GL₂)` with `ℤ`.
Catalogue: nt-def-borovoi-fundamental-group. -/
theorem gl2_fundamentalGroup_mk_eq_zero_iff (a b : ℤ) :
    (Submodule.Quotient.mk (a, b) : GL2.gl2Datum.FundamentalGroup) = 0 ↔ a + b = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · intro h
    have hle : Submodule.span ℤ (Set.range GL2.gl2Datum.coroot) ≤
        LinearMap.ker (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      cases i <;> (simp [GL2.gl2Datum]; rfl)
    simpa using hle h
  · intro h
    obtain rfl : b = -a := by omega
    have hc : GL2.gl2Datum.coroot true = (1, -1) := rfl
    have : ((a, -a) : ℤ × ℤ) = a • GL2.gl2Datum.coroot true := by
      rw [hc, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, mul_neg, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨true, rfl⟩)

/-- Degenerate case: for a torus (no coroots) `π₁ = X_*`; here `X_*(𝔾_m) = ℤ`.
Catalogue: nt-def-borovoi-fundamental-group. -/
theorem torus_fundamentalGroup_mk_eq_zero_iff (x : ℤ) :
    (Submodule.Quotient.mk x : (emptyPairing ℤ).FundamentalGroup) = 0 ↔ x = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, Set.range_eq_empty, Submodule.span_empty,
    Submodule.mem_bot]

/-- Complex conjugation (`-1 ∈ ℤˣ`) acts on `π₁(U(1)) = ℤ` by `-1`, nontrivially.
Catalogue: nt-def-borovoi-fundamental-group. -/
theorem fundamentalGroupRep_units_ne :
    (emptyPairing ℤ).fundamentalGroupRep unitsRep (fun _ i => i.elim) (-1)
      (Submodule.Quotient.mk 1) ≠ Submodule.Quotient.mk 1 := by
  change Submodule.Quotient.mk (unitsRep (-1) 1) ≠ _
  rw [Ne, Submodule.Quotient.eq, Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
  simp [unitsRep]

/-- Agreement: the action on `π₁` is Mathlib's `Representation.quotient` of the action on `X_*`
(fails for the trivial action).
Catalogue: nt-def-borovoi-fundamental-group. -/
theorem fundamentalGroupRep_eq_quotient :
    (emptyPairing ℤ).fundamentalGroupRep unitsRep (fun _ i => i.elim) =
      Representation.quotient unitsRep _ fun σ => Submodule.span_le.mpr (by
        rw [Set.range_eq_empty]; exact Set.empty_subset _) := rfl

open AlgebraicGroup.Sanity in
/-- On the split torus `𝔾_m` (no roots, `W = 1`, `-w₀ = -1`), inversion `t ↦ t⁻¹` is the
Chevalley involution.
Catalogue: nt-def-chevalley-involution. -/
theorem isPinnedChevalleyInvolution_torusInv : torusPinning.IsPinnedChevalleyInvolution torusInv :=
  ⟨AddEquiv.neg ℤ, isPinnedAut_torusInv, 1, Subgroup.one_mem _, fun _ => rfl⟩

open AlgebraicGroup.Sanity in
/-- Non-instance: the identity of `𝔾_m` is not its Chevalley involution (fails if the sign in
`-w₀` were dropped, or any pinned automorphism were allowed).
Catalogue: nt-def-chevalley-involution. -/
theorem not_isPinnedChevalleyInvolution_one : ¬ torusPinning.IsPinnedChevalleyInvolution 1 := by
  rintro ⟨φ, hφ, w, hw, hφw⟩
  have hW : (splitTorus ℝ).rootDatum.weylGroup = ⊥ := by
    rw [RootPairing.weylGroup, Set.range_eq_empty, Subgroup.closure_empty]
  rw [hW, Subgroup.mem_bot] at hw
  subst hw
  have h2 := (hφw 1).symm.trans (eq_of_isPinnedAut_one torusPinning hφ 1)
  exact absurd h2 (show -(1 : ℤ) ≠ 1 by decide)

open GL2 in
/-- Test (a group with roots, `w₀ = s ≠ 1`): the pinned Chevalley involution of `GL₂` with its
standard pinning is `g ↦ J (gᵀ)⁻¹ J⁻¹ = det(g)⁻¹ g`, `J = [[0, 1], [-1, 0]]`: it fixes
`u_α(y) = [[1, y], [0, 1]]` and acts on `X^*(T)` by `-s = -w₀`, `(a, b) ↦ (-b, -a)` (fails if `φ`
were `w₀` or `-1`, which no pinned automorphism of `GL₂` has).
Catalogue: nt-def-chevalley-involution. -/
theorem isPinnedChevalleyInvolution_gl2 {k : Type} [CommRing k] [IsDomain k] :
    (gl2Pinning (k := k)).IsPinnedChevalleyInvolution chevalleyAutGL2 :=
  ⟨negReflGL2, isPinnedAut_chevalleyAutGL2, DualityInvolutionSanity.sGL2,
    RootPairing.reflection_mem_weylGroup gl2Datum true, fun _ => rfl⟩

open GL2 in
/-- Non-instance (over the non-trivial Weyl group): the identity of `GL₂` is not its pinned
Chevalley involution, since `-w₀ ≠ 1` on `X^*(T)`: every `w ∈ W` fixes `det = e₁ + e₂`, so
`e₁ + e₂ = -w(e₁ + e₂)` fails (fails if the sign in `-w₀` were dropped).
Catalogue: nt-def-chevalley-involution. -/
theorem not_isPinnedChevalleyInvolution_one_gl2 {k : Type} [Field k] :
    ¬ (gl2Pinning (k := k)).IsPinnedChevalleyInvolution 1 := by
  rintro ⟨φ, hφ, w, hw, h⟩
  have h2 := h (e₁ + e₂)
  rw [AlgebraicGroup.Sanity.eq_of_isPinnedAut_one gl2Pinning hφ (e₁ + e₂)] at h2
  have h3 : (w : gl2Datum.Aut).toHom.weightMap (e₁ + e₂) = e₁ + e₂ := weyl_smul_det_gl2 hw
  rw [h3] at h2
  have := LinearMap.congr_fun h2 (1, 0)
  simp at this

end ReductiveCoweightSanity
