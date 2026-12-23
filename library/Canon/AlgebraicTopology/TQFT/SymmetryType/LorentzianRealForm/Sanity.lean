/-
Tests for Lorentzian real forms.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.LorentzianRealForm
import Canon.Lemmas.SymmetryType.CircleCover
import Canon.Lemmas.SymmetryType.Consequences
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for Lorentzian real forms

Explicit Lorentz matrices and Wick rotations for `n = 2`, the Lie algebras of the complex
orthogonal group and of the trivial group, real forms and groups that are not real forms,
holomorphic and non-holomorphic maps, complex conjugations, and Lorentzian real forms: the standard
ones of `SO(n)` and `O(n)`, the one of `SO(n)` in `SO(n, ℂ)`, the one of the covering of `SO(2)` by
`Spin(2)`, one of a finite group with a kernel, and what every Lorentzian real form satisfies.  The
threefold covering of `SO(2)` has none.
-/

namespace SymmetryType.LorentzSanity

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### The Lorentz form, orthochronous Lorentz matrices, Wick rotation -/

/-- For `n = 2` the Lorentz form is `diag(1, -1)`. -/
theorem lorentzForm_two : lorentzForm 2 = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lorentzForm]

/-- For `n = 2` the matrix `W` is `diag(i, 1)`. -/
theorem wickRotation_two : wickRotation 2 = !![Complex.I, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wickRotation]

/-- The identity matrix of size `2` is an orthochronous Lorentz matrix. -/
theorem one_mem_orthochronousLorentz_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthochronousLorentz 2 :=
  one_mem_orthochronousLorentz 2

/-- The boost of rapidity `log 3`, with `cosh = 5/3` and `sinh = 4/3`, is an orthochronous Lorentz
matrix. -/
theorem boost_mem_orthochronousLorentz :
    (!![5 / 3, 4 / 3; 4 / 3, 5 / 3] : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthochronousLorentz 2 := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [lorentzForm_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · obtain rfl : i = 0 := Fin.ext hi
    norm_num

/-- The reflection of space `diag(1, -1)` is an orthochronous Lorentz matrix. -/
theorem spaceReflection_mem_orthochronousLorentz :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthochronousLorentz 2 := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [lorentzForm_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · obtain rfl : i = 0 := Fin.ext hi
    norm_num

/-- The reversal of time `diag(-1, 1)` preserves the Lorentz form but is not orthochronous. -/
theorem timeReversal_notMem_orthochronousLorentz :
    (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ∉ orthochronousLorentz 2 := by
  intro h
  have h0 := h.2 0 rfl
  norm_num at h0

/-- The Euclidean rotation with `cos = 3/5` and `sin = 4/5` does not preserve the Lorentz form. -/
theorem rotation_notMem_orthochronousLorentz :
    (!![3 / 5, -4 / 5; 4 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℝ) ∉ orthochronousLorentz 2 := by
  intro h
  have h0 := congrFun (congrFun h.1 0) 0
  rw [lorentzForm_two] at h0
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h0

/-- The Wick rotation of the boost with `cosh = 5/3` and `sinh = 4/3`: the off-diagonal entries
become `±(4/3) i`. -/
theorem wickRotate_boost :
    wickRotate 2 !![5 / 3, 4 / 3; 4 / 3, 5 / 3] =
      !![5 / 3, 4 / 3 * Complex.I; -(4 / 3) * Complex.I, 5 / 3] := by
  have hW : (wickRotation 2)⁻¹ = !![-Complex.I, 0; 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [wickRotation_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [wickRotate, hW, wickRotation_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Matrix.map_apply]
  · rw [mul_assoc, mul_comm Complex.I (5 / 3 * Complex.I), mul_assoc, Complex.I_mul_I]
    ring
  · ring

/-- The orthochronous Lorentz matrices are closed under products. -/
theorem mul_mem_orthochronousLorentz' {n : ℕ} {Λ Λ' : Matrix (Fin n) (Fin n) ℝ}
    (h : Λ ∈ orthochronousLorentz n) (h' : Λ' ∈ orthochronousLorentz n) :
    Λ * Λ' ∈ orthochronousLorentz n :=
  mul_mem_orthochronousLorentz h h'

/-- Every orthochronous Lorentz matrix has an orthochronous inverse. -/
theorem exists_mul_eq_one_of_mem_orthochronousLorentz {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℝ}
    (h : Λ ∈ orthochronousLorentz n) : ∃ Λ' ∈ orthochronousLorentz n, Λ * Λ' = 1 :=
  ⟨_, inv_mem_orthochronousLorentz h, mul_inv_of_mem_orthochronousLorentz h⟩

/-- The orthochronous Lorentz matrices form a closed set. -/
theorem isClosed_orthochronousLorentz' (n : ℕ) : IsClosed (orthochronousLorentz n) :=
  isClosed_orthochronousLorentz n

/-- The entry in row and column `0` of an orthochronous Lorentz matrix is at least `1`. -/
theorem one_le_apply_zero_of_mem_orthochronousLorentz {n : ℕ}
    {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (h : Λ ∈ orthochronousLorentz (n + 1)) :
    1 ≤ Λ 0 0 := by
  have h1 := LorentzMatrix.one_le_sq_apply_zero (lorentzForm_eq (n + 1)) h.1 (i := 0) rfl
  have h2 := h.2 0 rfl
  nlinarith

/-- For `n = 1` the only orthochronous Lorentz matrix is the identity. -/
theorem orthochronousLorentz_one : orthochronousLorentz 1 = {1} := by
  ext Λ
  constructor
  · intro h
    have h1 := congrFun (congrFun h.1 0) 0
    have h2 := h.2 0 rfl
    simp only [lorentzForm, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, transpose_apply, diagonal_apply_eq, Fin.val_zero, if_true,
      mul_one] at h1
    have h3 : Λ 0 0 = 1 := by nlinarith
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h3, one_apply_eq]
  · rintro rfl
    exact one_mem_orthochronousLorentz 1

/-- The Wick rotation is multiplicative and takes the identity to the identity. -/
theorem wickRotate_mul_and_one {n : ℕ} (Λ Λ' : Matrix (Fin n) (Fin n) ℝ) :
    wickRotate n (Λ * Λ') = wickRotate n Λ * wickRotate n Λ' ∧ wickRotate n 1 = 1 :=
  ⟨wickRotate_mul Λ Λ', wickRotate_one n⟩

/-- The Wick rotation is injective. -/
theorem wickRotate_injective' (n : ℕ) : Function.Injective (wickRotate n) :=
  wickRotate_injective n

/-- The Wick rotation of an orthochronous Lorentz matrix is a complex orthogonal matrix. -/
theorem wickRotate_mul_transpose' {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℝ}
    (h : Λ ∈ orthochronousLorentz n) : wickRotate n Λ * (wickRotate n Λ)ᵀ = 1 :=
  wickRotate_mul_transpose h

/-! ### The complex orthogonal group -/

/-- The complex orthogonal group is closed in `GL(n, ℂ)`. -/
theorem isClosed_complexOrthogonalGroup' (n : ℕ) :
    IsClosed (complexOrthogonalGroup n : Set (GL (Fin n) ℂ)) :=
  isClosed_complexOrthogonalGroup n

/-- A real orthogonal matrix is a complex orthogonal matrix. -/
theorem mem_complexOrthogonalGroup_of_real {n : ℕ} (A : orthogonalGroup (Fin n) ℝ)
    (g : GL (Fin n) ℂ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ) = (A : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℂ)) :
    g ∈ complexOrthogonalGroup n := by
  have h := coe_complexify (MonoidHom.id (orthogonalGroup (Fin n) ℝ)) A
  have hg' : g = (complexify (MonoidHom.id (orthogonalGroup (Fin n) ℝ)) A : GL (Fin n) ℂ) :=
    Units.ext (hg.trans h.symm)
  rw [hg']
  exact (complexify (MonoidHom.id (orthogonalGroup (Fin n) ℝ)) A).2

/-- The Wick rotation of an orthochronous Lorentz matrix is a matrix of the complex orthogonal
group. -/
theorem exists_mem_complexOrthogonalGroup_eq_wickRotate {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℝ}
    (h : Λ ∈ orthochronousLorentz n) :
    ∃ g ∈ complexOrthogonalGroup n, (g : Matrix (Fin n) (Fin n) ℂ) = wickRotate n Λ :=
  have h1 := wickRotate_mul_transpose h
  ⟨⟨wickRotate n Λ, (wickRotate n Λ)ᵀ, h1, mul_eq_one_comm.mp h1⟩, h1, rfl⟩

/-- The complex orthogonal group is not contained in the unitary group: it has a matrix with the
entry `5/3`, the Wick rotation of a boost. -/
theorem exists_mem_complexOrthogonalGroup_apply_eq :
    ∃ g ∈ complexOrthogonalGroup 2, (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 5 / 3 := by
  obtain ⟨g, hg, hgΛ⟩ :=
    exists_mem_complexOrthogonalGroup_eq_wickRotate boost_mem_orthochronousLorentz
  refine ⟨g, hg, ?_⟩
  rw [hgΛ, wickRotate_boost]
  rfl

/-- The unitary matrix `(i)` of size `1` is not complex orthogonal: `i · i = -1`. -/
theorem notMem_complexOrthogonalGroup_of_apply_eq_I (g : GL (Fin 1) ℂ)
    (hg : (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = Complex.I) : g ∉ complexOrthogonalGroup 1 := by
  intro h
  have h1 := congrFun (congrFun ((mem_complexOrthogonalGroup_iff g).mp h) 0) 0
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    transpose_apply, hg, Complex.I_mul_I, one_apply_eq] at h1
  norm_num at h1

/-! ### Lie algebras of groups of matrices -/

/-- The Lie algebra of the complex orthogonal group is the space of the skew-symmetric
matrices. -/
theorem mem_matrixLieAlgebra_complexOrthogonalGroup {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ matrixLieAlgebra (complexOrthogonalGroup n) ↔ Xᵀ = -X :=
  mem_matrixLieAlgebra_complexOrthogonalGroup_iff X

/-- The Lie algebra of the trivial group is zero. -/
theorem matrixLieAlgebra_bot {N : ℕ} :
    matrixLieAlgebra (⊥ : Subgroup (GL (Fin N) ℂ)) = {0} := by
  ext X
  rw [mem_matrixLieAlgebra_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    refine LorentzMatrix.eq_zero_of_exp_smul_mem_finite (Set.finite_singleton 1) fun t => ?_
    obtain ⟨g, hg, hgt⟩ := h t
    rw [Set.mem_singleton_iff, ← hgt, Subgroup.mem_bot.mp hg, Units.val_one]
  · rintro rfl t
    exact ⟨1, Subgroup.mem_bot.mpr rfl, by rw [smul_zero, NormedSpace.exp_zero, Units.val_one]⟩

/-- The Lie algebra of `GL(N, ℂ)` is the space of all matrices. -/
theorem matrixLieAlgebra_top {N : ℕ} :
    matrixLieAlgebra (⊤ : Subgroup (GL (Fin N) ℂ)) = Set.univ := by
  ext X
  rw [mem_matrixLieAlgebra_iff]
  refine ⟨fun _ => Set.mem_univ X, fun _ t => ?_⟩
  obtain ⟨g, hg⟩ := Matrix.isUnit_exp (t • X)
  exact ⟨g, Subgroup.mem_top g, hg⟩

/-! ### Real forms -/

/-- The group `GL(1, ℂ)` is not a real form of itself: its Lie algebra `𝔰` meets `i 𝔰`. -/
theorem not_isRealForm_top : ¬IsRealForm (⊤ : Subgroup (⊤ : Subgroup (GL (Fin 1) ℂ))) := by
  rintro ⟨-, h, -⟩
  have h1 : ∀ X : Matrix (Fin 1) (Fin 1) ℂ, X ∈ matrixLieAlgebra
      ((⊤ : Subgroup (⊤ : Subgroup (GL (Fin 1) ℂ))).map (⊤ : Subgroup (GL (Fin 1) ℂ)).subtype) := by
    intro X
    rw [mem_matrixLieAlgebra_map_subtype_iff]
    intro t
    obtain ⟨g, hg⟩ := Matrix.isUnit_exp (t • X)
    exact ⟨⟨g, Subgroup.mem_top g⟩, Subgroup.mem_top _, hg⟩
  exact one_ne_zero (h 1 (h1 1) (h1 _))

/-- The trivial group is not a real form of `GL(1, ℂ)`: its Lie algebra is zero. -/
theorem not_isRealForm_bot : ¬IsRealForm (⊥ : Subgroup (⊤ : Subgroup (GL (Fin 1) ℂ))) := by
  rintro ⟨-, -, h⟩
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ matrixLieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) := by
    rw [matrixLieAlgebra_top]
    exact Set.mem_univ _
  obtain ⟨X₁, hX₁, X₂, hX₂, h12⟩ := (h 1).mp h1
  rw [Subgroup.map_bot, matrixLieAlgebra_bot, Set.mem_singleton_iff] at hX₁ hX₂
  rw [hX₁, hX₂, smul_zero, add_zero] at h12
  exact one_ne_zero h12

/-- A real form is closed: the matrices of `GL(1, ℂ)` whose entry has rational modulus form a
group whose Lie algebra is that of the circle, and they are no real form, since they are dense. -/
theorem not_isRealForm_of_rat_norm (S : Subgroup (⊤ : Subgroup (GL (Fin 1) ℂ)))
    (hS : ∀ g : (⊤ : Subgroup (GL (Fin 1) ℂ)), g ∈ S ↔
      ∃ q : ℚ, ‖((g : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ = q) :
    ¬IsRealForm S := by
  rintro ⟨hc, -⟩
  let φ : {x : ℝ // 0 < x} → (⊤ : Subgroup (GL (Fin 1) ℂ)) := fun x =>
    ⟨Units.map (Matrix.scalar (Fin 1)).toMonoidHom
      (Units.mk0 (x.1 : ℂ) (Complex.ofReal_ne_zero.mpr x.2.ne')), Subgroup.mem_top _⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
    · exact (continuous_pi fun _ =>
        Complex.continuous_ofReal.comp continuous_subtype_val).matrix_diagonal
    · exact (continuous_pi fun _ => (Complex.continuous_ofReal.comp continuous_subtype_val).inv₀
        fun x : {x : ℝ // 0 < x} => Complex.ofReal_ne_zero.mpr x.2.ne').matrix_diagonal
  have hmem : ∀ x, φ x ∈ S ↔ ∃ q : ℚ, x.1 = q := by
    intro x
    rw [hS]
    have h : ((φ x : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (x.1 : ℂ) := rfl
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos x.2]
  have hall : (⟨√2, by positivity⟩ : {x : ℝ // 0 < x}) ∈ φ ⁻¹' (S : Set _) := by
    rw [← (hc.preimage hφ).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (lt_add_of_pos_right (√2) hε)
    refine ⟨⟨q, lt_trans (by positivity) hq₁⟩, (hmem _).mpr ⟨q, rfl⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  obtain ⟨q, hq⟩ := (hmem _).mp hall
  exact irrational_sqrt_two ⟨q, hq.symm⟩

/-- The Lie algebra of a finite group of matrices is zero. -/
theorem matrixLieAlgebra_of_finite {N : ℕ} (S : Subgroup (GL (Fin N) ℂ)) [Finite S] :
    matrixLieAlgebra S = {0} := by
  ext X
  rw [mem_matrixLieAlgebra_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    refine LorentzMatrix.eq_zero_of_exp_smul_mem_finite
      (Set.finite_range fun g : S => ((g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) fun t => ?_
    obtain ⟨g, hg, hgt⟩ := h t
    exact ⟨⟨g, hg⟩, hgt⟩
  · rintro rfl t
    exact ⟨1, one_mem S, by rw [smul_zero, NormedSpace.exp_zero, Units.val_one]⟩

/-- A finite group of matrices is a real form of itself. -/
theorem isRealForm_top_of_finite {N : ℕ} (G : Subgroup (GL (Fin N) ℂ)) [Finite G] :
    IsRealForm (⊤ : Subgroup G) := by
  have h0 : ∀ X, X ∈ matrixLieAlgebra ((⊤ : Subgroup G).map G.subtype) ↔ X = 0 := by
    intro X
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype, matrixLieAlgebra_of_finite,
      Set.mem_singleton_iff]
  refine ⟨isClosed_univ, fun X hX _ => (h0 X).mp hX, fun X => ?_⟩
  rw [matrixLieAlgebra_of_finite, Set.mem_singleton_iff]
  constructor
  · rintro rfl
    exact ⟨0, (h0 0).mpr rfl, 0, (h0 0).mpr rfl, by rw [smul_zero, add_zero]⟩
  · rintro ⟨X₁, hX₁, X₂, hX₂, rfl⟩
    rw [(h0 X₁).mp hX₁, (h0 X₂).mp hX₂, smul_zero, add_zero]

/-- The real orthogonal matrices form a real form of the complex orthogonal group. -/
theorem isRealForm_range_complexify (n : ℕ) :
    IsRealForm (complexify (MonoidHom.id (orthogonalGroup (Fin n) ℝ))).range :=
  haveI := compactSpace_orthogonalGroup n
  (LorentzianRealForm.standard (MonoidHom.id (orthogonalGroup (Fin n) ℝ)) continuous_id
    Function.injective_id fun A hA =>
      ⟨⟨A, (mem_specialOrthogonalGroup_iff.mp hA).1⟩, rfl⟩).isRealForm_range_incl

/-- The Wick rotations of the orthochronous Lorentz matrices form a real form of the complex
orthogonal group. -/
theorem isRealForm_wickLorentzSubgroup' (n : ℕ) : IsRealForm (wickLorentzSubgroup n) :=
  isRealForm_wickLorentzSubgroup n

/-- The Lie algebra of a group with a real form is stable under multiplication by `i`. -/
theorem smul_I_mem_matrixLieAlgebra_of_isRealForm {N : ℕ} {G : Subgroup (GL (Fin N) ℂ)}
    {S : Subgroup G} (hS : IsRealForm S) {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : X ∈ matrixLieAlgebra G) : Complex.I • X ∈ matrixLieAlgebra G :=
  hS.smul_I_mem hX

/-! ### Holomorphic maps -/

/-- The inclusion of a group of matrices in the space of matrices is holomorphic. -/
theorem isHolomorphic_coe {N : ℕ} (G : Subgroup (GL (Fin N) ℂ)) :
    IsHolomorphic G fun g => ((g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) :=
  ⟨Set.univ, id, isOpen_univ, differentiableOn_id, fun _ => ⟨Set.mem_univ _, rfl⟩⟩

/-- A constant map is holomorphic. -/
theorem isHolomorphic_const {N n : ℕ} (G : Subgroup (GL (Fin N) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) : IsHolomorphic G fun _ => A :=
  ⟨Set.univ, fun _ => A, isOpen_univ, differentiableOn_const A, fun _ => ⟨Set.mem_univ _, rfl⟩⟩

/-- The inversion `g ↦ g⁻¹` of `GL(N, ℂ)` is holomorphic: it is complex differentiable on the
open set of the invertible matrices, not on the space of all matrices. -/
theorem isHolomorphic_inv {N : ℕ} :
    IsHolomorphic (⊤ : Subgroup (GL (Fin N) ℂ)) fun g =>
      (((g : GL (Fin N) ℂ)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := by
  refine ⟨{A | IsUnit A}, Ring.inverse, Units.isOpen, fun A hA =>
    (differentiableAt_inverse hA).differentiableWithinAt, fun g => ⟨g.1.isUnit, ?_⟩⟩
  exact Ring.inverse_unit g.1

/-- The complex conjugation is not complex differentiable. -/
theorem not_differentiableAt_conj : ¬DifferentiableAt ℂ (starRingEnd ℂ : ℂ → ℂ) 1 := by
  intro hc
  have h1 := hc.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (starRingEnd ℂ : ℂ → ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) 1 :=
    Complex.conjCLE.hasFDerivAt
  have h3 := h1.unique h2
  have h4 : (fderiv ℂ (starRingEnd ℂ : ℂ → ℂ) 1) Complex.I = -Complex.I := by
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) h3
    simpa using this
  have h5 : (fderiv ℂ (starRingEnd ℂ : ℂ → ℂ) 1) 1 = 1 := by
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h3
    simpa using this
  have h6 : (fderiv ℂ (starRingEnd ℂ : ℂ → ℂ) 1) Complex.I = Complex.I := by
    have := (fderiv ℂ (starRingEnd ℂ : ℂ → ℂ) 1).map_smul Complex.I 1
    rwa [h5, smul_eq_mul, mul_one] at this
  rw [h6] at h4
  have h7 : (2 : ℂ) * Complex.I = 0 := by linear_combination h4
  simp at h7

/-- The complex conjugation of the entry of an invertible matrix of size `1` is not
holomorphic. -/
theorem not_isHolomorphic_conj :
    ¬IsHolomorphic (⊤ : Subgroup (GL (Fin 1) ℂ)) fun g =>
      ((g : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).map (starRingEnd ℂ) := by
  rintro ⟨U, F, hU, hF, hFG⟩
  have h1U : (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ U := (hFG 1).1
  have hFd : DifferentiableAt ℂ F ((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    rw [one_smul]
    exact hF.differentiableAt (hU.mem_nhds h1U)
  have hφ : DifferentiableAt ℂ (fun z : ℂ => z • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 1 :=
    differentiableAt_id.smul_const _
  have hψ : DifferentiableAt ℂ
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ (0 : Fin 1) (0 : Fin 1)))
      (F ((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) :=
    ContinuousLinearMap.differentiableAt _
  have hcomp := hψ.comp (1 : ℂ) (hFd.comp (1 : ℂ) hφ)
  refine not_differentiableAt_conj (hcomp.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with z hz
  have hu : (z • (1 : Matrix (Fin 1) (Fin 1) ℂ)) * (z⁻¹ • 1) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hz, one_smul, Matrix.mul_one]
  have hu' : (z⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ)) * (z • 1) = 1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hz, one_smul, Matrix.mul_one]
  have hz' := (hFG ⟨⟨z • 1, z⁻¹ • 1, hu, hu'⟩, Subgroup.mem_top _⟩).2
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply]
  rw [hz']
  simp

/-! ### Complex conjugations -/

/-- The complex conjugation of the entries is a complex conjugation of `GL(N, ℂ)`. -/
theorem exists_isConjugation_map_conj (N : ℕ) :
    ∃ σ : (⊤ : Subgroup (GL (Fin N) ℂ)) →* (⊤ : Subgroup (GL (Fin N) ℂ)), IsConjugation σ ∧
      ∀ g, ((σ g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
        ((g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).map (starRingEnd ℂ) :=
  ⟨conjEnd 1 fun _ _ => Subgroup.mem_top _,
    isConjugation_conjEnd _ _ fun g _ => by rw [map_one, one_mul]; exact Commute.one_left g,
    fun g => by rw [coe_conjEnd, one_mul, inv_one, mul_one]; rfl⟩

/-- The identity of `GL(1, ℂ)` is not a complex conjugation: it is holomorphic. -/
theorem not_isConjugation_id :
    ¬IsConjugation (MonoidHom.id (⊤ : Subgroup (GL (Fin 1) ℂ))) :=
  fun h => not_isHolomorphic_conj h.2

/-- The trivial endomorphism of `GL(1, ℂ)` is not a complex conjugation: it is no involution. -/
theorem not_isConjugation_one :
    ¬IsConjugation (1 : (⊤ : Subgroup (GL (Fin 1) ℂ)) →* (⊤ : Subgroup (GL (Fin 1) ℂ))) := by
  intro h
  have h1 := congrArg (fun g : (⊤ : Subgroup (GL (Fin 1) ℂ)) =>
    ((g : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0) (h.1 ⟨-1, Subgroup.mem_top _⟩)
  have h2 : (1 : ℂ) = -1 := by simpa using h1
  norm_num at h2

/-- A complex conjugation of `O(n, ℂ)` fixes the Wick rotations of the orthochronous Lorentz
matrices. -/
theorem exists_isConjugation_wickLorentzSubgroup (n : ℕ) :
    ∃ σ : complexOrthogonalGroup n →* complexOrthogonalGroup n, IsConjugation σ ∧
      ∀ g ∈ wickLorentzSubgroup n, σ g = g :=
  ⟨wickConj n, isConjugation_wickConj n, fun _ => wickConj_eq_of_mem⟩

/-! ### Lorentzian real forms -/

/-- The inclusion of `SO(n)` in `O(n)` has a Lorentzian real form. -/
theorem nonempty_lorentzianRealForm_special (n : ℕ) :
    Nonempty (LorentzianRealForm (specialOrthogonalGroup.toOrthogonalGroup n)) :=
  haveI := compactSpace_specialOrthogonalGroup n
  nonempty_lorentzianRealForm _ (specialOrthogonalGroup.continuous_toOrthogonalGroup n)
    (specialOrthogonalGroup.toOrthogonalGroup_injective n) fun A hA => ⟨⟨A, hA⟩, rfl⟩

/-- A subgroup `K` of `G` that contains the squares of `G` has the Lie algebra of `G`, and a real
form of `G` meets it in a real form of `K`. -/
theorem isRealForm_comap_inclusion {N : ℕ} {G K : Subgroup (GL (Fin N) ℂ)} (hK : K ≤ G)
    (hsq : ∀ g ∈ G, g * g ∈ K) {S : Subgroup G} (hS : IsRealForm S) :
    IsRealForm (S.comap (Subgroup.inclusion hK)) := by
  have h1 : matrixLieAlgebra K = matrixLieAlgebra G := by
    ext X
    simp only [mem_matrixLieAlgebra_iff]
    refine ⟨fun h t => let ⟨g, hg, hgt⟩ := h t; ⟨g, hK hg, hgt⟩, fun h t => ?_⟩
    obtain ⟨g, hg, hgt⟩ := h (t / 2)
    exact ⟨g * g, hsq g hg, by rw [Units.val_mul, hgt, ← LorentzMatrix.exp_smul_eq_mul_self]⟩
  have h2 : matrixLieAlgebra ((S.comap (Subgroup.inclusion hK)).map K.subtype) =
      matrixLieAlgebra (S.map G.subtype) := by
    ext X
    simp only [mem_matrixLieAlgebra_map_subtype_iff]
    refine ⟨fun h t => let ⟨g, hg, hgt⟩ := h t; ⟨_, hg, hgt⟩, fun h t => ?_⟩
    obtain ⟨g, hg, hgt⟩ := h (t / 2)
    refine ⟨⟨g * g, hsq g g.2⟩, mul_mem hg hg, ?_⟩
    rw [LorentzMatrix.exp_smul_eq_mul_self, ← hgt]
    rfl
  rw [IsRealForm, h1, h2]
  exact ⟨hS.1.preimage (continuous_subtype_val.subtype_mk _), hS.2⟩

/-- The complex special orthogonal group `SO(n, ℂ)`. -/
def complexSpecialOrthogonalGroup (n : ℕ) : Subgroup (GL (Fin n) ℂ) :=
  complexOrthogonalGroup n ⊓ GeneralLinearGroup.det.ker

/-- The determinant of a complex orthogonal matrix is `1` or `-1`. -/
theorem det_mul_det_eq_one {n : ℕ} {g : GL (Fin n) ℂ} (hg : g ∈ complexOrthogonalGroup n) :
    (g : Matrix (Fin n) (Fin n) ℂ).det * (g : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
  have h := congrArg det ((mem_complexOrthogonalGroup_iff g).1 hg)
  rwa [det_mul, det_transpose, det_one] at h

/-- The determinant is `1` on the identity component of the orthochronous Lorentz matrices. -/
theorem det_wickRotate_of_mem_connectedComponentIn {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℝ}
    (hΛ : Λ ∈ connectedComponentIn (orthochronousLorentz n) 1) : (wickRotate n Λ).det = 1 := by
  have hc : Continuous fun Λ => (wickRotate n Λ).det :=
    ((continuous_const.matrix_mul (continuous_id.matrix_map Complex.continuous_ofReal)).matrix_mul
      continuous_const).matrix_det
  have hT : Set.MapsTo (fun Λ => (wickRotate n Λ).det)
      (connectedComponentIn (orthochronousLorentz n) 1) ({1, -1} : Set ℂ) := fun Λ' hΛ' => by
    have h := congrArg det (wickRotate_mul_transpose (connectedComponentIn_subset _ _ hΛ'))
    rw [det_mul, det_transpose, det_one] at h
    exact mul_self_eq_one_iff.1 h
  have h := isPreconnected_connectedComponentIn.constant_of_mapsTo (Set.toFinite _).isDiscrete
    hc.continuousOn hT hΛ
    (mem_connectedComponentIn (one_mem_orthochronousLorentz n))
  rwa [wickRotate_one, det_one] at h

/-- Example: the inclusion of `SO(n)` in `O(n)` has a Lorentzian real form whose complex group is
`SO(n, ℂ)`, so that its Lorentz group consists of matrices of determinant `1`: not every
orthochronous Lorentz matrix need come from the Lorentz group. -/
theorem exists_lorentzianRealForm_special_det_eq_one (n : ℕ) :
    ∃ D : LorentzianRealForm (specialOrthogonalGroup.toOrthogonalGroup n),
      ∀ g : D.complexGroup.toSubgroup,
        ((D.ρC g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
  have := compactSpace_specialOrthogonalGroup n
  let ρ := specialOrthogonalGroup.toOrthogonalGroup n
  have hρ : Continuous ρ := specialOrthogonalGroup.continuous_toOrthogonalGroup n
  have hinj : Function.Injective ρ := specialOrthogonalGroup.toOrthogonalGroup_injective n
  let D := LorentzianRealForm.standard ρ hρ hinj fun A hA => ⟨⟨A, hA⟩, rfl⟩
  let K := complexSpecialOrthogonalGroup n
  have hK : K ≤ complexOrthogonalGroup n := inf_le_left
  have hsq : ∀ g ∈ complexOrthogonalGroup n, g * g ∈ K := fun g hg =>
    ⟨mul_mem hg hg, Units.ext ((det_mul _ _).trans (det_mul_det_eq_one hg))⟩
  have hdet (g : K) : ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).det = 1 :=
    congrArg Units.val g.2.2
  let i : specialOrthogonalGroup (Fin n) ℝ →* K :=
    ((complexOrthogonalGroup n).subtype.comp (complexify ρ)).codRestrict K fun A =>
      ⟨(complexify ρ A).2, Units.ext (by
        show ((A : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℂ)).det = 1
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, (mem_specialOrthogonalGroup_iff.mp A.2).2,
          map_one])⟩
  have hic : Continuous i :=
    (continuous_subtype_val.comp (continuous_complexify hρ)).subtype_mk _
  have hii : Function.Injective i := fun A B h =>
    complexify_injective hinj (Subtype.ext (congrArg (fun g : K => (g : GL (Fin n) ℂ)) h))
  have hi : i.range = (complexify ρ).range.comap (Subgroup.inclusion hK) := by
    ext g
    exact exists_congr fun A =>
      ⟨fun h => h ▸ rfl, fun h => Subtype.ext (congrArg
        (fun g : complexOrthogonalGroup n => (g : GL (Fin n) ℂ)) h)⟩
  have hir : IsRealForm i.range := hi ▸ isRealForm_comap_inclusion hK hsq D.isRealForm_range_incl
  have hKσ : ∀ g ∈ K, lorentzFormUnit n * GeneralLinearGroup.map (starRingEnd ℂ) g *
      (lorentzFormUnit n)⁻¹ ∈ K := fun g hg => ⟨lorentzFormUnit_mul_map_conj_mul_mem hg.1, by
    change GeneralLinearGroup.det _ = 1
    rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left, GeneralLinearGroup.map_det,
      show GeneralLinearGroup.det g = 1 from hg.2, map_one]⟩
  have hone : {g : K | g ∈ (wickLorentzSubgroup n).comap (Subgroup.inclusion hK) ∧
      Subgroup.inclusion hK g = 1} = {1} := by
    ext g
    refine ⟨fun h => Subgroup.inclusion_injective hK h.2, ?_⟩
    rintro rfl
    exact ⟨one_mem _, rfl⟩
  have hKc : IsClosed (K : Set (GL (Fin n) ℂ)) := by
    have h : (K : Set (GL (Fin n) ℂ)) = (complexOrthogonalGroup n : Set (GL (Fin n) ℂ)) ∩
        {g | (g : Matrix (Fin n) (Fin n) ℂ).det = 1} :=
      Set.ext fun g => and_congr_right fun _ => Units.ext_iff
    rw [h]
    exact (isClosed_complexOrthogonalGroup n).inter
      (isClosed_eq Units.continuous_val.matrix_det continuous_const)
  exact ⟨{
    N := n
    complexGroup := ⟨K, hKc⟩
    smul_I_mem_matrixLieAlgebra := fun X hX => hir.smul_I_mem hX
    incl := i
    isEmbedding_incl := (hic.isClosedEmbedding hii).isEmbedding
    isRealForm_range_incl := hir
    ρC := Subgroup.inclusion hK
    isHolomorphic_ρC := isHolomorphic_coe K
    ρC_incl := fun _ => rfl
    lorentzGroup := (wickLorentzSubgroup n).comap (Subgroup.inclusion hK)
    isRealForm_lorentzGroup := isRealForm_comap_inclusion hK hsq (isRealForm_wickLorentzSubgroup n)
    exists_isConjugation := ⟨conjEnd (lorentzFormUnit n) hKσ,
      isConjugation_conjEnd _ _ fun g _ => lorentzFormUnit_mul_map_conj n ▸ Commute.one_left g,
      fun _ ⟨_, _, h⟩ => Subtype.ext (lorentzFormUnit_mul_map_conj_mul_eq h)⟩
    exists_ρC_eq_wickRotate := fun _ hg => hg
    exists_mem_lorentzGroup := fun Λ hΛ => by
      obtain ⟨g, hg, hgΛ⟩ : ∃ g ∈ wickLorentzSubgroup n,
        ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = wickRotate n Λ :=
          D.exists_mem_lorentzGroup Λ hΛ
      exact ⟨⟨g, g.2, Units.ext ((congrArg det hgΛ).trans
        (det_wickRotate_of_mem_connectedComponentIn hΛ))⟩, hg, hgΛ⟩
    ρC_eq_one_iff := fun g => by
      refine ⟨fun h => ⟨1, map_one ρ, ?_⟩, ?_⟩
      · rw [map_one, Subgroup.inclusion_injective hK (h.2.trans (map_one _).symm)]
      · rintro ⟨A, hA, rfl⟩
        rw [hinj (hA.trans (map_one ρ).symm), map_one]
        exact ⟨one_mem _, rfl⟩
    isCompact_ker := hone ▸ isCompact_singleton }, hdet⟩

/-- The identity of `O(n)` has a Lorentzian real form. -/
theorem nonempty_lorentzianRealForm_id (n : ℕ) :
    Nonempty (LorentzianRealForm (MonoidHom.id (orthogonalGroup (Fin n) ℝ))) :=
  haveI := compactSpace_orthogonalGroup n
  nonempty_lorentzianRealForm _ continuous_id Function.injective_id fun A hA =>
    ⟨⟨A, (mem_specialOrthogonalGroup_iff.mp hA).1⟩, rfl⟩

/-- The identity of `O(n)` has a Lorentzian real form, whose real form is a closed subgroup: the
subgroup of `GL(1, ℂ)` of the matrices of rational modulus is no real form. -/
theorem nonempty_lorentzianRealForm_id_and_not_isRealForm_of_rat_norm (n : ℕ) :
    Nonempty (LorentzianRealForm (MonoidHom.id (orthogonalGroup (Fin n) ℝ))) ∧
      ∀ S : Subgroup (⊤ : Subgroup (GL (Fin 1) ℂ)),
        (∀ g : (⊤ : Subgroup (GL (Fin 1) ℂ)), g ∈ S ↔
          ∃ q : ℚ, ‖((g : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ = q) → ¬IsRealForm S :=
  ⟨nonempty_lorentzianRealForm_id n, not_isRealForm_of_rat_norm⟩

/-- The homomorphism `ε ↦ (ε)` from `{±1}` to `GL(1, ℂ)`. -/
def signGL : ℤˣ →* GL (Fin 1) ℂ :=
  Units.map ((Matrix.scalar (Fin 1)).toMonoidHom.comp (Int.castRingHom ℂ).toMonoidHom)

/-- The homomorphism `ε ↦ (ε)` is injective. -/
theorem signGL_injective : Function.Injective signGL := by
  intro a b h
  have h1 := congrArg (fun g : GL (Fin 1) ℂ => (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h
  have h2 : ((a : ℤ) : ℂ) = ((b : ℤ) : ℂ) := by simpa [signGL, Matrix.intCast_apply] using h1
  exact Units.ext (by exact_mod_cast h2)

/-- A homomorphism with a kernel: the trivial homomorphism from the group `{±1}` to `O(1)` has a
Lorentzian real form.  The complex group and the Lorentz group are both the group of the matrices
`(±1)`. -/
theorem nonempty_lorentzianRealForm_units (ρ : ℤˣ →* orthogonalGroup (Fin 1) ℝ)
    (hρ : ∀ ε : ℤˣ, ρ ε = 1) : Nonempty (LorentzianRealForm ρ) := by
  obtain rfl : ρ = 1 := MonoidHom.ext hρ
  have hfin : Finite signGL.range :=
    Finite.of_surjective signGL.rangeRestrict signGL.rangeRestrict_surjective
  have hLie : matrixLieAlgebra signGL.range = {0} := matrixLieAlgebra_of_finite _
  have hreal : IsRealForm (⊤ : Subgroup signGL.range) := isRealForm_top_of_finite _
  have htop : signGL.rangeRestrict.range = ⊤ :=
    MonoidHom.range_eq_top.2 signGL.rangeRestrict_surjective
  exact ⟨{
    N := 1
    complexGroup := ⟨signGL.range, (Set.toFinite _).isClosed⟩
    smul_I_mem_matrixLieAlgebra := fun X hX => by
      change X ∈ matrixLieAlgebra signGL.range at hX
      change Complex.I • X ∈ matrixLieAlgebra signGL.range
      rw [hLie, Set.mem_singleton_iff] at hX ⊢
      rw [hX, smul_zero]
    incl := signGL.rangeRestrict
    isEmbedding_incl := (Continuous.isClosedEmbedding continuous_of_discreteTopology
      fun a b h => signGL_injective (congrArg Subtype.val h)).isEmbedding
    isRealForm_range_incl := htop ▸ hreal
    ρC := 1
    isHolomorphic_ρC := isHolomorphic_const _ 1
    ρC_incl := fun h => by
      show (1 : Matrix (Fin 1) (Fin 1) ℂ) = (1 : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ)
      rw [Matrix.map_one _ (map_zero _) (map_one _)]
    lorentzGroup := ⊤
    isRealForm_lorentzGroup := hreal
    exists_isConjugation := ⟨.id _, ⟨fun _ => rfl, Set.univ, id, isOpen_univ, differentiableOn_id,
      fun ⟨_, ε, hε⟩ => ⟨Set.mem_univ _, by
        subst hε
        change (signGL ε : Matrix (Fin 1) (Fin 1) ℂ) =
          (signGL ε : Matrix (Fin 1) (Fin 1) ℂ).map (starRingEnd ℂ)
        ext i j
        fin_cases i
        fin_cases j
        simp [signGL, Matrix.intCast_apply]⟩⟩, fun _ _ => rfl⟩
    exists_ρC_eq_wickRotate := fun g _ =>
      ⟨1, one_mem_orthochronousLorentz 1, by rw [wickRotate_one]; rfl⟩
    exists_mem_lorentzGroup := fun Λ hΛ => by
      have h1 : Λ = 1 := by
        have h2 := connectedComponentIn_subset _ _ hΛ
        rwa [orthochronousLorentz_one, Set.mem_singleton_iff] at h2
      exact ⟨1, Subgroup.mem_top _, by rw [h1, wickRotate_one]; rfl⟩
    ρC_eq_one_iff := fun g => by
      constructor
      · intro _
        obtain ⟨k, hk⟩ := signGL.rangeRestrict_surjective g
        exact ⟨k, rfl, hk⟩
      · intro _
        exact ⟨Subgroup.mem_top _, rfl⟩
    isCompact_ker := (Set.toFinite _).isCompact }⟩

/-- The covering of `SO(2)` by `Spin(2)`, which is the circle with the rotation by `z ^ 2`, has a
Lorentzian real form. -/
theorem nonempty_lorentzianRealForm_circleCover_two :
    Nonempty (LorentzianRealForm (circleCover 2)) :=
  let ⟨S, hS⟩ := exists_symmetryType_circleCover_two
  hS ▸ S.exists_lorentzianRealForm

/-- The threefold covering of `SO(2)`, by the circle with the rotation by `z ^ 3`, has no Lorentzian
real form: the third roots of unity would be real points of the complex group. -/
theorem isEmpty_lorentzianRealForm_circleCover_three :
    IsEmpty (LorentzianRealForm (circleCover 3)) :=
  isEmpty_lorentzianRealForm_circleCover le_rfl

/-- A group with a Lorentzian real form is a Hausdorff topological group. -/
theorem t2Space_and_isTopologicalGroup {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    {ρ : H →* orthogonalGroup (Fin n) ℝ} (D : LorentzianRealForm ρ) :
    T2Space H ∧ IsTopologicalGroup H :=
  ⟨D.t2Space, D.isTopologicalGroup⟩

/-- A group with a Lorentzian real form has a faithful continuous representation on some
`ℂ^N`. -/
theorem exists_faithful_of_lorentzianRealForm {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    {ρ : H →* orthogonalGroup (Fin n) ℝ} (D : LorentzianRealForm ρ) :
    ∃ (N : ℕ) (f : H →* GL (Fin N) ℂ), Continuous f ∧ Function.Injective f :=
  D.exists_faithful

/-- A homomorphism with a Lorentzian real form is continuous. -/
theorem continuous_of_lorentzianRealForm {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    {ρ : H →* orthogonalGroup (Fin n) ℝ} (D : LorentzianRealForm ρ) : Continuous ρ :=
  D.continuous_ρ

/-- The kernel of a homomorphism with a Lorentzian real form is compact. -/
theorem isCompact_ker_of_lorentzianRealForm {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    {ρ : H →* orthogonalGroup (Fin n) ℝ} (D : LorentzianRealForm ρ) :
    IsCompact {k : H | ρ k = 1} :=
  D.isCompact_ker_ρ

/-- The Lorentz group of a Lorentzian real form is a closed group of matrices, so a Lie group. -/
theorem isClosed_map_lorentzGroup {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    {ρ : H →* orthogonalGroup (Fin n) ℝ} (D : LorentzianRealForm ρ) :
    IsClosed (D.lorentzGroup.map D.complexGroup.toSubgroup.subtype : Set (GL (Fin D.N) ℂ)) :=
  D.complexGroup.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _ D.isRealForm_lorentzGroup.1

/-- The kernel of `ρ` is the part of the kernel of `ρ(ℂ)` in the Lorentz group. -/
theorem incl_mem_lorentzGroup_iff {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    {ρ : H →* orthogonalGroup (Fin n) ℝ} (D : LorentzianRealForm ρ) (k : H) :
    D.incl k ∈ D.lorentzGroup ∧ D.ρC (D.incl k) = 1 ↔ ρ k = 1 := by
  constructor
  · intro h
    obtain ⟨k', hk', hkk'⟩ := (D.ρC_eq_one_iff _).mp h
    rwa [← D.incl_injective hkk']
  · intro hk
    exact (D.ρC_eq_one_iff _).mpr ⟨k, hk, rfl⟩

/-- If `ρ` is injective, as for `SO(n)` and `O(n)`, then `ρ(ℂ)` is injective on the Lorentz group of
every Lorentzian real form: the Lorentz group is a group of Lorentz matrices. -/
theorem injOn_ρC_lorentzGroup {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    {ρ : H →* orthogonalGroup (Fin n) ℝ} (hρ : Function.Injective ρ) (D : LorentzianRealForm ρ) :
    Set.InjOn D.ρC D.lorentzGroup := by
  intro g hg g' hg' h
  obtain ⟨k, hk, hkg⟩ := (D.ρC_eq_one_iff (g⁻¹ * g')).mp
    ⟨mul_mem (inv_mem hg) hg', by rw [map_mul, map_inv, h, inv_mul_cancel]⟩
  rw [hρ (hk.trans (map_one ρ).symm), map_one] at hkg
  exact inv_mul_eq_one.mp hkg.symm

/-- The boost with `cosh = 5/3` and `sinh = 4/3` lies in the connected component of the identity
of the orthochronous Lorentz matrices. -/
theorem boost_mem_connectedComponentIn' :
    (!![5 / 3, 4 / 3; 4 / 3, 5 / 3] : Matrix (Fin 2) (Fin 2) ℝ) ∈
      connectedComponentIn (orthochronousLorentz 2) 1 := by
  have h := boost_mem_connectedComponentIn (4 / 3)
  have h1 : √(1 + (4 / 3 : ℝ) ^ 2) = 5 / 3 := by
    rw [show (1 + (4 / 3 : ℝ) ^ 2) = (5 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [h1] at h

/-- In dimension `2` the Lorentz group of a Lorentzian real form is not trivial: it has an element
over the boost with `cosh = 5/3` and `sinh = 4/3`. -/
theorem lorentzGroup_ne_bot {H : Type*} [Group H] [TopologicalSpace H]
    {ρ : H →* orthogonalGroup (Fin 2) ℝ} (D : LorentzianRealForm ρ) : D.lorentzGroup ≠ ⊥ := by
  intro hbot
  obtain ⟨g, hg, hgΛ⟩ := D.exists_mem_lorentzGroup _ boost_mem_connectedComponentIn'
  rw [hbot, Subgroup.mem_bot] at hg
  rw [hg, map_one, wickRotate_boost] at hgΛ
  have h1 := congrFun (congrFun hgΛ 0) 0
  have h2 : (1 : ℂ) = 5 / 3 := by simpa using h1
  norm_num at h2

/-- The entry in row and column `0` of the Wick rotation `W Λ W⁻¹` of a real matrix `Λ` is the
entry of `Λ` in row and column `0`. -/
theorem wickRotate_apply_zero_zero {n : ℕ} (Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    wickRotate (n + 1) Λ 0 0 = (Λ 0 0 : ℂ) := by
  rw [wickRotate, LorentzMatrix.wick_inv (wickRotation_eq (n + 1)), wickRotation_eq,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Fin.val_zero, if_true, Matrix.map_apply, Complex.coe_algebraMap]
  linear_combination (-(Λ 0 0 : ℂ)) * Complex.I_mul_I

/-- The Lorentz group of a Lorentzian real form keeps the direction of time: for `g` in the
Lorentz group, the entry of `ρ(ℂ)(g)` in row and column `0` is a real number, and it is at
least `1`. -/
theorem one_le_re_ρC_apply_zero {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    {ρ : H →* orthogonalGroup (Fin (n + 1)) ℝ} (D : LorentzianRealForm ρ)
    {g : D.complexGroup.toSubgroup} (hg : g ∈ D.lorentzGroup) :
    1 ≤ (((D.ρC g : GL (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 0).re ∧
      (((D.ρC g : GL (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 0).im = 0 := by
  obtain ⟨Λ, hΛ, h⟩ := D.exists_ρC_eq_wickRotate g hg
  rw [h, wickRotate_apply_zero_zero]
  exact ⟨by simpa using one_le_apply_zero_of_mem_orthochronousLorentz hΛ, Complex.ofReal_im _⟩

/-- In dimension `2` no element of the Lorentz group of a Lorentzian real form lies over the time
reversal `diag(-1, 1)`, which preserves the Lorentz form. -/
theorem ρC_ne_wickRotate_timeReversal {H : Type*} [Group H] [TopologicalSpace H]
    {ρ : H →* orthogonalGroup (Fin 2) ℝ} (D : LorentzianRealForm ρ)
    {g : D.complexGroup.toSubgroup} (hg : g ∈ D.lorentzGroup) :
    ((D.ρC g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ≠ wickRotate 2 !![-1, 0; 0, 1] := by
  intro h
  have h1 := (one_le_re_ρC_apply_zero (n := 1) D hg).1
  rw [h, wickRotate_apply_zero_zero] at h1
  norm_num at h1

/-- The group `{±1}` with the indiscrete topology `t` has no Lorentzian real form, whatever the
homomorphism to `O(n)`: it is not Hausdorff. -/
theorem isEmpty_lorentzianRealForm_indiscrete {n : ℕ} (t : TopologicalSpace ℤˣ) (ht : t = ⊤)
    (ρ : ℤˣ →* orthogonalGroup (Fin n) ℝ) : IsEmpty (@LorentzianRealForm n ℤˣ _ t ρ) := by
  subst ht
  refine ⟨fun D => ?_⟩
  have h := @LorentzianRealForm.t2Space n ℤˣ _ ⊤ ρ D
  obtain ⟨u, v, hu, hv, h1u, h1v, huv⟩ := @t2_separation ℤˣ ⊤ h 1 (-1) (by decide)
  rw [TopologicalSpace.isOpen_top_iff] at hu hv
  rcases hu with rfl | rfl
  · exact h1u
  · rcases hv with rfl | rfl
    · exact h1v
    · exact Set.disjoint_left.mp huv (Set.mem_univ (1 : ℤˣ)) (Set.mem_univ _)

/-- No homomorphism from the discrete group `ℤ` to `O(1)` has a Lorentzian real form: its kernel
contains the even numbers, so that it is not compact. -/
theorem isEmpty_lorentzianRealForm_int (ρ : Multiplicative ℤ →* orthogonalGroup (Fin 1) ℝ) :
    IsEmpty (LorentzianRealForm ρ) := by
  refine ⟨fun D => ?_⟩
  have hsq : ∀ g : orthogonalGroup (Fin 1) ℝ, g * g = 1 := fun g => by
    have h1 : (g : Matrix (Fin 1) (Fin 1) ℝ) * star (g : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
      (mem_orthogonalGroup_iff (Fin 1) ℝ).1 g.2
    have h2 : star (g : Matrix (Fin 1) (Fin 1) ℝ) = g := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [Matrix.star_apply]
    rw [h2] at h1
    exact Subtype.ext h1
  have hinj : Function.Injective fun k : Multiplicative ℤ => k * k := fun a b h => by
    have h1 : Multiplicative.toAdd a + Multiplicative.toAdd a =
        Multiplicative.toAdd b + Multiplicative.toAdd b := congrArg Multiplicative.toAdd h
    exact Multiplicative.toAdd.injective (by omega)
  exact Set.infinite_of_injective_forall_mem hinj
    (fun k => show ρ (k * k) = 1 by rw [map_mul, hsq]) D.isCompact_ker_ρ.finite_of_discrete

/-- The homomorphism `ρ(ℂ)` of a Lorentzian real form is complex analytic on curves: along a
complex differentiable curve in the complex group its matrix is complex differentiable.  The
complex conjugate of `ρ(ℂ)`, which is continuous and still restricts to `ρ`, does not have this
property. -/
theorem differentiableAt_ρC_comp {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    {ρ : H →* orthogonalGroup (Fin n) ℝ} (D : LorentzianRealForm ρ)
    {c : ℂ → D.complexGroup.toSubgroup} {z : ℂ}
    (hc : DifferentiableAt ℂ
      (fun w => ((c w : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ)) z) :
    DifferentiableAt ℂ
      (fun w => ((D.ρC (c w) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) z := by
  obtain ⟨U, F, hU, hF, hFG⟩ := D.isHolomorphic_ρC
  have h := ((hF _ (hFG (c z)).1).differentiableAt (hU.mem_nhds (hFG (c z)).1)).comp z hc
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => (hFG (c w)).2.symm)

/-! ### The Lie algebra of the complex group of a Lorentzian real form -/

/-- The complex group of a Lorentzian real form is a real form of itself only when its Lie
algebra is zero: the Lie algebra of the complex group is stable under multiplication by `i`,
while the Lie algebra of a real form meets `i` times itself in zero only. -/
theorem matrixLieAlgebra_complexGroup_of_isRealForm_top {n : ℕ} {H : Type*} [Group H]
    [TopologicalSpace H] {ρ : H →* orthogonalGroup (Fin n) ℝ} (D : LorentzianRealForm ρ)
    (h : IsRealForm (⊤ : Subgroup D.complexGroup.toSubgroup)) :
    matrixLieAlgebra D.complexGroup.toSubgroup = {0} := by
  have htop : (⊤ : Subgroup D.complexGroup.toSubgroup).map D.complexGroup.toSubgroup.subtype =
      D.complexGroup.toSubgroup := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  ext X
  rw [Set.mem_singleton_iff]
  constructor
  · intro hX
    exact h.2.1 X (htop.symm ▸ hX) (htop.symm ▸ D.smul_I_mem_matrixLieAlgebra X hX)
  · rintro rfl
    rw [mem_matrixLieAlgebra_iff]
    exact fun t => ⟨1, one_mem _, by rw [smul_zero, NormedSpace.exp_zero, Units.val_one]⟩

/-- If the complex conjugation of the entries is a holomorphic map on the complex group of a
Lorentzian real form, then the Lie algebra of the group is zero: for `X` in the Lie algebra the
matrices `exp (z X)` lie in the group for all complex `z`, and `z ↦ exp (z̄ X̄)` is complex
differentiable at `0` only if `X = 0`. -/
theorem matrixLieAlgebra_complexGroup_of_isHolomorphic_conj {n : ℕ} {H : Type*} [Group H]
    [TopologicalSpace H] {ρ : H →* orthogonalGroup (Fin n) ℝ} (D : LorentzianRealForm ρ)
    (h : IsHolomorphic D.complexGroup.toSubgroup fun g =>
      ((g : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ).map (starRingEnd ℂ)) :
    matrixLieAlgebra D.complexGroup.toSubgroup = {0} := by
  obtain ⟨U, F, hU, hF, hFG⟩ := h
  ext X
  rw [Set.mem_singleton_iff]
  constructor
  · intro hX
    have hIX := D.smul_I_mem_matrixLieAlgebra X hX
    rw [mem_matrixLieAlgebra_iff] at hX hIX
    set Y : Matrix (Fin D.N) (Fin D.N) ℂ := X.map (starRingEnd ℂ) with hY
    -- the matrices `exp (z X)` lie in the group, so `F` conjugates them
    have hexp : ∀ z : ℂ, NormedSpace.exp (z • X) ∈ U ∧
        F (NormedSpace.exp (z • X)) = NormedSpace.exp (starRingEnd ℂ z • Y) := by
      intro z
      obtain ⟨g₁, hg₁, h₁⟩ := hX z.re
      obtain ⟨g₂, hg₂, h₂⟩ := hIX z.im
      have hz : z • X = z.re • X + z.im • Complex.I • X := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        conv_lhs => rw [← Complex.re_add_im z]
        ring
      have hc : Commute (z.re • X) (z.im • Complex.I • X) :=
        (((Commute.refl X).smul_right Complex.I).smul_right z.im).smul_left z.re
      have hg : ((g₁ * g₂ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) =
          NormedSpace.exp (z • X) := by
        rw [Units.val_mul, h₁, h₂, hz, Matrix.exp_add_of_commute _ _ hc]
      have h3 := hFG ⟨g₁ * g₂, mul_mem hg₁ hg₂⟩
      have hconj : (z • X).map (starRingEnd ℂ) = starRingEnd ℂ z • Y := by
        ext i j
        simp [hY]
      rw [← hg]
      refine ⟨h3.1, h3.2.trans ?_⟩
      show ((g₁ * g₂ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ).map (starRingEnd ℂ) = _
      rw [hg, LorentzMatrix.exp_map_conj, hconj]
    -- `z ↦ F (exp (z X))` is complex differentiable at `0`
    have h0U : NormedSpace.exp ((0 : ℂ) • X) ∈ U := (hexp 0).1
    have hφ : DifferentiableAt ℂ (fun z : ℂ => F (NormedSpace.exp (z • X))) 0 :=
      ((hF _ h0U).differentiableAt (hU.mem_nhds h0U)).comp (0 : ℂ)
        (hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)).differentiableAt
    have hd := hφ.hasDerivAt
    have hfun : (fun z : ℂ => F (NormedSpace.exp (z • X))) =
        fun z : ℂ => NormedSpace.exp (starRingEnd ℂ z • Y) := funext fun z => (hexp z).2
    rw [hfun] at hd
    set Z := deriv (fun z : ℂ => NormedSpace.exp (starRingEnd ℂ z • Y)) 0
    -- the derivative at `0` along the real line through `c` is `c Z`, and it is `c̄ Y`
    have hline : ∀ c : ℂ, c • Z = starRingEnd ℂ c • Y := by
      intro c
      have h1 : HasDerivAt (fun t : ℝ => t • c) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const c
      have h2 : HasDerivAt (fun z : ℂ => NormedSpace.exp (starRingEnd ℂ z • Y)) Z
          ((0 : ℝ) • c) := by
        rw [zero_smul]
        exact hd
      have h3 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • starRingEnd ℂ c • Y)) (c • Z) 0 := by
        refine (h2.scomp (0 : ℝ) h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
        simp only [Function.comp_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_smul,
          Complex.coe_smul]
      have h4 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • starRingEnd ℂ c • Y))
          (starRingEnd ℂ c • Y) 0 := by
        simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (starRingEnd ℂ c • Y) (0 : ℝ)
      exact h3.unique h4
    have hZY : Z = Y := by simpa using hline 1
    have h4 : Complex.I • Y = -Complex.I • Y := by simpa [hZY] using hline Complex.I
    have h5 : Y = 0 := by
      have h6 : (2 * Complex.I) • Y = 0 := by
        have : (2 * Complex.I) • Y = Complex.I • Y - (-Complex.I • Y) := by
          rw [← sub_smul]; congr 1; ring
        rw [this, h4, sub_self]
      exact (smul_eq_zero.mp h6).resolve_left (by simp)
    ext i j
    have h7 := congrFun (congrFun h5 i) j
    simpa [hY] using h7
  · rintro rfl
    rw [mem_matrixLieAlgebra_iff]
    exact fun t => ⟨1, one_mem _, by rw [smul_zero, NormedSpace.exp_zero, Units.val_one]⟩

/-- The complex group of a Lorentzian real form of a finite group has zero Lie algebra: its Lie
algebra is `𝔥 ⊕ i 𝔥` for the Lie algebra `𝔥` of the image of the finite group, which is zero. -/
theorem matrixLieAlgebra_complexGroup_of_finite {n : ℕ} {H : Type*} [Group H]
    [TopologicalSpace H] [Finite H] {ρ : H →* orthogonalGroup (Fin n) ℝ}
    (D : LorentzianRealForm ρ) : matrixLieAlgebra D.complexGroup.toSubgroup = {0} := by
  have hfin : Finite (D.incl.range.map D.complexGroup.toSubgroup.subtype) :=
    Finite.of_surjective
      (fun k : H => (⟨(D.incl k : GL (Fin D.N) ℂ),
        Subgroup.mem_map.mpr ⟨D.incl k, ⟨k, rfl⟩, rfl⟩⟩ :
        D.incl.range.map D.complexGroup.toSubgroup.subtype))
      fun g => by
        obtain ⟨g', ⟨k, rfl⟩, hg⟩ := Subgroup.mem_map.mp g.2
        exact ⟨k, Subtype.ext hg⟩
  have h0 : matrixLieAlgebra (D.incl.range.map D.complexGroup.toSubgroup.subtype) = {0} :=
    matrixLieAlgebra_of_finite _
  ext X
  rw [Set.mem_singleton_iff]
  constructor
  · intro hX
    obtain ⟨X₁, hX₁, X₂, hX₂, rfl⟩ := (D.isRealForm_range_incl.2.2 X).mp hX
    rw [h0, Set.mem_singleton_iff] at hX₁ hX₂
    rw [hX₁, hX₂, smul_zero, add_zero]
  · rintro rfl
    rw [mem_matrixLieAlgebra_iff]
    exact fun t => ⟨1, one_mem _, by rw [smul_zero, NormedSpace.exp_zero, Units.val_one]⟩

end SymmetryType.LorentzSanity
