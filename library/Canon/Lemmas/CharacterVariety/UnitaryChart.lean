/-
The chart of a handle: unitary solutions of a relation with a commutator are dense among the
solutions whose handle does not commute.
-/
import Canon.Lemmas.CharacterVariety.ListMatrix
import Canon.Lemmas.CharacterVariety.SurfaceGroup.Jacobian
import Canon.Lemmas.CharacterVariety.UnitaryDensity

/-!
# The chart of a handle

Let `R₁ [A, B] R₂ = 1` be a relation between matrices of `SL₂(ℂ)` in which the letters `A` and
`B` of the handle do not occur in the words `R₁` and `R₂`.  A linear combination of traces of
words which vanishes at the solutions in `SU(2)` vanishes at every solution whose handle
`(A, B)` does not commute.

The solutions with a handle that does not commute are the values of an explicit map, the chart
of the handle, defined on families of matrices of `SL₂(ℂ)` with three more matrices `P₁`, `P₂`,
`P₃`: with `D = (R₂ R₁)⁻¹`, the commutator the handle has to have,

* `B = tr (P₂ (D - 1)) P₁ - tr (P₁ (D - 1)) P₂` has `tr (D B) = tr B`;
* `A = D B P₃ - P₃ adj B` then has `A B = D B A`, by the Cayley–Hamilton identity;

so `[A, B] = D` once `A` and `B` are divided by square roots of their determinants.  The traces
of words are homogeneous in `A` and in `B`, and at unitary parameters `A` and `B` are
quaternions, real multiples of unitary matrices.  So a combination of traces of words of the
same parities in `A` and in `B`, multiplied by suitable powers of the two determinants, is a
function of the parameters which is holomorphic along families and vanishes at the unitary
parameters, hence everywhere (`CharacterVariety.mem_unitaryClosure`).
-/

open Matrix

namespace CharacterVariety

/-! ### Two-by-two matrices -/

/-- The Cayley–Hamilton identity of a two-by-two matrix. -/
theorem mul_self_eq_trace_smul_sub_det_smul_one (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [trace_fin_two, det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The adjugate of a difference of two-by-two matrices. -/
theorem adjugate_sub_fin_two (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    (M - N).adjugate = M.adjugate - N.adjugate := by
  rw [adjugate_eq_trace_smul_one_sub, adjugate_eq_trace_smul_one_sub M,
    adjugate_eq_trace_smul_one_sub N, trace_sub, sub_smul]
  abel

/-- The adjugate of a multiple of a two-by-two matrix. -/
theorem adjugate_smul_fin_two (t : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (t • M).adjugate = t • M.adjugate := by
  rw [adjugate_smul, Fintype.card_fin, show 2 - 1 = 1 from rfl, pow_one]

/-- The determinant of a multiple of a two-by-two matrix. -/
theorem det_smul_fin_two (t : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (t • M).det = t ^ 2 * M.det := by
  rw [det_smul, Fintype.card_fin]

/-! ### The matrices of a handle -/

/-- The second matrix of a handle with commutator `D`: a combination `B` of the matrices `P₁`
and `P₂` with `tr (D B) = tr B`. -/
def handleSnd (D P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (P₂ * (D - 1)).trace • P₁ - (P₁ * (D - 1)).trace • P₂

/-- The first matrix of a handle with commutator `D` and second matrix `B`: a matrix `A` with
`A B = D B A`. -/
def handleFst (D B P₃ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  D * B * P₃ - P₃ * B.adjugate

/-- The second matrix `B` of a handle has `tr (D B) = tr B`. -/
theorem trace_mul_handleSnd (D P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (D * handleSnd D P₁ P₂).trace = (handleSnd D P₁ P₂).trace := by
  have h : ((D - 1) * handleSnd D P₁ P₂).trace = 0 := by
    rw [trace_mul_comm, handleSnd, sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc,
      trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [sub_mul, one_mul, trace_sub] at h
  exact sub_eq_zero.1 h

/-- The first matrix `A` of a handle has `A B = D B A`. -/
theorem handleFst_mul {D B : Matrix (Fin 2) (Fin 2) ℂ} (hD : D.det = 1)
    (hB : (D * B).trace = B.trace) (P₃ : Matrix (Fin 2) (Fin 2) ℂ) :
    handleFst D B P₃ * B = D * B * handleFst D B P₃ := by
  have h1 : B.adjugate * B = B.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := adjugate_mul B
  have h2 : D * B * (D * B) = B.trace • (D * B) - B.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [mul_self_eq_trace_smul_sub_det_smul_one, hB, det_mul, hD, one_mul]
  have h3 := adjugate_eq_trace_smul_one_sub B
  calc handleFst D B P₃ * B = D * B * P₃ * B - P₃ * (B.adjugate * B) := by
        rw [handleFst, sub_mul, mul_assoc P₃]
    _ = D * B * P₃ * B - B.det • P₃ := by rw [h1, mul_smul_comm, mul_one]
    _ = D * B * (D * B) * P₃ - D * B * P₃ * B.adjugate := by
        rw [h2, h3, sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm,
          mul_one]
        abel
    _ = D * B * handleFst D B P₃ := by
        rw [handleFst, mul_sub, mul_assoc (D * B) (D * B) P₃, mul_assoc (D * B) P₃]

/-- The commutator of the matrices `A` and `B` of a handle is `D`, up to the determinants. -/
theorem handleFst_mul_mul_adjugate_mul_adjugate {D B : Matrix (Fin 2) (Fin 2) ℂ}
    (hD : D.det = 1) (hB : (D * B).trace = B.trace) (P₃ : Matrix (Fin 2) (Fin 2) ℂ) :
    handleFst D B P₃ * B * (handleFst D B P₃).adjugate * B.adjugate =
      ((handleFst D B P₃).det * B.det) • D := by
  rw [handleFst_mul hD hB, mul_assoc (D * B), mul_adjugate, mul_smul_comm, mul_one,
    smul_mul_assoc, mul_assoc, mul_adjugate, mul_smul_comm, mul_one, smul_smul]

/-! ### Matrices whose adjugate is the conjugate transpose

These are the real multiples of the matrices of `SU(2)`: the quaternions. -/

/-- The adjugate of a matrix of `SU(2)` is its conjugate transpose. -/
theorem adjugate_eq_conjTranspose_of_mem_specialUnitaryGroup {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) : U.adjugate = Uᴴ := by
  obtain ⟨h1, h2⟩ := mem_specialUnitaryGroup_iff.1 hU
  have h3 : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 h1
  calc U.adjugate = U.adjugate * (U * Uᴴ) := by rw [h3, mul_one]
    _ = Uᴴ := by rw [← mul_assoc, adjugate_mul, h2, one_smul, one_mul]

/-- Products of quaternions are quaternions. -/
theorem adjugate_mul_eq_conjTranspose {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.adjugate = Mᴴ) (hN : N.adjugate = Nᴴ) : (M * N).adjugate = (M * N)ᴴ := by
  rw [adjugate_mul_distrib, conjTranspose_mul, hM, hN]

/-- Differences of quaternions are quaternions. -/
theorem adjugate_sub_eq_conjTranspose {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.adjugate = Mᴴ) (hN : N.adjugate = Nᴴ) : (M - N).adjugate = (M - N)ᴴ := by
  rw [adjugate_sub_fin_two, conjTranspose_sub, hM, hN]

/-- Real multiples of quaternions are quaternions. -/
theorem adjugate_smul_eq_conjTranspose {t : ℂ} (ht : star t = t)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.adjugate = Mᴴ) : (t • M).adjugate = (t • M)ᴴ := by
  rw [adjugate_smul_fin_two, conjTranspose_smul, hM, ht]

/-- The adjugate of a quaternion is a quaternion. -/
theorem adjugate_adjugate_eq_conjTranspose {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.adjugate = Mᴴ) : M.adjugate.adjugate = M.adjugateᴴ := by
  rw [adjugate_adjugate M (by simp), Fintype.card_fin, pow_zero, one_smul, hM,
    conjTranspose_conjTranspose]

/-- The trace of a quaternion is real. -/
theorem star_trace_of_adjugate_eq_conjTranspose {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.adjugate = Mᴴ) : star M.trace = M.trace := by
  rw [← trace_conjTranspose, ← hM, trace_adjugate_fin_two]

/-- The matrix of a list of letters at a family of quaternions is a quaternion. -/
theorem adjugate_listMatrix_eq_conjTranspose {α : Type*} {X : α → Matrix (Fin 2) (Fin 2) ℂ}
    (hX : ∀ a, (X a).adjugate = (X a)ᴴ) (L : List (α × Bool)) :
    (listMatrix X L).adjugate = (listMatrix X L)ᴴ := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [listMatrix_cons]
    refine adjugate_mul_eq_conjTranspose ?_ ih
    split_ifs
    · exact hX p.1
    · exact adjugate_adjugate_eq_conjTranspose (hX p.1)

/-- The determinant of a quaternion is the square of a real number, which vanishes only for
the zero matrix. -/
theorem exists_det_eq_sq_of_adjugate_eq_conjTranspose {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.adjugate = Mᴴ) :
    ∃ r : ℝ, M.det = (r : ℂ) ^ 2 ∧ (r = 0 → M = 0) := by
  have h00 := congrFun (congrFun hM 0) 0
  have h01 := congrFun (congrFun hM 0) 1
  rw [adjugate_fin_two] at h00 h01
  simp only [conjTranspose_apply, of_apply, cons_val_zero, cons_val_one] at h00 h01
  have hdet : M.det = ((Complex.normSq (M 0 0) + Complex.normSq (M 1 0) : ℝ) : ℂ) := by
    rw [det_fin_two, h00]
    have h2 : M 0 1 = -star (M 1 0) := by rw [← h01]; ring
    rw [h2]
    push_cast
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    simp only [Complex.star_def]
    ring
  have hnn : 0 ≤ Complex.normSq (M 0 0) + Complex.normSq (M 1 0) :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  refine ⟨Real.sqrt (Complex.normSq (M 0 0) + Complex.normSq (M 1 0)), ?_, fun h0 => ?_⟩
  · rw [hdet, ← Complex.ofReal_pow, Real.sq_sqrt hnn]
  · rw [Real.sqrt_eq_zero hnn] at h0
    have ha : Complex.normSq (M 0 0) = 0 := by
      have := Complex.normSq_nonneg (M 0 0)
      have := Complex.normSq_nonneg (M 1 0)
      linarith
    have hb : Complex.normSq (M 1 0) = 0 := by
      have := Complex.normSq_nonneg (M 0 0)
      linarith
    rw [Complex.normSq_eq_zero] at ha hb
    ext i j
    fin_cases i <;> fin_cases j
    · exact ha
    · simpa [hb] using h01.symm
    · exact hb
    · simpa [ha] using h00
  
/-- A quaternion of determinant `r ^ 2`, `r` real and not zero, is `r` times a matrix of
`SU(2)`. -/
theorem smul_mem_specialUnitaryGroup {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.adjugate = Mᴴ)
    {r : ℝ} (hr : r ≠ 0) (hdet : M.det = (r : ℂ) ^ 2) :
    ((r : ℂ)⁻¹ • M) ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · rw [star_eq_conjTranspose, conjTranspose_smul, ← hM, smul_mul_smul_comm, mul_adjugate, hdet,
      smul_smul]
    have : star (r : ℂ)⁻¹ = (r : ℂ)⁻¹ := by simp
    rw [this]
    have : (r : ℂ)⁻¹ * (r : ℂ)⁻¹ * (r : ℂ) ^ 2 = 1 := by field_simp
    rw [this, one_smul]
  · rw [det_smul_fin_two, hdet]
    field_simp

/-! ### Holomorphic matrices -/

/-- A two-by-two matrix depending on a complex parameter is holomorphic when its entries are
differentiable functions of the parameter. -/
def IsHolomorphicMatrix (M : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ i j, Differentiable ℂ fun z => M z i j

/-- The product of holomorphic matrices is holomorphic. -/
theorem IsHolomorphicMatrix.mul {M N : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsHolomorphicMatrix M) (hN : IsHolomorphicMatrix N) :
    IsHolomorphicMatrix fun z => M z * N z := by
  intro i j
  simp only [mul_apply, Fin.sum_univ_two]
  exact ((hM i 0).mul (hN 0 j)).add ((hM i 1).mul (hN 1 j))

/-- The difference of holomorphic matrices is holomorphic. -/
theorem IsHolomorphicMatrix.sub {M N : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsHolomorphicMatrix M) (hN : IsHolomorphicMatrix N) :
    IsHolomorphicMatrix fun z => M z - N z :=
  fun i j => (hM i j).sub (hN i j)

/-- The product of a differentiable function and a holomorphic matrix is holomorphic. -/
theorem IsHolomorphicMatrix.smul {f : ℂ → ℂ} {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : Differentiable ℂ f) (hM : IsHolomorphicMatrix M) :
    IsHolomorphicMatrix fun z => f z • M z :=
  fun i j => hf.mul (hM i j)

/-- The trace of a holomorphic matrix is differentiable. -/
theorem IsHolomorphicMatrix.trace {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsHolomorphicMatrix M) : Differentiable ℂ fun z => (M z).trace := by
  simp only [trace_fin_two]
  exact (hM 0 0).add (hM 1 1)

/-- The determinant of a holomorphic matrix is differentiable. -/
theorem IsHolomorphicMatrix.det {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsHolomorphicMatrix M) : Differentiable ℂ fun z => (M z).det := by
  simp only [det_fin_two]
  exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))

/-- The adjugate of a holomorphic matrix is holomorphic. -/
theorem IsHolomorphicMatrix.adjugate {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsHolomorphicMatrix M) : IsHolomorphicMatrix fun z => (M z).adjugate := by
  have h : (fun z => (M z).adjugate) =
      fun z => (M z).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M z :=
    funext fun z => adjugate_eq_trace_smul_one_sub (M z)
  have h1 : IsHolomorphicMatrix fun _ : ℂ => (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    fun i j => differentiable_const _
  rw [h]
  exact (IsHolomorphicMatrix.smul hM.trace h1).sub hM

/-- The matrix of a list of letters at a holomorphic family of matrices is holomorphic. -/
theorem IsHolomorphicMatrix.listMatrix {α : Type*} {X : ℂ → α → Matrix (Fin 2) (Fin 2) ℂ}
    (hX : ∀ a, IsHolomorphicMatrix fun z => X z a) (L : List (α × Bool)) :
    IsHolomorphicMatrix fun z => listMatrix (X z) L := by
  induction L with
  | nil => exact fun i j => differentiable_const _
  | cons p L ih =>
    simp only [listMatrix_cons]
    refine IsHolomorphicMatrix.mul ?_ ih
    split_ifs
    · exact hX p.1
    · exact (hX p.1).adjugate

/-! ### The chart of a handle -/

variable {α : Type*} [DecidableEq α]

/-- **The chart of a handle.**  From a family `Y` of matrices and three more matrices `P`, a
family which differs from `Y` at the letters `a₀` and `b₀` only, where it takes the values `A`
and `B` of a handle whose commutator is, up to the determinants of `A` and `B`, the inverse of
the product `R₂ R₁` of the matrices of two lists of letters. -/
noncomputable def handleChart (a₀ b₀ : α) (R₁ R₂ : List (α × Bool))
    (Y : α → Matrix (Fin 2) (Fin 2) ℂ) (P : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    α → Matrix (Fin 2) (Fin 2) ℂ :=
  Function.update
    (Function.update Y a₀
      (handleFst (listMatrix Y R₂ * listMatrix Y R₁).adjugate
        (handleSnd (listMatrix Y R₂ * listMatrix Y R₁).adjugate (P 0) (P 1)) (P 2)))
    b₀ (handleSnd (listMatrix Y R₂ * listMatrix Y R₁).adjugate (P 0) (P 1))

/-- The chart of a handle is holomorphic. -/
theorem isHolomorphicMatrix_handleChart (a₀ b₀ : α) (R₁ R₂ : List (α × Bool))
    {Y : ℂ → α → Matrix (Fin 2) (Fin 2) ℂ} {P : ℂ → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hY : ∀ a, IsHolomorphicMatrix fun z => Y z a)
    (hP : ∀ j, IsHolomorphicMatrix fun z => P z j) (a : α) :
    IsHolomorphicMatrix fun z => handleChart a₀ b₀ R₁ R₂ (Y z) (P z) a := by
  have hD : IsHolomorphicMatrix fun z => (listMatrix (Y z) R₂ * listMatrix (Y z) R₁).adjugate :=
    ((IsHolomorphicMatrix.listMatrix hY R₂).mul (IsHolomorphicMatrix.listMatrix hY R₁)).adjugate
  have h1 : IsHolomorphicMatrix fun _ : ℂ => (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    fun i j => differentiable_const _
  have hB : IsHolomorphicMatrix fun z =>
      handleSnd (listMatrix (Y z) R₂ * listMatrix (Y z) R₁).adjugate (P z 0) (P z 1) :=
    (IsHolomorphicMatrix.smul ((hP 1).mul (hD.sub h1)).trace (hP 0)).sub
      (IsHolomorphicMatrix.smul ((hP 0).mul (hD.sub h1)).trace (hP 1))
  have hA : IsHolomorphicMatrix fun z =>
      handleFst (listMatrix (Y z) R₂ * listMatrix (Y z) R₁).adjugate
        (handleSnd (listMatrix (Y z) R₂ * listMatrix (Y z) R₁).adjugate (P z 0) (P z 1))
        (P z 2) :=
    ((hD.mul hB).mul (hP 2)).sub ((hP 2).mul hB.adjugate)
  by_cases hb : a = b₀
  · subst hb
    simpa only [handleChart, Function.update_self] using hB
  · by_cases ha : a = a₀
    · subst ha
      simpa only [handleChart, Function.update_of_ne hb, Function.update_self] using hA
    · simpa only [handleChart, Function.update_of_ne hb, Function.update_of_ne ha] using hY a

/-- Homogeneity of the matrix of a list in the matrices of two letters. -/
theorem listMatrix_update_update_smul {a b : α} (hab : a ≠ b)
    (Z : α → Matrix (Fin 2) (Fin 2) ℂ) (s t : ℂ) (L : List (α × Bool)) :
    listMatrix (Function.update (Function.update Z a (s • Z a)) b (t • Z b)) L =
      (s ^ letterCount a L * t ^ letterCount b L) • listMatrix Z L := by
  have h := listMatrix_update_smul (Function.update Z a (s • Z a)) b t L
  rw [Function.update_of_ne hab.symm, listMatrix_update_smul Z a s L] at h
  rw [h, smul_smul, mul_comm]

/-- A sum of traces of words at a family which is a multiple of the family `Z` at two letters,
weighted by powers of the determinants which make all terms homogeneous of the same degrees,
is a multiple of the sum at `Z`. -/
theorem sum_trace_listMatrix_mul_det_pow {a₀ b₀ : α} (hab : a₀ ≠ b₀) {K : Type*}
    (S : Finset K) (c : K → ℂ) (L : K → List (α × Bool)) (m n : K → ℕ) {d₂ d₁ : ℕ}
    (hm : ∀ k ∈ S, letterCount a₀ (L k) + 2 * (m k + 1) = d₂)
    (hn : ∀ k ∈ S, letterCount b₀ (L k) + 2 * (n k + 1) = d₁)
    {Z : α → Matrix (Fin 2) (Fin 2) ℂ} (hZa : (Z a₀).det = 1) (hZb : (Z b₀).det = 1) (s t : ℂ)
    {Ψ : α → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : Ψ = Function.update (Function.update Z a₀ (s • Z a₀)) b₀ (t • Z b₀)) :
    ∑ k ∈ S, c k * (listMatrix Ψ (L k)).trace * (Ψ a₀).det ^ (m k + 1) *
        (Ψ b₀).det ^ (n k + 1) =
      s ^ d₂ * t ^ d₁ * ∑ k ∈ S, c k * (listMatrix Z (L k)).trace := by
  subst hΨ
  rw [Function.update_of_ne hab, Function.update_self, Function.update_self, det_smul_fin_two,
    det_smul_fin_two, hZa, hZb, mul_one, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [listMatrix_update_update_smul hab, trace_smul, smul_eq_mul, ← hm k hk, ← hn k hk]
  ring

/-- For matrices `W₁`, `W₂` of determinant one, `W₁ (W₂ W₁)⁻¹ W₂ = 1`. -/
theorem mul_adjugate_mul_mul_eq_one {W₁ W₂ : Matrix (Fin 2) (Fin 2) ℂ} (h₁ : W₁.det = 1)
    (h₂ : W₂.det = 1) : W₁ * (W₂ * W₁).adjugate * W₂ = 1 := by
  rw [adjugate_mul_distrib, ← mul_assoc, mul_adjugate, h₁, one_smul, one_mul, adjugate_mul, h₂,
    one_smul]

/-- For matrices `W₁`, `W₂` of determinant one, `W₁ C W₂ = 1` gives `C = (W₂ W₁)⁻¹`. -/
theorem eq_adjugate_mul_of_mul_mul_eq_one {W₁ W₂ C : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : W₁.det = 1) (h₂ : W₂.det = 1) (h : W₁ * C * W₂ = 1) : C = (W₂ * W₁).adjugate := by
  have h3 : W₁.adjugate * (W₁ * C * W₂) * W₂.adjugate = C := by
    rw [← mul_assoc, ← mul_assoc, adjugate_mul, h₁, one_smul, one_mul, mul_assoc, mul_adjugate,
      h₂, one_smul, mul_one]
  rw [← h3, h, mul_one, adjugate_mul_distrib]

/-- The second matrix of a handle of quaternions is a quaternion. -/
theorem adjugate_handleSnd_eq_conjTranspose {D P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hD : D.adjugate = Dᴴ) (h₁ : P₁.adjugate = P₁ᴴ) (h₂ : P₂.adjugate = P₂ᴴ) :
    (handleSnd D P₁ P₂).adjugate = (handleSnd D P₁ P₂)ᴴ := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).adjugate = 1ᴴ := by
    rw [adjugate_one, conjTranspose_one]
  have hE := adjugate_sub_eq_conjTranspose hD h1
  exact adjugate_sub_eq_conjTranspose
    (adjugate_smul_eq_conjTranspose
      (star_trace_of_adjugate_eq_conjTranspose (adjugate_mul_eq_conjTranspose h₂ hE)) h₁)
    (adjugate_smul_eq_conjTranspose
      (star_trace_of_adjugate_eq_conjTranspose (adjugate_mul_eq_conjTranspose h₁ hE)) h₂)

/-- The first matrix of a handle of quaternions is a quaternion. -/
theorem adjugate_handleFst_eq_conjTranspose {D B P₃ : Matrix (Fin 2) (Fin 2) ℂ}
    (hD : D.adjugate = Dᴴ) (hB : B.adjugate = Bᴴ) (h₃ : P₃.adjugate = P₃ᴴ) :
    (handleFst D B P₃).adjugate = (handleFst D B P₃)ᴴ :=
  adjugate_sub_eq_conjTranspose
    (adjugate_mul_eq_conjTranspose (adjugate_mul_eq_conjTranspose hD hB) h₃)
    (adjugate_mul_eq_conjTranspose h₃ (adjugate_adjugate_eq_conjTranspose hB))

/-- **The chart of a handle at unitary matrices.**  If the determinants of the two matrices of
the handle do not vanish, the chart is, up to real multiples of these two matrices, a family of
unitary matrices at which the relation `R₁ [A, B] R₂ = 1` holds. -/
theorem exists_unitary_handleChart_eq {a₀ b₀ : α} (hab : a₀ ≠ b₀) {R₁ R₂ : List (α × Bool)}
    (hR₁ : ∀ p ∈ R₁, p.1 ≠ a₀ ∧ p.1 ≠ b₀) (hR₂ : ∀ p ∈ R₂, p.1 ≠ a₀ ∧ p.1 ≠ b₀)
    (u : α → specialUnitaryGroup (Fin 2) ℂ) (p : Fin 3 → specialUnitaryGroup (Fin 2) ℂ)
    (ha : (handleChart a₀ b₀ R₁ R₂ (fun a => (u a).1) (fun j => (p j).1) a₀).det ≠ 0)
    (hb : (handleChart a₀ b₀ R₁ R₂ (fun a => (u a).1) (fun j => (p j).1) b₀).det ≠ 0) :
    ∃ (U : α → specialUnitaryGroup (Fin 2) ℂ) (s t : ℂ),
      listMatrix (fun a => (U a).1) R₁ *
          ((U a₀).1 * (U b₀).1 * (U a₀).1.adjugate * (U b₀).1.adjugate) *
          listMatrix (fun a => (U a).1) R₂ = 1 ∧
      handleChart a₀ b₀ R₁ R₂ (fun a => (u a).1) (fun j => (p j).1) =
        Function.update (Function.update (fun a => (U a).1) a₀ (s • (U a₀).1)) b₀
          (t • (U b₀).1) := by
  set Y : α → Matrix (Fin 2) (Fin 2) ℂ := fun a => (u a).1 with hY
  set D := (listMatrix Y R₂ * listMatrix Y R₁).adjugate with hD
  set B := handleSnd D (p 0).1 (p 1).1 with hB
  set A := handleFst D B (p 2).1 with hA
  have hchart : handleChart a₀ b₀ R₁ R₂ Y (fun j => (p j).1) =
      Function.update (Function.update Y a₀ A) b₀ B := rfl
  rw [hchart] at ha hb ⊢
  rw [Function.update_of_ne hab, Function.update_self] at ha
  rw [Function.update_self] at hb
  have hYq : ∀ a, (Y a).adjugate = (Y a)ᴴ := fun a =>
    adjugate_eq_conjTranspose_of_mem_specialUnitaryGroup (u a).2
  have hpq : ∀ j, (p j).1.adjugate = (p j).1ᴴ := fun j =>
    adjugate_eq_conjTranspose_of_mem_specialUnitaryGroup (p j).2
  have hDq : D.adjugate = Dᴴ :=
    adjugate_adjugate_eq_conjTranspose (adjugate_mul_eq_conjTranspose
      (adjugate_listMatrix_eq_conjTranspose hYq R₂) (adjugate_listMatrix_eq_conjTranspose hYq R₁))
  have hBq : B.adjugate = Bᴴ := adjugate_handleSnd_eq_conjTranspose hDq (hpq 0) (hpq 1)
  have hAq : A.adjugate = Aᴴ := adjugate_handleFst_eq_conjTranspose hDq hBq (hpq 2)
  obtain ⟨r₂, hr₂, h0₂⟩ := exists_det_eq_sq_of_adjugate_eq_conjTranspose hAq
  obtain ⟨r₁, hr₁, h0₁⟩ := exists_det_eq_sq_of_adjugate_eq_conjTranspose hBq
  have hr₂0 : r₂ ≠ 0 := fun h => ha (by rw [h0₂ h, det_zero])
  have hr₁0 : r₁ ≠ 0 := fun h => hb (by rw [h0₁ h, det_zero])
  have hr₂' : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂0
  have hr₁' : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁0
  have hdetY : ∀ a, (Y a).det = 1 := fun a => (mem_specialUnitaryGroup_iff.1 (u a).2).2
  have hdetD : D.det = 1 := by
    rw [hD, det_adjugate, det_mul, det_listMatrix hdetY, det_listMatrix hdetY]
    simp
  have hcomm := handleFst_mul_mul_adjugate_mul_adjugate hdetD
    (trace_mul_handleSnd D (p 0).1 (p 1).1) (p 2).1
  have hMM : ((r₂ : ℂ)⁻¹ • A) * ((r₁ : ℂ)⁻¹ • B) * ((r₂ : ℂ)⁻¹ • A).adjugate *
      ((r₁ : ℂ)⁻¹ • B).adjugate = D := by
    rw [adjugate_smul_fin_two, adjugate_smul_fin_two, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, hcomm, smul_smul, hr₂, hr₁]
    have h1 : (r₂ : ℂ)⁻¹ * (r₁ : ℂ)⁻¹ * (r₂ : ℂ)⁻¹ * (r₁ : ℂ)⁻¹ * ((r₂ : ℂ) ^ 2 * (r₁ : ℂ) ^ 2) =
        1 := by
      field_simp
    rw [h1, one_smul]
  have hU : (fun a => ((Function.update (Function.update u a₀
        ⟨(r₂ : ℂ)⁻¹ • A, smul_mem_specialUnitaryGroup hAq hr₂0 hr₂⟩) b₀
        ⟨(r₁ : ℂ)⁻¹ • B, smul_mem_specialUnitaryGroup hBq hr₁0 hr₁⟩) a).1) =
      Function.update (Function.update Y a₀ ((r₂ : ℂ)⁻¹ • A)) b₀ ((r₁ : ℂ)⁻¹ • B) := by
    funext a
    by_cases h1 : a = b₀
    · subst h1
      rw [Function.update_self, Function.update_self]
    · by_cases h2 : a = a₀
      · subst h2
        rw [Function.update_of_ne h1, Function.update_self, Function.update_of_ne h1,
          Function.update_self]
      · rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h1,
          Function.update_of_ne h2]
  refine ⟨Function.update (Function.update u a₀
      ⟨(r₂ : ℂ)⁻¹ • A, smul_mem_specialUnitaryGroup hAq hr₂0 hr₂⟩) b₀
      ⟨(r₁ : ℂ)⁻¹ • B, smul_mem_specialUnitaryGroup hBq hr₁0 hr₁⟩, r₂, r₁, ?_, ?_⟩
  · have e₁ : listMatrix (Function.update (Function.update Y a₀ ((r₂ : ℂ)⁻¹ • A)) b₀
        ((r₁ : ℂ)⁻¹ • B)) R₁ = listMatrix Y R₁ :=
      listMatrix_congr fun q hq => by
        rw [Function.update_of_ne (hR₁ q hq).2, Function.update_of_ne (hR₁ q hq).1]
    have e₂ : listMatrix (Function.update (Function.update Y a₀ ((r₂ : ℂ)⁻¹ • A)) b₀
        ((r₁ : ℂ)⁻¹ • B)) R₂ = listMatrix Y R₂ :=
      listMatrix_congr fun q hq => by
        rw [Function.update_of_ne (hR₂ q hq).2, Function.update_of_ne (hR₂ q hq).1]
    rw [hU, e₁, e₂, Function.update_of_ne hab, Function.update_self, Function.update_self, hMM]
    exact mul_adjugate_mul_mul_eq_one (det_listMatrix hdetY R₁) (det_listMatrix hdetY R₂)
  · rw [hU, Function.update_of_ne hab, Function.update_self, Function.update_self, smul_smul,
      smul_smul, mul_inv_cancel₀ hr₂', mul_inv_cancel₀ hr₁', one_smul, one_smul]
    funext a
    by_cases h1 : a = b₀
    · subst h1
      rw [Function.update_self, Function.update_self]
    · by_cases h2 : a = a₀
      · subst h2
        rw [Function.update_of_ne h1, Function.update_self, Function.update_of_ne h1,
          Function.update_self]
      · rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h1,
          Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h2]

end CharacterVariety
