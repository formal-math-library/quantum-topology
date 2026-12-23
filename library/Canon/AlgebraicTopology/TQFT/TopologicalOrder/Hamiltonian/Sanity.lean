/-
Tests of many-body quantum systems: the Hamiltonian as an operator, its energy levels, the
ground energy, the ground states and the excited states.
-/
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Hamiltonian
import Canon.Lemmas.Quantum.DiagonalLevels
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section

namespace ManyBodyQuantumSystem.Sanity

open Module.End

section General

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  (S : ManyBodyQuantumSystem ι L)

/-- The Hamiltonian sends the basis vector `e_j` to the combination of the basis vectors given by
the `j`-th column of the matrix. -/
theorem operator_basis (j : ι) :
    S.operator (S.basis j) = ∑ i, S.hamiltonian i j • S.basis i := by
  have h := Matrix.toLin_self S.basis.toBasis S.basis.toBasis S.hamiltonian j
  simpa [operator] using h

/-- The matrix entries are the entries of the operator relative to the orthonormal basis:
`⟪e_i, H e_j⟫ = H i j`. -/
theorem inner_basis_operator_basis (i j : ι) :
    inner ℂ (S.basis i) (S.operator (S.basis j)) = S.hamiltonian i j := by
  rw [operator_basis, inner_sum]
  simp [inner_smul_right, orthonormal_iff_ite.1 S.basis.orthonormal]

/-- The matrix of the operator in the basis of the system is the given matrix. -/
theorem toMatrix_operator :
    LinearMap.toMatrix S.basis.toBasis S.basis.toBasis S.operator = S.hamiltonian :=
  LinearMap.toMatrix_toLin _ _ _

/-- The Hamiltonian is a self-adjoint operator on the Hilbert space. -/
theorem isSymmetric_operator : S.operator.IsSymmetric :=
  (Matrix.isSymmetric_toLin_iff S.basis).2 S.isHermitian

omit [DecidableEq ι] in
/-- The Hilbert space of a system is finite-dimensional, of dimension the number of
configurations. -/
theorem finrank_eq_card (T : ManyBodyQuantumSystem ι L) : Module.finrank ℂ L = Fintype.card ι :=
  Module.finrank_eq_card_basis T.basis.toBasis

/-- A real number is an energy level exactly when the Hamiltonian has an eigenvector with that
eigenvalue. -/
theorem mem_energyLevels_iff (E : ℝ) :
    E ∈ S.energyLevels ↔ ∃ ψ : L, ψ ≠ 0 ∧ S.operator ψ = (E : ℂ) • ψ := by
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := HasEigenvalue.exists_hasEigenvector h
    exact ⟨ψ, hψ.2, mem_eigenspace_iff.1 hψ.1⟩
  · rintro ⟨ψ, hψ, h⟩
    exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 h, hψ⟩

/-- Every eigenvalue of the Hamiltonian is real, so it is an energy level. -/
theorem exists_mem_energyLevels_of_hasEigenvalue {μ : ℂ} (h : S.operator.HasEigenvalue μ) :
    ∃ E ∈ S.energyLevels, (E : ℂ) = μ := by
  have hre : ((μ.re : ℝ) : ℂ) = μ :=
    Complex.conj_eq_iff_re.1 ((isSymmetric_operator S).conj_eigenvalue_eq_self h)
  refine ⟨μ.re, ?_, hre⟩
  show S.operator.HasEigenvalue ((μ.re : ℝ) : ℂ)
  rwa [hre]

/-- A system has finitely many energy levels. -/
theorem finite_energyLevels : S.energyLevels.Finite := by
  have := S.basis.toBasis.finiteDimensional_of_finite
  exact (finite_hasEigenvalue S.operator).preimage Complex.ofReal_injective.injOn

/-- A system on a non-zero Hilbert space has an energy level. -/
theorem nonempty_energyLevels [Nontrivial L] : S.energyLevels.Nonempty := by
  have := S.basis.toBasis.finiteDimensional_of_finite
  obtain ⟨μ, hμ⟩ := exists_eigenvalue S.operator
  obtain ⟨E, hE, -⟩ := exists_mem_energyLevels_of_hasEigenvalue S hμ
  exact ⟨E, hE⟩

end General

/-! ### One qubit -/

/-- The qubit `ℂ²` with its standard basis and a Hermitian `2 × 2` matrix as Hamiltonian. -/
def qubit (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) :
    ManyBodyQuantumSystem (Fin 2) (Qudit 2) where
  basis := EuclideanSpace.basisFun (Fin 2) ℂ
  hamiltonian := A
  isHermitian := hA

/-- On the qubit the Hamiltonian acts on coordinate vectors by the matrix. -/
theorem qubit_operator_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) (ψ : Qudit 2) :
    (qubit A hA).operator ψ = WithLp.toLp 2 (A.mulVec (WithLp.ofLp ψ)) :=
  rfl

/-- The energy levels of a qubit are the real eigenvalues of its matrix. -/
theorem mem_energyLevels_qubit_iff (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) (E : ℝ) :
    E ∈ (qubit A hA).energyLevels ↔ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A.mulVec v = (E : ℂ) • v := by
  rw [mem_energyLevels_iff]
  constructor
  · rintro ⟨ψ, hψ, h⟩
    refine ⟨WithLp.ofLp ψ, fun h0 => hψ (WithLp.ofLp_injective 2 h0), ?_⟩
    rw [qubit_operator_apply] at h
    exact congrArg WithLp.ofLp h
  · rintro ⟨v, hv, h⟩
    refine ⟨WithLp.toLp 2 v, fun h0 => hv (WithLp.toLp_injective 2 h0), ?_⟩
    rw [qubit_operator_apply]
    exact congrArg (WithLp.toLp 2) h

/-- Every system on the qubit has an energy level: a Hermitian matrix has a real eigenvalue. -/
theorem nonempty_energyLevels_of_qubit (S : ManyBodyQuantumSystem (Fin 2) (Qudit 2)) :
    S.energyLevels.Nonempty :=
  nonempty_energyLevels S

/-- The Pauli matrix `Z = diag(1, -1)` is Hermitian. -/
theorem isHermitian_pauliZ : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- The Pauli matrix `X`, with zero diagonal, is Hermitian. -/
theorem isHermitian_pauliX : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- The Pauli matrix `Y`, with entries `-i` above and `i` below the diagonal, is Hermitian. -/
theorem isHermitian_pauliY :
    (!![0, -Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- The qubit with Hamiltonian `Z = diag(1, -1)` has exactly the energy levels `1` and `-1`. -/
theorem energyLevels_qubit_pauliZ :
    (qubit !![1, 0; 0, -1] isHermitian_pauliZ).energyLevels = {1, -1} := by
  ext E
  rw [mem_energyLevels_qubit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun hv1 => hv (funext fun i => by fin_cases i <;> assumption)
      right
      have : (E : ℂ) = -1 := by
        have h1' : ((E : ℂ) + 1) * v 1 = 0 := by linear_combination -h1
        rcases mul_eq_zero.1 h1' with h | h
        · linear_combination h
        · exact absurd h hv1
      exact_mod_cast this
    · left
      have : (E : ℂ) = 1 := by
        have h0' : ((E : ℂ) - 1) * v 0 = 0 := by linear_combination -h0
        rcases mul_eq_zero.1 h0' with h | h
        · linear_combination h
        · exact absurd h hv0
      exact_mod_cast this
  · rintro (rfl | rfl)
    · refine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), ?_⟩
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨![0, 1], fun h => one_ne_zero (congrFun h 1), ?_⟩
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The qubit with Hamiltonian `X` has the energy levels `1` and `-1`, although the diagonal
entries of `X` are `0`. -/
theorem energyLevels_qubit_pauliX :
    (qubit !![0, 1; 1, 0] isHermitian_pauliX).energyLevels = {1, -1} := by
  ext E
  rw [mem_energyLevels_qubit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have hsq : ((E : ℂ) ^ 2 - 1) * v 0 = 0 := by
      linear_combination (-(E : ℂ)) * h0 - h1
    have hsq' : ((E : ℂ) ^ 2 - 1) * v 1 = 0 := by
      linear_combination (-(E : ℂ)) * h1 - h0
    have hE : (E : ℂ) ^ 2 - 1 = 0 := by
      by_contra hne
      have e0 : v 0 = 0 := (mul_eq_zero.1 hsq).resolve_left hne
      have e1 : v 1 = 0 := (mul_eq_zero.1 hsq').resolve_left hne
      exact hv (funext fun i => by fin_cases i <;> assumption)
    have hE' : (E - 1) * (E + 1) = 0 := by
      have : ((E : ℂ) - 1) * ((E : ℂ) + 1) = 0 := by linear_combination hE
      exact_mod_cast this
    rcases mul_eq_zero.1 hE' with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · refine ⟨![1, 1], fun h => one_ne_zero (congrFun h 0), ?_⟩
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1, -1], fun h => one_ne_zero (congrFun h 0), ?_⟩
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The number `0` is not an energy level of the qubit with Hamiltonian `Z`. -/
theorem zero_notMem_energyLevels_qubit_pauliZ :
    (0 : ℝ) ∉ (qubit !![1, 0; 0, -1] isHermitian_pauliZ).energyLevels := by
  rw [energyLevels_qubit_pauliZ]
  norm_num

/-- The ground energy of a system on a non-zero Hilbert space is one of its energy levels. -/
theorem groundEnergy_mem_energyLevels {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] (S : ManyBodyQuantumSystem ι L)
    [Nontrivial L] : S.groundEnergy ∈ S.energyLevels :=
  (nonempty_energyLevels S).csInf_mem (finite_energyLevels S)

/-- The ground energy of a system is at most every energy level: it is the lowest one. -/
theorem groundEnergy_le {ι L : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] (S : ManyBodyQuantumSystem ι L) {E : ℝ} (hE : E ∈ S.energyLevels) :
    S.groundEnergy ≤ E :=
  csInf_le (finite_energyLevels S).bddBelow hE

/-- The ground energy of the qubit with Hamiltonian `Z = diag(1, -1)` is `-1`, the lower of its
two energy levels. -/
theorem groundEnergy_qubit_pauliZ :
    (qubit !![1, 0; 0, -1] isHermitian_pauliZ).groundEnergy = -1 := by
  have h : IsLeast ({1, -1} : Set ℝ) (-1) :=
    ⟨by simp, by rintro x (rfl | rfl) <;> norm_num⟩
  rw [groundEnergy, energyLevels_qubit_pauliZ]
  exact h.csInf_eq

/-- The ground energy of the qubit with Hamiltonian `X` is `-1` as well. -/
theorem groundEnergy_qubit_pauliX :
    (qubit !![0, 1; 1, 0] isHermitian_pauliX).groundEnergy = -1 := by
  have h : IsLeast ({1, -1} : Set ℝ) (-1) :=
    ⟨by simp, by rintro x (rfl | rfl) <;> norm_num⟩
  rw [groundEnergy, energyLevels_qubit_pauliX]
  exact h.csInf_eq

/-- The qubit with Hamiltonian `Y` sends the first basis vector to `i` times the second: the
operator acts by the columns of the matrix. -/
theorem qubit_pauliY_operator_single :
    (qubit !![0, -Complex.I; Complex.I, 0] isHermitian_pauliY).operator
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) =
      Complex.I • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  rw [qubit_operator_apply]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- A matrix that is not Hermitian is the Hamiltonian of no system. -/
theorem hamiltonian_ne_of_not_isHermitian (S : ManyBodyQuantumSystem (Fin 2) (Qudit 2)) :
    S.hamiltonian ≠ !![0, 1; 0, 0] := by
  intro h
  have := congrFun (congrFun (h ▸ S.isHermitian) 0) 1
  simp [Matrix.conjTranspose_apply] at this

/-! ### Ground states and excited states -/

section Ground

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  (S : ManyBodyQuantumSystem ι L)

/-- The zero Hilbert space has no energy level, and there the ground energy is `0` by
default. -/
theorem groundEnergy_of_subsingleton [Subsingleton L] : S.groundEnergy = 0 := by
  have h : S.energyLevels = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun E hE => ?_
    obtain ⟨ψ, hψ, -⟩ := (mem_energyLevels_iff S E).1 hE
    exact hψ (Subsingleton.elim ψ 0)
  rw [groundEnergy, h, Real.sInf_empty]

/-- A vector is a ground state exactly when the Hamiltonian multiplies it by the ground
energy. -/
theorem mem_groundStateSpace_iff (ψ : L) :
    ψ ∈ S.groundStateSpace ↔ S.operator ψ = (S.groundEnergy : ℂ) • ψ :=
  mem_eigenspace_iff

/-- A system on a non-zero Hilbert space has a non-zero ground state. -/
theorem groundStateSpace_ne_bot [Nontrivial L] : S.groundStateSpace ≠ ⊥ :=
  groundEnergy_mem_energyLevels S

/-- The eigenvectors of an energy level above the ground energy are excited states. -/
theorem eigenspace_le_excitedStateSpace {E : ℝ} (hE : E ∈ S.energyLevels)
    (h : S.groundEnergy < E) : S.operator.eigenspace (E : ℂ) ≤ S.excitedStateSpace :=
  le_iSup_of_le E (le_iSup_of_le hE (le_iSup_of_le h le_rfl))

/-- The first excited states are excited states. -/
theorem firstExcitedStateSpace_le_excitedStateSpace :
    S.firstExcitedStateSpace ≤ S.excitedStateSpace :=
  iSup₂_le fun _ hE => eigenspace_le_excitedStateSpace S hE.1.1 hE.1.2

/-- Only the zero vector is both a ground state and an excited state. -/
theorem disjoint_groundStateSpace_excitedStateSpace :
    Disjoint S.groundStateSpace S.excitedStateSpace := by
  refine (eigenspaces_iSupIndep S.operator (S.groundEnergy : ℂ)).mono_right ?_
  refine iSup_le fun E => iSup_le fun _ => iSup_le fun hlt => ?_
  exact le_iSup₂_of_le (E : ℂ) (fun h => hlt.ne' (Complex.ofReal_injective h)) le_rfl

/-- Every vector is the sum of a ground state and an excited state: the Hamiltonian is
diagonalisable and its eigenvalues are real. -/
theorem groundStateSpace_sup_excitedStateSpace :
    S.groundStateSpace ⊔ S.excitedStateSpace = ⊤ := by
  have := S.basis.toBasis.finiteDimensional_of_finite
  have htop : (⨆ μ : ℂ, S.operator.eigenspace μ) = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff]
    exact (isSymmetric_operator S).orthogonalComplement_iSup_eigenspaces_eq_bot
  rw [eq_top_iff, ← htop]
  refine iSup_le fun μ => ?_
  by_cases hμ : S.operator.eigenspace μ = ⊥
  · rw [hμ]
    exact bot_le
  obtain ⟨E, hE, rfl⟩ := exists_mem_energyLevels_of_hasEigenvalue S hμ
  rcases (csInf_le (finite_energyLevels S).bddBelow hE).eq_or_lt with h | h
  · refine le_sup_of_le_left ?_
    rw [groundStateSpace, groundEnergy, h]
  · exact le_sup_of_le_right (eigenspace_le_excitedStateSpace S hE h)

/-- The ground states and the excited states are complementary subspaces of the Hilbert
space. -/
theorem isCompl_groundStateSpace_excitedStateSpace :
    IsCompl S.groundStateSpace S.excitedStateSpace :=
  ⟨disjoint_groundStateSpace_excitedStateSpace S,
    codisjoint_iff.2 (groundStateSpace_sup_excitedStateSpace S)⟩

end Ground

/-! ### Diagonal Hamiltonians -/

/-- The system on `ℂⁿ` with its standard basis whose Hamiltonian is the diagonal matrix with
the real entries `d i`. -/
def diagonal {n : ℕ} (d : Fin n → ℝ) : ManyBodyQuantumSystem (Fin n) (Qudit n) where
  basis := EuclideanSpace.basisFun (Fin n) ℂ
  hamiltonian := Matrix.diagonal fun i => (d i : ℂ)
  isHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _
    (funext fun i => Complex.conj_ofReal (d i))

/-- The Hamiltonian of a diagonal system multiplies the `i`-th coordinate by `d i`. -/
theorem diagonal_operator {n : ℕ} (d : Fin n → ℝ) :
    (diagonal d).operator = (Quantum.diagonalHamiltonian d : Qudit n →ₗ[ℂ] Qudit n) := by
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rfl

/-- The energy levels of a diagonal system are its diagonal entries. -/
theorem energyLevels_diagonal {n : ℕ} (d : Fin n → ℝ) :
    (diagonal d).energyLevels = Set.range d := by
  ext E
  rw [energyLevels, Set.mem_ofPred_eq, diagonal_operator]
  exact Quantum.hasEigenvalue_diagonalHamiltonian_iff d E

/-- The ground energy of a diagonal system is the least of its diagonal entries. -/
theorem groundEnergy_diagonal {n : ℕ} (d : Fin n → ℝ) {m : ℝ} (hm : IsLeast (Set.range d) m) :
    (diagonal d).groundEnergy = m := by
  rw [groundEnergy, energyLevels_diagonal]
  exact hm.csInf_eq

/-- The three-level system with the energies `0 < 1 < 2` has the ground energy `0`. -/
theorem groundEnergy_diagonal_three : (diagonal ![0, 1, 2]).groundEnergy = 0 :=
  groundEnergy_diagonal _ ⟨⟨0, rfl⟩, by
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp⟩

/-- The ground states of the system with the energies `0 < 1 < 2` are the multiples of the
first basis vector. -/
theorem mem_groundStateSpace_diagonal_three (ψ : Qudit 3) :
    ψ ∈ (diagonal ![0, 1, 2]).groundStateSpace ↔ ψ 1 = 0 ∧ ψ 2 = 0 := by
  rw [groundStateSpace, groundEnergy_diagonal_three, diagonal_operator,
    Quantum.mem_eigenspace_diagonalHamiltonian_iff]
  simp [Fin.forall_fin_succ]

/-- In the system with the energies `1` and `-1` the ground states are the multiples of the
second basis vector, which the Hamiltonian does not kill. -/
theorem mem_groundStateSpace_diagonal_pauliZ (ψ : Qudit 2) :
    ψ ∈ (diagonal ![1, -1]).groundStateSpace ↔ ψ 0 = 0 := by
  have h : (diagonal ![1, -1]).groundEnergy = -1 :=
    groundEnergy_diagonal _ ⟨⟨1, rfl⟩, by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp⟩
  rw [groundStateSpace, h, diagonal_operator, Quantum.mem_eigenspace_diagonalHamiltonian_iff]
  norm_num [Fin.forall_fin_succ]

/-- A ground level can be degenerate: with the energies `0, 0, 1` the ground states form the
plane of the first two basis vectors. -/
theorem mem_groundStateSpace_diagonal_degenerate (ψ : Qudit 3) :
    ψ ∈ (diagonal ![0, 0, 1]).groundStateSpace ↔ ψ 2 = 0 := by
  have h : (diagonal ![0, 0, 1]).groundEnergy = 0 :=
    groundEnergy_diagonal _ ⟨⟨0, rfl⟩, by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp⟩
  rw [groundStateSpace, h, diagonal_operator, Quantum.mem_eigenspace_diagonalHamiltonian_iff]
  simp [Fin.forall_fin_succ]

/-- The excited states of the system with the energies `0 < 1 < 2` are the vectors without a
component along the ground state: the span of the second and the third basis vector. -/
theorem mem_excitedStateSpace_diagonal_three (ψ : Qudit 3) :
    ψ ∈ (diagonal ![0, 1, 2]).excitedStateSpace ↔ ψ 0 = 0 := by
  have h : (diagonal ![0, 1, 2]).excitedStateSpace =
      ⨆ (E : ℝ) (_ : E ∈ Set.range ![(0 : ℝ), 1, 2] ∧ (0 : ℝ) < E),
        eigenspace (Quantum.diagonalHamiltonian ![(0 : ℝ), 1, 2] : Qudit 3 →ₗ[ℂ] Qudit 3)
          (E : ℂ) := by
    rw [excitedStateSpace, groundEnergy_diagonal_three, energyLevels_diagonal, diagonal_operator]
    simp only [iSup_and]
  rw [h, Quantum.mem_iSup_eigenspace_diagonalHamiltonian_iff]
  simp [Fin.forall_fin_succ]

/-- The first excited states of the system with the energies `0 < 1 < 2` are the multiples of
the second basis vector: the third one is excited, but not in the first excited level. -/
theorem mem_firstExcitedStateSpace_diagonal_three (ψ : Qudit 3) :
    ψ ∈ (diagonal ![0, 1, 2]).firstExcitedStateSpace ↔ ψ 0 = 0 ∧ ψ 2 = 0 := by
  have hset : {E' ∈ (diagonal ![0, 1, 2]).energyLevels | (diagonal ![0, 1, 2]).groundEnergy < E'}
      = {1, 2} := by
    rw [groundEnergy_diagonal_three, energyLevels_diagonal]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      fin_cases i <;> simp at hi ⊢
    · rintro (rfl | rfl)
      · exact ⟨⟨1, rfl⟩, one_pos⟩
      · exact ⟨⟨2, rfl⟩, two_pos⟩
  have h : (diagonal ![0, 1, 2]).firstExcitedStateSpace =
      ⨆ (E : ℝ) (_ : IsLeast ({1, 2} : Set ℝ) E),
        eigenspace (Quantum.diagonalHamiltonian ![(0 : ℝ), 1, 2] : Qudit 3 →ₗ[ℂ] Qudit 3)
          (E : ℂ) := by
    rw [firstExcitedStateSpace, hset, diagonal_operator]
  have h1 : IsLeast ({1, 2} : Set ℝ) 1 :=
    ⟨Set.mem_insert _ _, by rintro x (rfl | rfl) <;> norm_num⟩
  have h0 : ¬ IsLeast ({1, 2} : Set ℝ) 0 := fun h => by
    rcases h.1 with h | h <;> norm_num at h
  have h2 : ¬ IsLeast ({1, 2} : Set ℝ) 2 := fun h => by
    have := h.2 (Set.mem_insert (1 : ℝ) {2})
    norm_num at this
  rw [h, Quantum.mem_iSup_eigenspace_diagonalHamiltonian_iff]
  simp [Fin.forall_fin_succ, h0, h1, h2]

/-- A system with a single energy level has no excited state but the zero vector. -/
theorem excitedStateSpace_diagonal_zero : (diagonal ![0, 0]).excitedStateSpace = ⊥ := by
  have h : (diagonal ![0, 0]).groundEnergy = 0 :=
    groundEnergy_diagonal _ ⟨⟨0, rfl⟩, by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp⟩
  rw [excitedStateSpace, h, energyLevels_diagonal]
  refine iSup_eq_bot.2 fun E => iSup_eq_bot.2 fun hE => iSup_eq_bot.2 fun hlt => ?_
  obtain ⟨i, rfl⟩ := hE
  fin_cases i <;> simp at hlt

/-- In the system with the energies `0 < 1 < 2` the minimal excited states are the multiples of
the second basis vector and those of the third: both excited levels count, not the lower alone. -/
theorem isMinimalExcitedState_diagonal_three (ψ : Qudit 3) :
    (diagonal ![0, 1, 2]).IsMinimalExcitedState ψ ↔
      ψ 0 = 0 ∧ (ψ 1 = 0 ∧ ψ 2 ≠ 0 ∨ ψ 1 ≠ 0 ∧ ψ 2 = 0) := by
  have hψ : ψ = 0 ↔ ψ 0 = 0 ∧ ψ 1 = 0 ∧ ψ 2 = 0 := by
    rw [PiLp.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp
  rw [IsMinimalExcitedState, groundEnergy_diagonal_three, energyLevels_diagonal, diagonal_operator,
    Ne, hψ]
  simp only [Set.exists_range_iff, Quantum.mem_eigenspace_diagonalHamiltonian_iff,
    Fin.exists_fin_succ, Fin.forall_fin_succ]
  simp
  tauto

/-! ### Correlation functions -/

/-- The correlation function of the Pauli matrices `X` and `Y` in the first basis state is
`⟨0|Y X|0⟩ = -i`: the first operator of the list acts first. -/
theorem correlationFunction_pauli :
    LinearMap.correlationFunction [(qubit _ isHermitian_pauliX).operator,
      (qubit _ isHermitian_pauliY).operator] (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) =
      -Complex.I := by
  simp [LinearMap.correlationFunction, qubit_operator_apply, PiLp.inner_apply, dotProduct]

end ManyBodyQuantumSystem.Sanity

end
