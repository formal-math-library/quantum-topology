import Canon.AlgebraicTopology.TQFT.TopologicalOrder.EnergyCurrent
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

section

open Matrix Filter Asymptotics Topology ManyBodyQuantumSystem

noncomputable section

namespace ManyBodyQuantumSystem.EnergyCurrentSanity

/-- The two-level Hamiltonian `diag(0, log 2)`. -/
def D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, (Real.log 2 : ℂ)]

theorem exp_neg_D : NormedSpace.exp (-D) = diagonal ![1, 2⁻¹] := by
  rw [D, diagonal_neg, exp_diagonal, Pi.exp_def]
  congr 1
  funext i
  fin_cases i
  · simp
  · simp [← Complex.exp_eq_exp_ℂ, Complex.exp_neg, Complex.exp_log two_ne_zero]

/-- `Z = 1 + e^{-log 2} = 3/2`. -/
theorem partitionFunction_D : partitionFunction D = 3 / 2 := by
  rw [partitionFunction, exp_neg_D, trace_diagonal, Fin.sum_univ_two]
  norm_num

/-- The Gibbs state of `diag(0, log 2)` is `diag(2/3, 1/3)`. -/
theorem gibbsState_D : gibbsState D = diagonal ![2 / 3, 1 / 3] := by
  rw [gibbsState, partitionFunction_D, exp_neg_D]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The ground-state population `⟨diag(1, 0)⟩` of `diag(0, log 2)` is `2/3`. -/
theorem thermalAverage_D : thermalAverage D (diagonal ![1, 0]) = 2 / 3 := by
  rw [thermalAverage, gibbsState_D, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two]
  norm_num

/-- The thermal average is normalised: `⟨1⟩ = 1` whenever `Z ≠ 0`. -/
theorem thermalAverage_one {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (hZ : partitionFunction H ≠ 0) : thermalAverage H 1 = 1 := by
  rw [thermalAverage, Matrix.mul_one, gibbsState, trace_smul, smul_eq_mul, ← partitionFunction,
    inv_mul_cancel₀ hZ]

/-- On the zero space the partition function and the Gibbs state are `0`. -/
theorem partitionFunction_gibbsState_fin_zero (H : Matrix (Fin 0) (Fin 0) ℂ) :
    partitionFunction H = 0 ∧ gibbsState H = 0 := by
  refine ⟨by simp [partitionFunction], ?_⟩
  ext i
  exact i.elim0

/-- Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `Y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

theorem pauli_comm :
    -(Complex.I • (pauliX * pauliY - pauliY * pauliX)) = !![2, 0; 0, -2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, Complex.ext_iff] <;> norm_num

/-- `f̂_{01} = -i[X, Y] = 2Z` for the terms `(X, Y)`. -/
theorem energyCurrentOp_pauli : energyCurrentOp ![pauliX, pauliY] 0 1 = !![2, 0; 0, -2] := by
  show -(Complex.I • (pauliX * pauliY - pauliY * pauliX)) = _
  exact pauli_comm

/-- The microscopic current is Hermitian when the terms are. -/
theorem isHermitian_energyCurrentOp {ι n : Type*} [Fintype n] [DecidableEq n]
    (h : ι → Matrix n n ℂ) (hh : ∀ i, (h i).IsHermitian) (j k : ι) :
    (energyCurrentOp h j k).IsHermitian := by
  show (energyCurrentOp h j k)ᴴ = energyCurrentOp h j k
  simp only [energyCurrentOp, conjTranspose_neg, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_mul, (hh j).eq, (hh k).eq, Complex.star_def, Complex.conj_I, neg_smul,
    smul_sub]
  abel

/-- Heisenberg equation: `∑_k f̂_{jk} = -i[H_j, H]` for `H = ∑_k H_k`. -/
theorem sum_energyCurrentOp {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (h : ι → Matrix n n ℂ) (j : ι) :
    ∑ k, energyCurrentOp h j k = -(Complex.I • (h j * ∑ k, h k - (∑ k, h k) * h j)) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  rfl

/-- `f(X, Y) = ⟨2Z⟩ = 2/3` in the Gibbs state of `diag(0, log 2)`. -/
theorem thermalCurrent_pauli : thermalCurrent D pauliX pauliY = 2 / 3 := by
  rw [thermalCurrent, pauli_comm, thermalAverage, gibbsState_D]
  simp [Matrix.trace, Fin.sum_univ_two]
  norm_num

/-- In equilibrium no energy flows into the whole Hamiltonian: `f(A, H) = 0`. -/
theorem thermalCurrent_hamiltonian {n : Type*} [Fintype n] [DecidableEq n] (H A : Matrix n n ℂ) :
    thermalCurrent H A H = 0 := by
  have hc : Commute (gibbsState H) H :=
    ((Commute.refl H).neg_left.exp_left).smul_left _
  have key : trace (gibbsState H * (A * H)) = trace (gibbsState H * (H * A)) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hc.eq]
  simp only [thermalCurrent, thermalAverage, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_sub,
    trace_neg, trace_smul, trace_sub, key, sub_self, smul_zero, neg_zero]

/-- The decomposition `D = X + Y + (D - X - Y)`. -/
def h3 : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliX, pauliY, D - pauliX - pauliY]

theorem sum_h3 : ∑ i, h3 i = D := by
  rw [Fin.sum_univ_three]
  show pauliX + pauliY + (D - pauliX - pauliY) = D
  abel

/-- For `D = X + Y + (D - X - Y)` the current from term `1` to term `0` is `2/3`. -/
theorem energyCurrent_h3 : energyCurrent h3 0 1 = 2 / 3 := by
  rw [energyCurrent, sum_h3]
  exact thermalCurrent_pauli

/-- Stationarity: the net thermal energy current into any term vanishes, `∑_k f_{jk} = 0`. -/
theorem sum_energyCurrent_eq_zero {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (h : ι → Matrix n n ℂ) (j : ι) : ∑ k, energyCurrent h j k = 0 := by
  have hk : ∀ k, energyCurrent h j k = thermalAverage (∑ i, h i) (energyCurrentOp h j k) :=
    fun _ => rfl
  rw [Finset.sum_congr rfl fun k _ => hk k]
  simp only [thermalAverage]
  rw [← trace_sum, ← Finset.mul_sum, sum_energyCurrentOp]
  exact thermalCurrent_hamiltonian _ _

section TwoCurrents

variable {Λ : Type*} [PseudoMetricSpace Λ]

/-- A real 2-current vanishes when its first two sites coincide. -/
theorem twoCurrent_apply_self_left (h : TwoCurrent Λ ℝ) (j l : Λ) : h.toFun j j l = 0 := by
  have := h.antisymm_left j j l
  linarith

/-- A real 2-current vanishes when its last two sites coincide. -/
theorem twoCurrent_apply_self_right (h : TwoCurrent Λ ℝ) (j k : Λ) : h.toFun j k k = 0 := by
  have := h.antisymm_right j k k
  linarith

/-- Non-instance: the constant function `1` is not a 2-current on a nonempty lattice. -/
theorem not_twoCurrent_const [Nonempty Λ] : ¬ ∃ h : TwoCurrent Λ ℝ, ∀ j k l, h.toFun j k l = 1 := by
  rintro ⟨h, h1⟩
  obtain ⟨j⟩ := ‹Nonempty Λ›
  have := twoCurrent_apply_self_left h j j
  rw [h1] at this
  exact one_ne_zero this

/-- The decay profile of a 2-current tends to `0`. -/
theorem twoCurrent_tendsto_decay {M : Type*} [SeminormedAddCommGroup M] (h : TwoCurrent Λ M) :
    Tendsto h.decay atTop (𝓝 0) := by
  simpa using h.superpolynomialDecay_decay 0

/-- The boundary of a real 2-current is antisymmetric. -/
theorem boundary_swap [Fintype Λ] (h : TwoCurrent Λ ℝ) (k l : Λ) :
    h.boundary l k = -h.boundary k l := by
  rw [TwoCurrent.boundary, TwoCurrent.boundary, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => h.antisymm_right j k l

/-- The boundary of a real 2-current is conserved: `∑_k (∂h)_{kl} = 0`. -/
theorem sum_boundary [Fintype Λ] (h : TwoCurrent Λ ℝ) (l : Λ) :
    ∑ k, h.boundary k l = 0 := by
  have h1 : ∑ k, h.boundary k l = ∑ k, ∑ j, -h.toFun k j l :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => h.antisymm_left k j l
  have h2 : ∑ k, ∑ j, -h.toFun k j l = -∑ k, h.boundary k l := by
    rw [Finset.sum_comm]
    simp [TwoCurrent.boundary, Finset.sum_neg_distrib]
  linarith

/-- On a finite lattice the boundary is the unconditional sum: `(∂h)_{kl} = ∑' j, h_{jkl}`. -/
theorem boundary_eq_tsum [Fintype Λ] {M : Type*} [SeminormedAddCommGroup M]
    (h : TwoCurrent Λ M) (k l : Λ) : h.boundary k l = ∑' j, h.toFun j k l :=
  (tsum_fintype _).symm

end TwoCurrents

/-- Three sites `0, 1, 2` on a line. -/
local instance : PseudoMetricSpace (Fin 3) :=
  PseudoMetricSpace.induced (fun i : Fin 3 => ((i : ℕ) : ℝ)) inferInstance

/-- The Levi-Civita symbol `ε_{jkl} = (k - j)(l - j)(l - k)/2` on three sites. -/
def eps (j k l : Fin 3) : ℝ := (((k : ℕ) : ℝ) - j) * (((l : ℕ) : ℝ) - j) * (((l : ℕ) : ℝ) - k) / 2

theorem dist_le_two (j k : Fin 3) : dist j k ≤ 2 := by
  show dist ((j : ℕ) : ℝ) ((k : ℕ) : ℝ) ≤ 2
  fin_cases j <;> fin_cases k <;> norm_num [Real.dist_eq, abs_le]

/-- The Levi-Civita 2-current, with profile `1` up to distance `2` and `0` beyond. -/
def leviCivita : TwoCurrent (Fin 3) ℝ where
  toFun := eps
  antisymm_left j k l := by simp only [eps]; ring
  antisymm_right j k l := by simp only [eps]; ring
  decay r := if r ≤ 2 then 1 else 0
  superpolynomialDecay_decay := (superpolynomialDecay_zero atTop id).congr'
    ((eventually_gt_atTop 2).mono fun r hr => by simp [not_le.mpr hr])
  norm_le j k l := by
    rw [if_pos (dist_le_two j k)]
    fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [eps]

/-- `(∂ε)_{01} = ε_{201} = 1`. -/
theorem boundary_leviCivita : leviCivita.boundary 0 1 = 1 := by
  simp [TwoCurrent.boundary, leviCivita, eps, Fin.sum_univ_three]
  norm_num

/-- `(∂ε)_{01}` is the unconditional sum `∑' j, ε_{j01}`, and its value is `1`. -/
theorem boundary_leviCivita_eq_tsum :
    leviCivita.boundary 0 1 = ∑' j, leviCivita.toFun j 0 1 ∧ ∑' j, leviCivita.toFun j 0 1 = 1 := by
  rw [tsum_fintype]
  simp [TwoCurrent.boundary, leviCivita, eps, Fin.sum_univ_three]
  norm_num

end ManyBodyQuantumSystem.EnergyCurrentSanity

end

end

namespace ManyBodyQuantumSystem.EnergyCurrentSanity

open scoped Matrix

/-- `e^{-H} = Bᴴ B` for the Hermitian `B = e^{-H/2}`. -/
lemma exp_neg_eq_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    NormedSpace.exp (-H) =
      (NormedSpace.exp ((2⁻¹ : ℂ) • -H))ᴴ * NormedSpace.exp ((2⁻¹ : ℂ) • -H) := by
  have hK : ((2⁻¹ : ℂ) • -H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_neg, hH.eq]
    simp
  rw [hK.exp.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
  norm_num

/-- The partition function of a Hermitian Hamiltonian on a non-zero space is a positive real:
it is the sum of the `|B j i|²` for the invertible `B = e^{-H/2}`. -/
lemma exists_pos_partitionFunction {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ r : ℝ, 0 < r ∧ Matrix.partitionFunction H = r := by
  have hne : NormedSpace.exp ((2⁻¹ : ℂ) • -H) ≠ 0 := (Matrix.isUnit_exp _).ne_zero
  refine ⟨∑ i, ∑ j, Complex.normSq (NormedSpace.exp ((2⁻¹ : ℂ) • -H) j i), ?_, ?_⟩
  · have hnn : ∀ i, 0 ≤ ∑ j, Complex.normSq (NormedSpace.exp ((2⁻¹ : ℂ) • -H) j i) :=
      fun i => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hnn i) fun h0 => hne ?_
    ext j i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp h0.symm i
      (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp h1 j
      (Finset.mem_univ _)
    simpa using h2
  · rw [Matrix.partitionFunction, exp_neg_eq_conjTranspose_mul_self hH, Matrix.trace]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
    rfl

/-- The Gibbs state of a Hermitian Hamiltonian on a non-zero space is a density matrix, that is,
it is Hermitian, positive (`0 ≤ ⟨v, ρ v⟩` for every vector `v`) and of trace `1`; tests
`Matrix.gibbsState`, and through it `Matrix.partitionFunction`, which is a positive real here, so
that the inverse in `gibbsState` is a genuine one.
Catalogue: qt-def-gibbs-state-thermal-average. -/
theorem gibbsState_density_matrix {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (Matrix.gibbsState H).IsHermitian ∧
      (∀ v : n → ℂ, 0 ≤ (dotProduct (star v) ((Matrix.gibbsState H).mulVec v)).re) ∧
      (Matrix.gibbsState H).trace = 1 := by
  obtain ⟨r, hr, hZ⟩ := exists_pos_partitionFunction hH
  have hrc : ((r : ℂ))⁻¹ = ((r⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv r).symm
  refine ⟨?_, fun v => ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.gibbsState, hZ, hrc, Matrix.conjTranspose_smul,
      (hH.neg.exp).eq]
    simp
  · rw [Matrix.gibbsState, hZ, hrc, exp_neg_eq_conjTranspose_mul_self hH, Matrix.smul_mulVec,
      dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      smul_eq_mul, Complex.re_ofReal_mul]
    refine mul_nonneg (inv_nonneg.mpr hr.le) ?_
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  · rw [Matrix.gibbsState, Matrix.trace_smul, ← Matrix.partitionFunction, hZ, smul_eq_mul,
      inv_mul_cancel₀]
    exact_mod_cast hr.ne'

/-- Transposing the Hamiltonian transposes its Gibbs state. -/
lemma gibbsState_transpose {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) :
    Matrix.gibbsState Hᵀ = (Matrix.gibbsState H)ᵀ := by
  rw [Matrix.gibbsState, Matrix.gibbsState, Matrix.partitionFunction, Matrix.partitionFunction,
    ← Matrix.transpose_neg, Matrix.exp_transpose, Matrix.trace_transpose, Matrix.transpose_smul]

/-- Transposing the Hamiltonian and both operators reverses the thermal current
`f(A, B) = ⟨-i[A, B]⟩`. -/
lemma thermalCurrent_transpose {n : Type*} [Fintype n] [DecidableEq n] (H A B : Matrix n n ℂ) :
    Matrix.thermalCurrent Hᵀ Aᵀ Bᵀ = -Matrix.thermalCurrent H A B := by
  have hC : -(Complex.I • (Aᵀ * Bᵀ - Bᵀ * Aᵀ)) = (Complex.I • (A * B - B * A))ᵀ := by
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      ← smul_neg, neg_sub]
  rw [Matrix.thermalCurrent, Matrix.thermalCurrent, Matrix.thermalAverage, Matrix.thermalAverage,
    gibbsState_transpose, hC, ← Matrix.transpose_mul, Matrix.trace_transpose,
    Matrix.trace_mul_comm, Matrix.mul_neg, Matrix.trace_neg, neg_neg]

/-- Transposing every term `H_i` turns `f_{jk}` into `-f_{jk}`, for every family of terms (no
term is assumed Hermitian; for Hermitian terms the transpose is the complex conjugate, which is
time reversal, and then `f_{jk} = 0` for real symmetric terms); tests
`ManyBodyQuantumSystem.energyCurrent` through the commutator of `Matrix.thermalCurrent`.
Catalogue: qt-def-thermally-averaged-energy-current. -/
theorem energyCurrent_transpose {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (h : ι → Matrix n n ℂ) (j k : ι) :
    ManyBodyQuantumSystem.energyCurrent (fun i => (h i).transpose) j k =
      -ManyBodyQuantumSystem.energyCurrent h j k := by
  rw [ManyBodyQuantumSystem.energyCurrent, ManyBodyQuantumSystem.energyCurrent,
    ← Matrix.transpose_sum]
  exact thermalCurrent_transpose _ _ _

end ManyBodyQuantumSystem.EnergyCurrentSanity

namespace EnergyCurrentFurtherSanity

/-- At the non-Hermitian `H = diag(0, iπ)` on `ℂ²`, where `Z = 1 + e^{-iπ} = 0`, and at `H = 0`
on the zero space `Fin 0`, where `Z` is an empty trace, the value taken is
`gibbsState H = 0⁻¹ • e^{-H} = 0`, the zero matrix (on `ℂ²` not a state, although
`e^{-H} = diag(1, -1) ≠ 0`); the declaration assumes neither `H.IsHermitian` nor a non-zero
space, and under both `Z > 0`
(`ManyBodyQuantumSystem.EnergyCurrentSanity.exists_pos_partitionFunction`). -/
theorem partitionFunction_gibbsState_eq_zero_at_diagonal_and_zero_space :
    (Matrix.partitionFunction (Matrix.diagonal ![0, (Real.pi : ℂ) * Complex.I]) = 0 ∧
      Matrix.gibbsState (Matrix.diagonal ![0, (Real.pi : ℂ) * Complex.I]) = 0) ∧
    (Matrix.partitionFunction (0 : Matrix (Fin 0) (Fin 0) ℂ) = 0 ∧
      Matrix.gibbsState (0 : Matrix (Fin 0) (Fin 0) ℂ) = 0) := by
  have hZ : Matrix.partitionFunction (Matrix.diagonal ![0, (Real.pi : ℂ) * Complex.I]) = 0 := by
    rw [Matrix.partitionFunction, Matrix.diagonal_neg, Matrix.exp_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two, Pi.exp_def]
    simp [← Complex.exp_eq_exp_ℂ, Complex.exp_neg]
  have hZ0 : Matrix.partitionFunction (0 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := by
    simp [Matrix.partitionFunction]
  exact ⟨⟨hZ, by rw [Matrix.gibbsState, hZ, _root_.inv_zero, zero_smul]⟩, hZ0,
    by rw [Matrix.gibbsState, hZ0, _root_.inv_zero, zero_smul]⟩

end EnergyCurrentFurtherSanity
