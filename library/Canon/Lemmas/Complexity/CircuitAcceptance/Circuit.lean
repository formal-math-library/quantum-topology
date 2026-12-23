import Canon.Lemmas.Complexity.CircuitAcceptance.Gadgets
import Canon.Lemmas.Quantum.Register.Measure

/-!
# Circuit acceptance: general facts on circuit matrices

Facts on `Quantum.circuitMatrix` and `Quantum.measureProb` that the parts of the proof of
BQP-completeness of circuit acceptance share.

* `circuitMatrix_append_mul`: the matrix of a concatenation of circuits.
* `stepMatrix_unitary`, `circuitMatrix_unitary`: steps and circuits are unitary matrices.
* `sum_normSq_col`: the squared absolute values of a column of a unitary matrix sum to `1`.
* `measureProb_univ_eq_one`, `measureProb_compl`: probabilities of a unitary matrix sum to `1`.
* `mulVec_single_one`: a matrix applied to a basis state is a column of the matrix.
-/

namespace Complexity.CircuitAcceptance

open Quantum

variable {ι : Type} (G : ι → Gate) (n : ℕ)

/-- The circuit of a concatenated description is the product of the two circuits, the first
part of the description being applied first. -/
theorem circuitMatrix_append_mul (c c' : List (ι × ℕ)) :
    circuitMatrix G n (c ++ c') = circuitMatrix G n c' * circuitMatrix G n c := by
  induction c with
  | nil => simp [circuitMatrix]
  | cons s c ih => simp only [List.cons_append, circuitMatrix, ih, mul_assoc]

/-- Each step of a circuit is a unitary matrix. -/
theorem stepMatrix_unitary (s : ι × ℕ) :
    stepMatrix G n s ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  unfold stepMatrix
  split_ifs with h
  · rw [Register.placeGate_eq_place, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Register.place_conjTranspose, ← Register.place_mul, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.1 (G s.1).2.2, Register.place_one]
  · exact one_mem _

/-- Every circuit is a unitary matrix. -/
theorem circuitMatrix_unitary (c : List (ι × ℕ)) :
    circuitMatrix G n c ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  induction c with
  | nil => exact one_mem _
  | cons s c ih => exact mul_mem ih (stepMatrix_unitary G n s)

variable {n}

/-- The squared absolute values of the entries of a column of a unitary matrix sum to `1`. -/
theorem sum_normSq_col {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix m m ℂ}
    (hU : U ∈ Matrix.unitaryGroup m ℂ) (x : m) : ∑ y, Complex.normSq (U y x) = 1 := by
  have h1 : (star U * U) x x = 1 := by
    rw [Matrix.mem_unitaryGroup_iff'.1 hU, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  have h2 : ∀ y, (Complex.normSq (U y x) : ℂ) = star U x y * U y x := by
    intro y
    rw [Matrix.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]
  have : ((∑ y, Complex.normSq (U y x) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl fun y _ => h2 y, h1]
  exact_mod_cast this

/-- The outcome probabilities of a unitary matrix sum to one. -/
theorem measureProb_univ_eq_one {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (x : Fin n → Bool) :
    measureProb U x Set.univ = 1 := by
  simp only [measureProb, Set.indicator_univ]
  exact sum_normSq_col hU x

/-- The probability of the complement of a set of outcomes of a unitary matrix. -/
theorem measureProb_compl {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (x : Fin n → Bool)
    (A : Set (Fin n → Bool)) : measureProb U x Aᶜ = 1 - measureProb U x A := by
  rw [eq_sub_iff_add_eq, add_comm, ← measureProb_univ_eq_one hU x]
  simp only [measureProb]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Set.indicator_self_add_compl_apply, Set.indicator_univ]

/-- A matrix applied to the basis state of `x` is the column `x` of the matrix. -/
theorem mulVec_single_one {m : Type*} [Fintype m] [DecidableEq m] (U : Matrix m m ℂ) (x y : m) :
    (U.mulVec (Pi.single x 1)) y = U y x := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

end Complexity.CircuitAcceptance
