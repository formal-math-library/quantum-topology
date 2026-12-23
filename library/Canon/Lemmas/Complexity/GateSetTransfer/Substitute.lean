import Canon.Lemmas.Quantum.Wire.Perturb
import Canon.Lemmas.JonesApproximation.EncodedCircuit
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Substitution of circuits for the gates of a circuit

Let `G` and `H` be two families of gates, and for each gate `H i`, on `k` qubits, let `sub i` be
a circuit over `G` on `k` qubits whose matrix is close to `H i`. A circuit over `H` is turned
into a circuit over `G` by writing, for each step, the circuit of its gate moved to the position
of the step. The matrices of the two circuits differ, in the operator norm, by at most the number
of steps times the distance of the `sub i` from the `H i`, on a register of any size: the
operator norm of a matrix placed on some qubits of a register is at most its own. Hence the
probabilities of measurements differ by at most twice that bound.

* `Complexity.GateSetTransfer.l2_opNorm_place_le`: placing does not increase the operator norm.
* `Complexity.GateSetTransfer.shiftSteps`, `Complexity.GateSetTransfer.fitSteps`,
  `Complexity.GateSetTransfer.circuitMatrix_shiftSteps_fitSteps`: a circuit on `k` qubits moved
  to the position `p` of a larger register has the placed matrix.
* `Complexity.GateSetTransfer.substSteps`: the substitution.
* `Complexity.GateSetTransfer.l2_opNorm_circuitMatrix_substSteps_sub_le`: the estimate for the
  matrices.
* `Complexity.GateSetTransfer.abs_measureProb_substSteps_sub_le`: the estimate for the
  probabilities of measurements.
-/

namespace Complexity.GateSetTransfer

open Matrix Quantum Quantum.Register

open scoped Matrix.Norms.L2Operator

/-! ### Operator norms -/

/-- Placing a matrix on some qubits of a register, as a homomorphism of star algebras. -/
def placeStarAlgHom {k : ℕ} (n p : ℕ) (h : p + k ≤ n) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℂ →⋆ₐ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ where
  toFun g := place g n p h
  map_one' := place_one h
  map_mul' g g' := place_mul g g' h
  map_zero' := place_zero h
  map_add' g g' := place_add g g' h
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, place_smul, place_one]
  map_star' g := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose, place_conjTranspose]

/-- Placing a matrix on some qubits of a register does not increase its operator norm. -/
theorem l2_opNorm_place_le {k n p : ℕ} (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (h : p + k ≤ n) : ‖place g n p h‖ ≤ ‖g‖ :=
  NonUnitalStarAlgHom.norm_apply_le (placeStarAlgHom n p h) g

/-- The operator norm of a matrix is at most its Frobenius norm. -/
theorem l2_opNorm_le_sqrt_sum_normSq {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (D : Matrix X Y ℂ) : ‖D‖ ≤ Real.sqrt (∑ x, ∑ y, Complex.normSq (D x y)) := by
  have h0 : 0 ≤ ∑ x, ∑ y, Complex.normSq (D x y) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  refine JonesApproximation.l2_opNorm_le_of_sum_normSq_mulVec_le (Real.sqrt_nonneg _) fun c => ?_
  rw [Real.sq_sqrt h0, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mulVec, dotProduct, Complex.normSq_eq_norm_sq]
  calc ‖∑ y, D x y * c y‖ ^ 2 ≤ (∑ y, ‖D x y‖ * ‖c y‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => (norm_mul _ _).le)
    _ ≤ (∑ y, ‖D x y‖ ^ 2) * ∑ y, ‖c y‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ y, Complex.normSq (D x y)) * ∑ y, Complex.normSq (c y) := by
        simp only [Complex.normSq_eq_norm_sq]

/-- The length of a column of a matrix is at most the operator norm of the matrix. -/
theorem sqrt_sum_normSq_col_le_l2_opNorm {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (D : Matrix X Y ℂ) (y : Y) : Real.sqrt (∑ x, Complex.normSq (D x y)) ≤ ‖D‖ := by
  have h := D.l2_opNorm_mulVec (WithLp.toLp 2 (Pi.single y 1))
  have h1 : ‖(WithLp.toLp 2 (Pi.single y (1 : ℂ)) : EuclideanSpace ℂ Y)‖ = 1 := by simp
  rw [h1, mul_one, EuclideanSpace.norm_eq] at h
  refine le_of_eq_of_le (congrArg Real.sqrt (Finset.sum_congr rfl fun x _ => ?_)) h
  rw [Complex.normSq_eq_norm_sq]
  simp

/-! ### Moving a circuit -/

variable {ι κ : Type}

/-- The steps of a circuit, each moved by `p` qubits. -/
def shiftSteps (p : ℕ) (c : List (ι × ℕ)) : List (ι × ℕ) :=
  c.map fun s => (s.1, s.2 + p)

/-- The steps of a circuit whose gates fit into `k` qubits. -/
def fitSteps (G : ι → Gate) (k : ℕ) (c : List (ι × ℕ)) : List (ι × ℕ) :=
  c.filter fun s => decide (s.2 + (G s.1).1 ≤ k)

variable (G : ι → Gate) (H : κ → Gate)

/-- A circuit on `k` qubits, moved to the qubits `p, …, p + k - 1` of a register of `n` qubits:
the steps that fit into `k` qubits, moved by `p`, form a circuit whose matrix is the matrix of
the circuit on `k` qubits, placed. -/
theorem circuitMatrix_shiftSteps_fitSteps {k n p : ℕ} (h : p + k ≤ n) (c : List (ι × ℕ)) :
    circuitMatrix G n (shiftSteps p (fitSteps G k c)) = place (circuitMatrix G k c) n p h := by
  induction c with
  | nil => exact (place_one h).symm
  | cons s c ih =>
    by_cases hs : s.2 + (G s.1).1 ≤ k
    · have e : shiftSteps p (fitSteps G k (s :: c)) =
          (s.1, s.2 + p) :: shiftSteps p (fitSteps G k c) := by
        simp [shiftSteps, fitSteps, hs]
      have hs' : s.2 + p + (G s.1).1 ≤ n := by omega
      rw [e]
      change circuitMatrix G n (shiftSteps p (fitSteps G k c)) * stepMatrix G n (s.1, s.2 + p) =
        place (circuitMatrix G k c * stepMatrix G k s) n p h
      rw [ih, place_mul]
      congr 1
      have key : ∀ (q q' : ℕ) (hq : q + (G s.1).1 ≤ n) (hq' : q' + (G s.1).1 ≤ n), q = q' →
          place (G s.1).2.1 n q hq = place (G s.1).2.1 n q' hq' := by
        rintro q q' hq hq' rfl
        rfl
      rw [stepMatrix, dif_pos hs', stepMatrix, dif_pos hs, placeGate_eq_place,
        placeGate_eq_place, place_place]
      exact key _ _ _ _ (Nat.add_comm _ _)
    · have e : shiftSteps p (fitSteps G k (s :: c)) = shiftSteps p (fitSteps G k c) := by
        simp [shiftSteps, fitSteps, hs]
      rw [e, ih]
      change _ = place (circuitMatrix G k c * stepMatrix G k s) n p h
      rw [stepMatrix, dif_neg hs, mul_one]

/-! ### Substitution -/

/-- The circuit over `G` that replaces one step of a circuit over `H` on `n` qubits: the circuit
`sub i` of the gate of the step, moved to the position of the step; nothing if the gate does not
fit into the register. -/
def substStep (sub : κ → List (ι × ℕ)) (n : ℕ) (s : κ × ℕ) : List (ι × ℕ) :=
  if s.2 + (H s.1).1 ≤ n then shiftSteps s.2 (fitSteps G (H s.1).1 (sub s.1)) else []

/-- The circuit over `G` obtained from a circuit over `H` on `n` qubits by replacing each step
by the circuit of its gate, moved to the position of the step. -/
def substSteps (sub : κ → List (ι × ℕ)) (n : ℕ) (c : List (κ × ℕ)) : List (ι × ℕ) :=
  c.flatMap (substStep G H sub n)

variable {G H}

/-- The matrix of the circuit that replaces a step differs from the matrix of the step, in the
operator norm, by at most the distance of the circuit of its gate from the gate. -/
theorem l2_opNorm_circuitMatrix_substStep_sub_le {sub : κ → List (ι × ℕ)} {ε : ℝ} (hε : 0 ≤ ε)
    (hsub : ∀ i, ‖circuitMatrix G (H i).1 (sub i) - (H i).2.1‖ ≤ ε) (n : ℕ) (s : κ × ℕ) :
    ‖circuitMatrix G n (substStep G H sub n s) - stepMatrix H n s‖ ≤ ε := by
  by_cases hs : s.2 + (H s.1).1 ≤ n
  · rw [substStep, if_pos hs, circuitMatrix_shiftSteps_fitSteps G hs, stepMatrix, dif_pos hs,
      placeGate_eq_place, ← place_sub]
    exact (l2_opNorm_place_le _ hs).trans (hsub s.1)
  · rw [substStep, if_neg hs, stepMatrix, dif_neg hs]
    change ‖(1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - 1‖ ≤ ε
    rw [sub_self, norm_zero]
    exact hε

/-- The matrix of the substituted circuit differs from the matrix of the circuit, in the
operator norm, by at most the number of steps times the distance of the circuits of the gates
from the gates. -/
theorem l2_opNorm_circuitMatrix_substSteps_sub_le {sub : κ → List (ι × ℕ)} {ε : ℝ} (hε : 0 ≤ ε)
    (hsub : ∀ i, ‖circuitMatrix G (H i).1 (sub i) - (H i).2.1‖ ≤ ε) (n : ℕ)
    (c : List (κ × ℕ)) :
    ‖circuitMatrix G n (substSteps G H sub n c) - circuitMatrix H n c‖ ≤ c.length * ε := by
  induction c with
  | nil =>
    change ‖(1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - 1‖ ≤ _
    rw [sub_self, norm_zero, List.length_nil, Nat.cast_zero, zero_mul]
  | cons s c ih =>
    have e : substSteps G H sub n (s :: c) = substStep G H sub n s ++ substSteps G H sub n c :=
      List.flatMap_cons
    rw [e, CircuitAcceptance.circuitMatrix_append_mul]
    change ‖_ - circuitMatrix H n c * stepMatrix H n s‖ ≤ _
    have h1 := l2_opNorm_circuitMatrix_substStep_sub_le hε hsub n s
    have hU := JonesApproximation.l2_opNorm_le_one_of_mem_unitaryGroup
      (CircuitAcceptance.circuitMatrix_unitary G n (substSteps G H sub n c))
    have hB := JonesApproximation.l2_opNorm_le_one_of_mem_unitaryGroup
      (CircuitAcceptance.stepMatrix_unitary H n s)
    have h2 : circuitMatrix G n (substSteps G H sub n c) *
          circuitMatrix G n (substStep G H sub n s) - circuitMatrix H n c * stepMatrix H n s =
        circuitMatrix G n (substSteps G H sub n c) *
            (circuitMatrix G n (substStep G H sub n s) - stepMatrix H n s) +
          (circuitMatrix G n (substSteps G H sub n c) - circuitMatrix H n c) *
            stepMatrix H n s := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [h2, List.length_cons]
    push_cast
    calc ‖circuitMatrix G n (substSteps G H sub n c) *
              (circuitMatrix G n (substStep G H sub n s) - stepMatrix H n s) +
            (circuitMatrix G n (substSteps G H sub n c) - circuitMatrix H n c) *
              stepMatrix H n s‖
        ≤ ‖circuitMatrix G n (substSteps G H sub n c) *
              (circuitMatrix G n (substStep G H sub n s) - stepMatrix H n s)‖ +
            ‖(circuitMatrix G n (substSteps G H sub n c) - circuitMatrix H n c) *
              stepMatrix H n s‖ := norm_add_le _ _
      _ ≤ 1 * ε + (c.length * ε) * 1 :=
        add_le_add
          ((l2_opNorm_mul _ _).trans (mul_le_mul hU h1 (norm_nonneg _) zero_le_one))
          ((l2_opNorm_mul _ _).trans
            (mul_le_mul ih hB (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hε)))
      _ = (c.length + 1) * ε := by ring

/-- **Substitution of circuits for gates.** If for every gate `H i` the matrix of the circuit
`sub i` over `G`, on the qubits of `H i`, is at Frobenius distance at most `ε` from `H i`, then
on every register, for every circuit `c` over `H`, every input and every set of outcomes, the
probabilities of a measurement after the substituted circuit and after `c` differ by at most
twice the number of steps of `c` times `ε`. -/
theorem abs_measureProb_substSteps_sub_le {sub : κ → List (ι × ℕ)} {ε : ℝ}
    (hsub : ∀ i, Real.sqrt (∑ a, ∑ b,
      Complex.normSq ((circuitMatrix G (H i).1 (sub i) - (H i).2.1) a b)) ≤ ε)
    (n : ℕ) (c : List (κ × ℕ)) (x : Fin n → Bool) (A : Set (Fin n → Bool)) :
    |measureProb (circuitMatrix G n (substSteps G H sub n c)) x A -
        measureProb (circuitMatrix H n c) x A| ≤ 2 * (c.length * ε) := by
  cases c with
  | nil =>
    change |measureProb (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x A - measureProb 1 x A| ≤ _
    rw [sub_self, abs_zero, List.length_nil, Nat.cast_zero, zero_mul, mul_zero]
  | cons s c =>
    have hε : 0 ≤ ε := (Real.sqrt_nonneg _).trans (hsub s.1)
    have hop : ∀ i, ‖circuitMatrix G (H i).1 (sub i) - (H i).2.1‖ ≤ ε := fun i =>
      (l2_opNorm_le_sqrt_sum_normSq _).trans (hsub i)
    have h1 := l2_opNorm_circuitMatrix_substSteps_sub_le hε hop n (s :: c)
    have h2 := abs_measureProb_sub_le
      (CircuitAcceptance.circuitMatrix_unitary G n (substSteps G H sub n (s :: c)))
      (CircuitAcceptance.circuitMatrix_unitary H n (s :: c)) x A
    have h3 := sqrt_sum_normSq_col_le_l2_opNorm
      (circuitMatrix G n (substSteps G H sub n (s :: c)) - circuitMatrix H n (s :: c)) x
    linarith

end Complexity.GateSetTransfer
