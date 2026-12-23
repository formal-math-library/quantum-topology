import Canon.Lemmas.Quantum.Wire.IdleRoute
import Canon.Lemmas.UnitaryApprox.ApproxComputable

/-!
# Gates of determinant one for a finite gate set

A finite gate set `H` is replaced by the gate set `Quantum.Wire.specialGates H`, whose gates have
determinant `1`: each gate of `H` gets an idle first qubit (`Quantum.Wire.idleGate`), and a gate
that exchanges the first two of three qubits is put in front.

## Main results

* `Quantum.Wire.det_place_zero`: a matrix with one more qubit, on which it does nothing, has the
  square of its determinant.
* `Quantum.Wire.stepMatrix_specialGates_zero`: the steps of the exchange gate.
* `Quantum.Wire.specialGates_mem_specialUnitaryGroup`: the gates have determinant `1`.
* `Quantum.Wire.isApproxComputable_specialGates`: their entries are approximated in polynomial time
  when those of the gates of `H` are.
-/

namespace Quantum

open Complexity.CircuitAcceptance Matrix UnitaryApprox

namespace Wire

variable {k K : ℕ}

/-- A matrix on the first `k` of `k + 1` qubits has the square of its determinant. -/
theorem det_place_zero (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (h : 0 + k ≤ k + 1) :
    (Register.place g (k + 1) 0 h).det = g.det ^ 2 := by
  have e : Register.place g (k + 1) 0 h =
      (Matrix.blockDiagonal fun _ : Bool => g).submatrix
        ((Fin.snocEquiv fun _ => Bool).symm.trans (Equiv.prodComm _ _))
        ((Fin.snocEquiv fun _ => Bool).symm.trans (Equiv.prodComm _ _)) := by
    ext x y
    have hc : (∀ i : Fin (k + 1), (i : ℕ) < 0 ∨ 0 + k ≤ (i : ℕ) → x i = y i) ↔
        x (Fin.last k) = y (Fin.last k) := by
      refine ⟨fun h => h _ (Or.inr (by simp)), fun h i hi => ?_⟩
      obtain rfl : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
      exact h
    have hw (z : Fin (k + 1) → Bool) : Register.window h z = Fin.init z := by
      funext j
      exact congrArg z (Fin.ext (Nat.zero_add _))
    rw [Register.place_apply, if_congr hc rfl rfl, hw, hw]
    simp [Matrix.blockDiagonal_apply]
  rw [e, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  simp

/-- The exchange of the first two of three qubits. -/
noncomputable def exchangeGate : Gate :=
  ⟨3, Register.place (permMatrix swapPerm) 3 0 (by norm_num), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Register.place_conjTranspose,
      ← Register.place_mul, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.1 (permMatrix_mem_unitaryGroup swapPerm), Register.place_one]⟩

/-- The gates of determinant `1` for a gate set `H`: the exchange of the first two of three qubits,
and each gate of `H` with an idle first qubit. -/
noncomputable def specialGates (H : Fin K → Gate) : Fin (K + 1) → Gate :=
  Fin.cons exchangeGate fun i => idleGate (H i)

/-- A step of the exchange gate at the qubit `p` of a register with a qubit `p + 2` moves the
wires by the exchange of `p` and `p + 1`. -/
theorem stepMatrix_specialGates_zero (H : Fin K → Gate) {n p : ℕ} (h : p + 1 + 1 < n) :
    stepMatrix (specialGates H) n (0, p) = moveMatrix (adjSwap n p) := by
  have e : stepMatrix (specialGates H) n (0, p) =
      Register.place (Register.place (permMatrix swapPerm) 3 0 (by norm_num)) n p h := dif_pos h
  rw [e, Register.place_place]
  exact placeGate_swap (p + 0) (by omega)

/-- The gates `specialGates H` are special unitary matrices. -/
theorem specialGates_mem_specialUnitaryGroup (H : Fin K → Gate) (i : Fin (K + 1)) :
    (specialGates H i).2.1 ∈
      Matrix.specialUnitaryGroup (Fin (specialGates H i).1 → Bool) ℂ := by
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨exchangeGate.2.2, ?_⟩
    have h : permMatrix swapPerm * permMatrix swapPerm = 1 := by
      have h' : permMatrix swapPerm = moveMatrix (adjSwap 2 0) := by
        rw [← placeGate_swap 0 (le_refl 2), Register.placeGate_eq_place, Register.place_full]
      rw [h', ← moveMatrix_mul, adjSwap_mul_self, moveMatrix_one]
    change (Register.place (permMatrix swapPerm) 3 0 (by norm_num)).det = 1
    rw [det_place_zero, sq, ← Matrix.det_mul, h, Matrix.det_one]
  · exact idle_mem_specialUnitaryGroup (H i).2.2

/-- The entries of the matrix of a permutation of bit strings are `0` and `1`. -/
theorem isApproxComputable_permMatrix (e : Equiv.Perm (Fin k → Bool)) (a b : Fin k → Bool) :
    IsApproxComputable (permMatrix e a b) := by
  rw [permMatrix, Matrix.of_apply]
  split_ifs
  exacts [isApproxComputable_one, isApproxComputable_zero]

/-- The entries of the gates `specialGates H` are approximated in polynomial time when those of
the gates of `H` are. -/
theorem isApproxComputable_specialGates {H : Fin K → Gate}
    (hH : ∀ i a b, IsApproxComputable ((H i).2.1 a b)) (i : Fin (K + 1)) :
    ∀ a b, IsApproxComputable ((specialGates H i).2.1 a b) := by
  have hswap (a b : Fin 3 → Bool) : IsApproxComputable
      (Register.place (permMatrix swapPerm) 3 0 (by norm_num) a b) := by
    rw [Register.place_apply]
    split_ifs
    exacts [isApproxComputable_permMatrix _ _ _, isApproxComputable_zero]
  have hidle (i : Fin K) (a b : Fin ((H i).1 + 1) → Bool) :
      IsApproxComputable (idle (H i).2.1 a b) := by
    rw [idle, fork_apply]
    split_ifs
    exacts [(hH i _ _).star, hH i _ _, isApproxComputable_zero]
  exact Fin.cases hswap hidle i

end Wire

end Quantum
