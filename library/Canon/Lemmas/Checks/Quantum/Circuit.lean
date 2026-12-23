import Canon.Quantum.Circuit
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Quantum circuits as products of matrices `Id_p ⊗ g ⊗ Id_q`

An `n`-qubit circuit over a set of gates is a product of finitely many matrices `Id_p ⊗ g ⊗ Id_q`,
with `g` a gate on `k` qubits of the set and `p + k + q = n`; here `⊗` is the Kronecker product,
`p` and `q` can be `0`, and the empty product is the identity. `Quantum.circuitMatrix` reads a
circuit off a list of steps, in which a gate may be asked to start at any qubit. Both give the same
matrices: `Checks.QuantumCircuit.range_circuitMatrix`.
-/

open Matrix Quantum
open scoped Kronecker

namespace Checks.QuantumCircuit

/-- A bit string on `n = p + k + q` qubits is a bit string on the first `p`, one on the next `k` and
one on the last `q` qubits. -/
def threeBlocks {p k q n : ℕ} (h : p + k + q = n) :
    (Fin n → Bool) ≃ ((Fin p → Bool) × (Fin k → Bool)) × (Fin q → Bool) :=
  ((finCongr h).arrowCongr (Equiv.refl Bool)).symm.trans
    ((Fin.appendEquiv (p + k) q).symm.trans
      ((Fin.appendEquiv p k).symm.prodCongr (Equiv.refl (Fin q → Bool))))

/-- The matrix `Id_p ⊗ g ⊗ Id_q` on `n = p + k + q` qubits. -/
def tensorId {p k q n : ℕ} (h : p + k + q = n) (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  reindex (threeBlocks h).symm (threeBlocks h).symm
    ((1 : Matrix (Fin p → Bool) (Fin p → Bool) ℂ) ⊗ₖ g ⊗ₖ
      (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ))

/-- A gate that starts at the qubit `p` has the matrix `Id_p ⊗ g ⊗ Id_q`. -/
theorem tensorId_eq_placeGate {p k q n : ℕ} (h : p + k + q = n)
    (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    tensorId h g = placeGate g n p (by omega) := by
  subst h
  ext x y
  have hxy : (∀ i : Fin (p + k + q), (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i) ↔
      (fun i : Fin p => x (Fin.castAdd q (Fin.castAdd k i))) =
          (fun i => y (Fin.castAdd q (Fin.castAdd k i))) ∧
        (fun i : Fin q => x (Fin.natAdd (p + k) i)) = fun i => y (Fin.natAdd (p + k) i) := by
    simp [funext_iff, Fin.forall_fin_add]
  have hg (z : Fin (p + k + q) → Bool) : (fun j : Fin k => z ⟨p + j, by omega⟩) =
      fun j => z (Fin.castAdd q (Fin.natAdd p j)) := rfl
  have e (z : Fin (p + k + q) → Bool) : threeBlocks rfl z =
      ((fun i => z (Fin.castAdd q (Fin.castAdd k i)), fun j => z (Fin.castAdd q (Fin.natAdd p j))),
        fun i => z (Fin.natAdd (p + k) i)) := rfl
  simp only [tensorId, placeGate, reindex_apply, Equiv.symm_symm, submatrix_apply, e, of_apply, hxy,
    kroneckerMap_apply, one_apply, hg]
  split_ifs <;> simp_all

/-- **The circuits over a gate set are the finite products of matrices `Id_p ⊗ g ⊗ Id_q` with `g` a
gate of the set.** -/
theorem range_circuitMatrix {ι : Type*} (G : ι → Gate) (n : ℕ) :
    Set.range (circuitMatrix G n) = Submonoid.closure
      {M | ∃ (i : ι) (p q : ℕ) (h : p + (G i).1 + q = n), M = tensorId h (G i).2.1} := by
  refine subset_antisymm ?_ fun M hM => ?_
  · rintro _ ⟨c, rfl⟩
    induction c with
    | nil => exact one_mem _
    | cons s c ih =>
      refine mul_mem ih ?_
      rw [stepMatrix]
      split_ifs with h
      · exact Submonoid.subset_closure
          ⟨s.1, s.2, n - (s.2 + (G s.1).1), by omega, (tensorId_eq_placeGate _ _).symm⟩
      · exact one_mem _
  · induction hM using Submonoid.closure_induction with
    | mem M h =>
      obtain ⟨i, p, q, h, rfl⟩ := h
      refine ⟨[(i, p)], ?_⟩
      rw [circuitMatrix, circuitMatrix, one_mul, stepMatrix, dif_pos (by simp; omega),
        tensorId_eq_placeGate]
    | one => exact ⟨[], rfl⟩
    | mul M N _ _ hM hN =>
      obtain ⟨c, rfl⟩ := hM
      obtain ⟨d, rfl⟩ := hN
      refine ⟨d ++ c, ?_⟩
      clear *-
      induction d with
      | nil => exact (mul_one _).symm
      | cons s d ih => rw [List.cons_append, circuitMatrix, ih, circuitMatrix, mul_assoc]

end Checks.QuantumCircuit
