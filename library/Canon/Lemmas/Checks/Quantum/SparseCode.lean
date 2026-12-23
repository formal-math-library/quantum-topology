import Canon.Lemmas.Quantum.Stabilizer.PauliBits
import Canon.Quantum.CSSCode

/-!
# Sparse CSS codes and their local Hamiltonians

Each check of a CSS code gives a term of the code Hamiltonian, which acts exactly on the qubits of
the check.  So the rows and columns of the two check matrices have at most `w` nonzero entries
exactly when every term acts on at most `w` qubits and every qubit is touched by at most `w` terms
of `X` type and at most `w` terms of `Z` type: the Hamiltonian is local, of bounded degree.

* `Checks.SparseCode.support_term`: the qubits on which a term acts.
* `Checks.SparseCode.isSparse_iff_support`: sparseness in terms of the Hamiltonian.
-/

open Quantum

namespace Checks.SparseCode

section Support

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- Multiplying an operator by a number and adding a multiple of the identity does not enlarge its
support. -/
theorem support_smul_one_add_smul_subset (a b : ℂ)
    (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    support (a • 1 + b • O) ⊆ support O := by
  rintro x hx S ⟨A, rfl⟩
  refine hx S ⟨a • 1 + b • A, ?_⟩
  rw [SiteString.localOpOn_add, SiteString.localOpOn_smul, SiteString.localOpOn_smul,
    SiteString.localOpOn_one]

/-- A nonzero multiple of `1 - O` acts on the same sites as `O`. -/
theorem support_smul_one_sub {c : ℂ} (hc : c ≠ 0)
    (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    support (c • (1 - O)) = support O := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [show c • (1 - O) = c • 1 + (-c) • O by module]
    exact support_smul_one_add_smul_subset c (-c) O
  · conv_lhs => rw [show O = (1 : ℂ) • 1 + (-c⁻¹) • c • (1 - O) by
      rw [smul_smul, neg_mul, inv_mul_cancel₀ hc]; module]
    exact support_smul_one_add_smul_subset _ _ _

end Support

variable {n mX mZ : ℕ} (C : CSSCode n mX mZ)

/-- The `X` terms act on the qubits of the rows of `HX`, the `Z` terms on those of `HZ`. -/
theorem support_term :
    (∀ a, support (L := fun _ : Fin n => ZMod 2) (C.term (.inl a)) = {q | C.HX a q ≠ 0}) ∧
      ∀ b, support (L := fun _ : Fin n => ZMod 2) (C.term (.inr b)) = {q | C.HZ b q ≠ 0} := by
  have h2 : (2⁻¹ : ℂ) ≠ 0 := by norm_num
  refine ⟨fun a => ?_, fun b => ?_⟩
  · have h := support_smul_pauliString one_ne_zero (C.HX a) 0
    rw [one_smul, pauliString, pauliZString_zero, mul_one] at h
    exact (support_smul_one_sub h2 _).trans (h.trans (by simp))
  · have h := support_smul_pauliString one_ne_zero 0 (C.HZ b)
    rw [one_smul, pauliString, pauliXString_zero, one_mul] at h
    exact (support_smul_one_sub h2 _).trans (h.trans (by simp))

/-- **Sparseness in terms of the code Hamiltonian:** every term acts on at most `w` qubits, and
every qubit is touched by at most `w` terms of each type. -/
theorem isSparse_iff_support (w : ℕ) : C.IsSparse w ↔
    (∀ t, (support (L := fun _ : Fin n => ZMod 2) (C.term t)).ncard ≤ w) ∧
      ∀ q, {a | q ∈ support (L := fun _ : Fin n => ZMod 2) (C.term (.inl a))}.ncard ≤ w ∧
        {b | q ∈ support (L := fun _ : Fin n => ZMod 2) (C.term (.inr b))}.ncard ≤ w := by
  have hcard : ∀ {ι : Type} [Fintype ι] (v : ι → ZMod 2), {i | v i ≠ 0}.ncard = hammingNorm v :=
    fun v => by rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, hammingNorm]
  obtain ⟨hX, hZ⟩ := support_term C
  simp only [Sum.forall, hX, hZ, Set.mem_ofPred_eq, hcard]
  exact ⟨fun h => ⟨⟨h.rowX, h.rowZ⟩, fun q => ⟨h.colX q, h.colZ q⟩⟩,
    fun h => ⟨h.1.1, h.1.2, fun q => (h.2 q).1, fun q => (h.2 q).2⟩⟩

end Checks.SparseCode
