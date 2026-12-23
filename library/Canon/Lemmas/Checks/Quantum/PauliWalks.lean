/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Quantum.Stabilizer.BitSpace
import Canon.Quantum.Stabilizer.EnergyBarrier

/-!
# Walks on the Pauli group

Bravyi and Terhal (p. 6) call a sequence of Pauli operators a walk if neighbours differ on at most
one qubit, and use walks to implement an error by errors on single qubits.

## Main results

* `Checks.isPauliWalk_iff_pauliBits`: as tensor products of `I`, `σˣ`, `σʸ`, `σᶻ` neighbours have
  the same factor on all qubits but one.
* `Checks.exists_isPauliWalk_iff`: an error is implemented by `T` errors on single qubits exactly
  when its weight is at most `T`.
-/

open Quantum

namespace Checks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quotient of two Pauli operators acts on the qubits at which their factors differ. -/
theorem support_inv_mul {P Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hP : P ∈ pauliGroup ι)
    (hQ : Q ∈ pauliGroup ι) :
    support (P⁻¹ * Q).1 = {j | pauliBits P.1 j ≠ pauliBits Q.1 j} := by
  rw [support_eq_pauliBits (mul_mem (inv_mem hP) hQ), pauliBits_mul (inv_mem hP) hQ,
    pauliBits_inv hP]
  ext j
  simp only [Set.mem_ofPred_eq, Pi.add_apply, ne_eq]
  rw [← ZModModule.sub_eq_add, sub_eq_zero]

/-- **Walks by tensor factors.**  A sequence of Pauli operators is a walk exactly when neighbours
have the same tensor factor, up to a phase, on all qubits but at most one. -/
theorem isPauliWalk_iff_pauliBits {T : ℕ}
    {γ : Fin (T + 1) → unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    {P Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} :
    IsPauliWalk γ P Q ↔ γ 0 = P ∧ γ (Fin.last T) = Q ∧ (∀ t, γ t ∈ pauliGroup ι) ∧
      ∀ t : Fin T, {j | pauliBits (γ t.castSucc).1 j ≠ pauliBits (γ t.succ).1 j}.Subsingleton := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hγ =>
    forall_congr' fun t => ?_
  rw [weight, support_inv_mul (hγ _) (hγ _), Set.ncard_le_one_iff_subsingleton]

/-- **Errors by errors on single qubits.**  A Pauli error is reached from the identity by a walk of
`T` steps exactly when it acts on at most `T` qubits. -/
theorem exists_isPauliWalk_iff {T : ℕ} (hT : 0 < T)
    {E : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hE : E ∈ pauliGroup ι) :
    (∃ γ : Fin (T + 1) → unitary (QubitSpace ι →L[ℂ] QubitSpace ι), IsPauliWalk γ 1 E) ↔
      weight E.1 ≤ T := by
  classical
  simp only [isPauliWalk_iff_pauliBits]
  rw [weight, support_eq_pauliBits hE]
  constructor
  · rintro ⟨γ, h0, rfl, hγ, hs⟩
    have key : ∀ t : Fin (T + 1), {j | pauliBits (γ t).1 j ≠ 0}.ncard ≤ t := by
      intro t
      induction t using Fin.induction with
      | zero => simp [h0, pauliBits_one]
      | succ t ih =>
        have hsub : {j | pauliBits (γ t.succ).1 j ≠ 0} ⊆ {j | pauliBits (γ t.castSucc).1 j ≠ 0} ∪
            {j | pauliBits (γ t.castSucc).1 j ≠ pauliBits (γ t.succ).1 j} := fun j hj => by
          by_cases h : pauliBits (γ t.castSucc).1 j = 0
          · exact Or.inr fun e => hj (e.symm.trans h)
          · exact Or.inl h
        refine (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans ?_)
        exact add_le_add ih (Set.ncard_le_one_iff_subsingleton.2 (hs t))
    exact key (Fin.last T)
  · intro hw
    let S : Finset ι := Finset.univ.filter fun j => pauliBits E.1 j ≠ 0
    have hS : S.card ≤ T := by
      rw [← Set.ncard_coe_finset]
      simpa [S] using hw
    let r : ι → ℕ := fun j => if h : j ∈ S then (S.equivFin ⟨j, h⟩).val else T
    have hr : ∀ j ∈ S, r j < T := fun j hj => by
      simp only [r, dif_pos hj]
      exact (S.equivFin ⟨j, hj⟩).isLt.trans_le hS
    have hinj : ∀ i ∈ S, ∀ j ∈ S, r i = r j → i = j := fun i hi j hj h => by
      simp only [r, dif_pos hi, dif_pos hj] at h
      exact congrArg Subtype.val (S.equivFin.injective (Fin.ext h))
    have hout : ∀ j ∉ S, pauliBits E.1 j = 0 := fun j hj => by simpa [S] using hj
    let γ : Fin (T + 1) → unitary (QubitSpace ι →L[ℂ] QubitSpace ι) := fun t =>
      if t = Fin.last T then E else if t = 0 then 1 else
        pauliOfBits fun j => if r j < t then pauliBits E.1 j else 0
    have hlast : (0 : Fin (T + 1)) ≠ Fin.last T := fun h => hT.ne (congrArg Fin.val h)
    have hbits : ∀ t j, pauliBits (γ t).1 j = if r j < t then pauliBits E.1 j else 0 := by
      intro t j
      by_cases h1 : t = Fin.last T
      · subst h1
        by_cases hj : j ∈ S
        · simp [γ, hr j hj]
        · simp [γ, hout j hj]
      · by_cases h2 : t = 0
        · subst h2
          simp [γ, hlast, pauliBits_one]
        · simp only [γ, if_neg h1, if_neg h2, pauliBits_pauliOfBits]
    refine ⟨γ, by simp [γ, hlast], by simp [γ], fun t => ?_, fun t i hi j hj => ?_⟩
    · simp only [γ]
      split_ifs
      exacts [hE, one_mem _, pauliOfBits_mem _]
    · have key : ∀ i, pauliBits (γ t.castSucc).1 i ≠ pauliBits (γ t.succ).1 i →
          i ∈ S ∧ r i = t := fun i hi => by
        have hiS : i ∈ S := by
          by_contra h
          exact hi (by rw [hbits, hbits, hout i h]; simp)
        refine ⟨hiS, ?_⟩
        by_contra hne
        refine hi ?_
        rw [hbits, hbits]
        refine if_congr ?_ rfl rfl
        rw [Fin.val_castSucc, Fin.val_succ]
        omega
      exact hinj i (key i hi).1 j (key j hj).1 ((key i hi).2.trans (key j hj).2.symm)

end Checks
