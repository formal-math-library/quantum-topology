import Canon.Lemmas.Quantum.CSSCodeDimension
import Canon.Quantum.CSSCode
import Canon.Quantum.StabilizerHamiltonian

/-!
# The Hamiltonians of CSS codes

The operators `σᶻ` of all qubits have the bit strings as common eigenvectors, and the operators `σˣ`
have their Hadamard transforms.  On these vectors a term of the code Hamiltonian is `0` or `1`: it
tells whether its check is violated.  The stabilizer Hamiltonians of `X` and `Z` checks are exactly
the Hamiltonians of CSS codes, with the same number of terms and the same locality.

* `Checks.CodeHamiltonian.term_inl_apply`, `Checks.CodeHamiltonian.term_inr_apply`: the terms count
  violated checks.
* `Checks.CodeHamiltonian.isStabilizerHamiltonian_iff`: the stabilizer Hamiltonians.
-/

open Quantum

namespace Checks.CodeHamiltonian

section Strings

/-- The sign of a sum of two bits. -/
theorem sign_add (s t : ZMod 2) :
    (if s + t = 0 then (1 : ℂ) else -1) = (if s = 0 then 1 else -1) * if t = 0 then 1 else -1 := by
  obtain rfl | rfl := (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) s <;>
    obtain rfl | rfl := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A family of operators that multiplies over sums of patterns acts on a common eigenvector of its
members with a single qubit by the sign of the dot product. -/
theorem string_apply {P : (ι → ZMod 2) → Module.End ℂ (EuclideanSpace ℂ (ι → ZMod 2))}
    (h0 : P 0 = 1) (hadd : ∀ a b, P (a + b) = P a * P b) {ψ : EuclideanSpace ℂ (ι → ZMod 2)}
    {y : ι → ZMod 2} (h : ∀ i, P (Pi.single i 1) ψ = (if y i = 0 then (1 : ℂ) else -1) • ψ)
    (a : ι → ZMod 2) : P a ψ = (if a ⬝ᵥ y = 0 then (1 : ℂ) else -1) • ψ := by
  have key : ∀ S : Finset ι, P (∑ i ∈ S, Pi.single i (a i)) ψ =
      (if ∑ i ∈ S, a i * y i = 0 then (1 : ℂ) else -1) • ψ := fun S => by
    induction S using Finset.induction_on with
    | empty => simp [h0]
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, Module.End.mul_apply, ih, map_smul,
        sign_add, mul_comm, mul_smul]
      congr 1
      obtain ha | ha := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (a i)
      · simp [ha, h0]
      · rw [ha, h i, one_mul]
  have h1 := key Finset.univ
  rwa [Finset.univ_sum_single] at h1

end Strings

variable {n mX mZ : ℕ} (C : CSSCode n mX mZ)

/-- **A term of `X` type tells whether its check is violated:** on a common eigenvector of the
operators `σˣ`, with eigenvalues `(-1) ^ y i`, it is the bit of `HX * y` at the check. -/
theorem term_inl_apply {ψ : EuclideanSpace ℂ (Fin n → ZMod 2)} {y : Fin n → ZMod 2}
    (h : ∀ i, pauliX i ψ = (if y i = 0 then (1 : ℂ) else -1) • ψ) (a : Fin mX) :
    C.term (.inl a) ψ = ((C.HX.mulVec y a).val : ℂ) • ψ := by
  have h1 : pauliXString (C.HX a) ψ = (if C.HX a ⬝ᵥ y = 0 then (1 : ℂ) else -1) • ψ :=
    string_apply (P := fun c => (pauliXString c).toLinearMap) (by simp [pauliXString_zero])
      (fun a b => by rw [← pauliXString_mul]; rfl)
      (fun i => by rw [← h i, pauliX_eq_pauliXString]; rfl) _
  change (2⁻¹ : ℂ) • (ψ - pauliXString (C.HX a) ψ) = ((C.HX a ⬝ᵥ y).val : ℂ) • ψ
  rw [h1]
  obtain h2 | h2 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (C.HX a ⬝ᵥ y) <;> rw [h2]
  · simp
  · simp [ZMod.val_one]
    module

/-- **A term of `Z` type tells whether its check is violated:** on a common eigenvector of the
operators `σᶻ`, with eigenvalues `(-1) ^ y i`, it is the bit of `HZ * y` at the check. -/
theorem term_inr_apply {ψ : EuclideanSpace ℂ (Fin n → ZMod 2)} {y : Fin n → ZMod 2}
    (h : ∀ i, pauliZ i ψ = (if y i = 0 then (1 : ℂ) else -1) • ψ) (b : Fin mZ) :
    C.term (.inr b) ψ = ((C.HZ.mulVec y b).val : ℂ) • ψ := by
  have h1 : pauliZString (C.HZ b) ψ = (if C.HZ b ⬝ᵥ y = 0 then (1 : ℂ) else -1) • ψ :=
    string_apply (P := fun c => (pauliZString c).toLinearMap) (by simp [pauliZString_zero])
      (fun a b => by rw [← pauliZString_mul]; rfl)
      (fun i => by rw [← h i, pauliZ_eq_pauliZString]; rfl) _
  change (2⁻¹ : ℂ) • (ψ - pauliZString (C.HZ b) ψ) = ((C.HZ b ⬝ᵥ y).val : ℂ) • ψ
  rw [h1]
  obtain h2 | h2 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (C.HZ b ⬝ᵥ y) <;> rw [h2]
  · simp
  · simp [ZMod.val_one]
    module

/-- **The stabilizer Hamiltonians of `X` and `Z` checks are the Hamiltonians of CSS codes.** The
code has as many checks as the Hamiltonian has terms, each on at most `k` qubits. -/
theorem isStabilizerHamiltonian_iff {k m : ℕ}
    {H : EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2)} :
    IsStabilizerHamiltonian k m H ↔ ∃ (mX mZ : ℕ) (C : CSSCode n mX mZ), mX + mZ = m ∧
      (∀ a, hammingNorm (C.HX a) ≤ k) ∧ (∀ b, hammingNorm (C.HZ b) ≤ k) ∧ H = C.hamiltonian := by
  classical
  constructor
  · rintro ⟨g, hg, hcomm, -, rfl⟩
    choose c hc ht using hg
    let p : Fin m → Prop := fun j => g j = pauliXString (c j)
    let eX := (Fintype.equivFin {j // p j}).symm
    let eZ := (Fintype.equivFin {j // ¬ p j}).symm
    have hz : ∀ j : {j // ¬ p j}, g j = pauliZString (c j) := fun j => (ht j).resolve_left j.2
    refine ⟨_, _, ⟨Matrix.of fun a => c (eX a), Matrix.of fun b => c (eZ b), ?_⟩, ?_,
      fun a => hc _, fun b => hc _, ?_⟩
    · ext a b
      have h := hcomm (eX a) (eZ b)
      rw [(eX a).2, hz, commute_pauliXString_pauliZString_iff] at h
      exact h
    · rw [Fintype.card_subtype_compl, Fintype.card_fin]
      exact Nat.add_sub_cancel' ((Fintype.card_subtype_le p).trans_eq (Fintype.card_fin m))
    · rw [CSSCode.hamiltonian, Fintype.sum_sum_type, ← Fintype.sum_subtype_add_sum_subtype p]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [← eX.sum_comp]
        exact Finset.sum_congr rfl fun a _ => by rw [(eX a).2]; rfl
      · rw [← eZ.sum_comp]
        exact Finset.sum_congr rfl fun b _ => by rw [hz]; rfl
  · rintro ⟨mX, mZ, C, rfl, hX, hZ, rfl⟩
    have hab : ∀ a b, C.HX a ⬝ᵥ C.HZ b = 0 := fun a b => congrFun (congrFun C.orthogonal a) b
    obtain ⟨ψ, h0, hψX, hψZ⟩ := exists_ne_zero_forall_string_eq_self
      (fun a => C.HX a) (fun b => C.HZ b) hab
    let P : Fin mX ⊕ Fin mZ → _ :=
      Sum.elim (fun a => pauliXString (C.HX a)) fun b => pauliZString (C.HZ b)
    have h1 : ∀ t, ∃ c, hammingNorm c ≤ k ∧ (P t = pauliXString c ∨ P t = pauliZString c)
      | .inl a => ⟨_, hX a, .inl rfl⟩
      | .inr b => ⟨_, hZ b, .inr rfl⟩
    have h2 : ∀ s t, Commute (P s) (P t)
      | .inl _, .inl _ => commute_pauliXString _ _
      | .inl a, .inr b => commute_pauliXString_pauliZString (hab a b)
      | .inr b, .inl a => (commute_pauliXString_pauliZString (hab a b)).symm
      | .inr _, .inr _ => commute_pauliZString _ _
    have h3 : ∀ t, C.term t = (2⁻¹ : ℂ) • (1 - P t)
      | .inl _ => rfl
      | .inr _ => rfl
    refine ⟨fun j => P (finSumFinEquiv.symm j), fun j => h1 _, fun i j => h2 _ _,
      ⟨ψ, h0, fun j => ?_⟩, ?_⟩
    · exact Sum.rec (motive := fun t => P t ψ = ψ) hψX hψZ (finSumFinEquiv.symm j)
    · rw [CSSCode.hamiltonian, ← finSumFinEquiv.symm.sum_comp]
      exact Finset.sum_congr rfl fun j _ => h3 _

end Checks.CodeHamiltonian
