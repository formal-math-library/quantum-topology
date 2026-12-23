/-
Stabilizer groups are the groups of Pauli operators that fix a vector, and their code spaces are
ground spaces.
-/
import Canon.Lemmas.Quantum.GroundSpace
import Canon.Lemmas.Quantum.Stabilizer.CodeDimension

/-!
# Stabilizer groups and the ground spaces of their Hamiltonians

A group of Pauli operators is a stabilizer group exactly when it fixes some non-zero vector
(`Checks.StabilizerGroup.isStabilizerGroup_iff`), so the conditions that the group is abelian and
does not contain `-I` say that the group has a code space. The elements of a stabilizer group are
self-adjoint, and for generators `S₁`, …, `Sₘ` of the group the code space is the space of ground
states of the Hamiltonian `H = -∑ₐ Sₐ` (`Checks.StabilizerGroup.groundSpace_neg_sum`).
-/

open Quantum

namespace Checks.StabilizerGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}

/-- The code space consists of the vectors that all elements of the group fix. -/
theorem mem_codeSpace_iff {ψ : QubitSpace ι} :
    ψ ∈ stabilizerCodeSpace S ↔ ∀ s ∈ S, s.1 ψ = ψ := by
  simp [stabilizerCodeSpace, Submodule.mem_iInf]

/-- A stabilizer group has a code space that is not zero. -/
theorem codeSpace_ne_bot (hS : IsStabilizerGroup S) : stabilizerCodeSpace S ≠ ⊥ := by
  intro h
  have h1 := hS.finrank_codeSpace
  rw [h, finrank_bot, zero_mul] at h1
  exact (pow_ne_zero _ two_ne_zero) h1.symm

/-- **What a stabilizer group is for.** A group of Pauli operators is abelian and does not contain
`-I` if and only if its elements have a common non-zero fixed vector. -/
theorem isStabilizerGroup_iff :
    IsStabilizerGroup S ↔ S ≤ pauliGroup ι ∧ stabilizerCodeSpace S ≠ ⊥ := by
  refine ⟨fun h => ⟨h.le_pauliGroup, codeSpace_ne_bot h⟩, fun ⟨hS, h⟩ => ?_⟩
  obtain ⟨ψ, hψ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  rw [mem_codeSpace_iff] at hψ
  refine ⟨hS, fun s hs t ht => ?_, fun h1 => ?_⟩
  · have hc : s * t * s⁻¹ * t⁻¹ ∈ S := mul_mem (mul_mem (mul_mem hs ht) (inv_mem hs)) (inv_mem ht)
    have hb : pauliBits (s * t * s⁻¹ * t⁻¹).1 = 0 := by
      rw [pauliBits_mul (mul_mem (mul_mem (hS hs) (hS ht)) (inv_mem (hS hs))) (inv_mem (hS ht)),
        pauliBits_mul (mul_mem (hS hs) (hS ht)) (inv_mem (hS hs)), pauliBits_mul (hS hs) (hS ht),
        pauliBits_inv (hS hs), pauliBits_inv (hS ht),
        show ∀ x y : ι → ZMod 2 × ZMod 2, x + y + x + y = (x + x) + (y + y) by intros; abel,
        ZModModule.add_self, ZModModule.add_self, add_zero]
    obtain ⟨a, ha⟩ := exists_eq_I_pow_smul_pauliBits (hS hc)
    simp only [hb, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero] at ha
    change _ = Complex.I ^ a • pauliString (0 : ι → ZMod 2) 0 at ha
    have h1 := hψ _ hc
    rw [ha, pauliString_zero] at h1
    have h2 : Complex.I ^ a = 1 := smul_left_injective ℂ h0 (h1.trans (one_smul ℂ ψ).symm)
    rw [h2, pauliString_zero, one_smul] at ha
    have h3 : s * t * s⁻¹ * t⁻¹ = 1 := Subtype.ext ha
    exact commutatorElement_eq_one_iff_commute.1 h3
  · have h2 : -ψ = ψ := hψ _ h1
    have h3 : (2 : ℂ) • ψ = 0 := by rw [two_smul, ← neg_add_cancel ψ, h2]
    exact h0 ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

/-- The elements of a stabilizer group square to the identity. -/
theorem mul_self_eq_one (hS : IsStabilizerGroup S)
    {s : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hs : s ∈ S) : s * s = 1 := by
  refine hS.eq_one_of_pauliBits_eq_zero (mul_mem hs hs) ?_
  rw [pauliBits_mul (hS.le_pauliGroup hs) (hS.le_pauliGroup hs), ZModModule.add_self]

/-- The elements of a stabilizer group are self-adjoint. -/
theorem isSelfAdjoint_of_mem (hS : IsStabilizerGroup S)
    {s : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hs : s ∈ S) : IsSelfAdjoint s.1 :=
  congrArg Subtype.val (eq_inv_of_mul_eq_one_left (mul_self_eq_one hS hs)).symm

/-- The code space of the group that `s 1`, …, `s m` generate consists of the vectors that they
fix. -/
theorem mem_codeSpace_closure_iff {m : ℕ} {s : Fin m → unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    {ψ : QubitSpace ι} :
    ψ ∈ stabilizerCodeSpace (Subgroup.closure (Set.range s)) ↔ ∀ a, (s a).1 ψ = ψ := by
  rw [mem_codeSpace_iff]
  refine ⟨fun h a => h _ (Subgroup.subset_closure ⟨a, rfl⟩), fun h t ht => ?_⟩
  induction ht using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact h a
  | one => rfl
  | mul x y _ _ hx hy =>
    change x.1 (y.1 ψ) = ψ
    rw [hy, hx]
  | inv x _ hx =>
    conv_lhs => rw [← hx]
    change (x⁻¹ * x).1 ψ = ψ
    rw [inv_mul_cancel]
    rfl

/-- **The code space is a ground space.** If `s 1`, …, `s m` generate a stabilizer group, then its
code space is the space of ground states of the Hamiltonian `H = -∑ₐ s a`. -/
theorem groundSpace_neg_sum (hS : IsStabilizerGroup S) {m : ℕ}
    (s : Fin m → unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
    (hs : Subgroup.closure (Set.range s) = S) :
    groundSpace (-∑ a, (s a).1) = stabilizerCodeSpace S := by
  have hmem : ∀ a, s a ∈ S := fun a => hs ▸ Subgroup.subset_closure ⟨a, rfl⟩
  have hfix : ∀ ψ, (∀ a, (s a).1 ψ = ψ) ↔ ψ ∈ stabilizerCodeSpace S :=
    fun ψ => hs ▸ mem_codeSpace_closure_iff.symm
  have hnorm : ∀ a ψ, ‖(s a).1 ψ‖ = ‖ψ‖ := fun a => Unitary.norm_map (s a)
  have hsum : -∑ a, (s a).1 = -∑ a, (((1 : ℝ) : ℂ)) • (s a).1 := by simp
  obtain ⟨ψ, hψ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (codeSpace_ne_bot hS)
  have hH : IsSelfAdjoint (-∑ a, (s a).1) :=
    IsSelfAdjoint.neg (R := QubitSpace ι →L[ℂ] QubitSpace ι)
      (isSelfAdjoint_sum Finset.univ fun a _ => isSelfAdjoint_of_mem hS (hmem a))
  rw [groundSpace_eq_of_isLeast _ hH (-∑ _a : Fin m, (1 : ℝ)) (hsum ▸
    isLeast_eigenvalue_neg_sum_smul (fun _ => 1) (fun _ => one_pos) (fun a => (s a).1) hnorm
      ⟨ψ, h0, (hfix ψ).2 hψ⟩)]
  refine SetLike.coe_injective ?_
  rw [hsum, coe_eigenspace_neg_sum_smul (fun _ => 1) (fun _ => one_pos) (fun a => (s a).1) hnorm]
  exact Set.ext hfix

end Checks.StabilizerGroup
