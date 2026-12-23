/-
The undetectable errors of a stabilizer code.
-/
import Canon.Lemmas.Checks.Quantum.StabilizerGroundSpace
import Canon.Lemmas.Quantum.Stabilizer.Correctable

/-!
# The undetectable errors of a stabilizer code

An error of a stabilizer code is undetectable when it preserves the code space and is not a scalar
there.

## Main result

* `Checks.UndetectableError.isNontrivialLogical_iff`: the undetectable Pauli errors are the
  nontrivial logical operators, which are given by the stabilizer group alone.
-/

open Quantum Quantum.SymplecticCode

namespace Checks.UndetectableError

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}

/-- Operators that commute with the stabilizer group preserve the code space. -/
theorem apply_mem_codeSpace {P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (h : ∀ s ∈ S, Commute P s) {ψ : QubitSpace ι} (hψ : ψ ∈ stabilizerCodeSpace S) :
    P.1 ψ ∈ stabilizerCodeSpace S := by
  refine (mem_stabilizerCodeSpace_iff _).2 fun s hs => ?_
  have h1 : P.1 (s.1 ψ) = s.1 (P.1 ψ) := congrArg (fun U => U.1 ψ) (h s hs)
  rw [← h1, (mem_stabilizerCodeSpace_iff ψ).1 hψ s hs]

/-- **The undetectable Pauli errors of a stabilizer code.** They preserve the code space and are
not scalars there. -/
theorem isNontrivialLogical_iff (hS : IsStabilizerGroup S)
    {P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} : IsNontrivialLogical S P ↔
      P ∈ pauliGroup ι ∧ (∀ ψ ∈ stabilizerCodeSpace S, P.1 ψ ∈ stabilizerCodeSpace S) ∧
        ¬∃ c : ℂ, ∀ ψ ∈ stabilizerCodeSpace S, P.1 ψ = c • ψ := by
  have hle := hS.le_pauliGroup
  refine ⟨fun h => ⟨h.1, fun ψ hψ => apply_mem_codeSpace h.2.1 hψ, ?_⟩, ?_⟩
  · rintro ⟨c, hc⟩
    obtain ⟨h1, h2⟩ := (isNontrivialLogical_iff_pauliBits hle h.1).1 h
    rw [← LinearMap.BilinForm.orthogonal_orthogonal pairing_nondegenerate pairing_isRefl
      (bitsSubmodule S hle)] at h2
    obtain ⟨w, hw, hwP⟩ : ∃ w ∈ (pairing ι).orthogonal (bitsSubmodule S hle),
        pairing ι w (pauliBits P.1) ≠ 0 := by
      by_contra! h3
      exact h2 h3
    have hR := pauliOfBits_mem w
    have hRS : ∀ s ∈ S, Commute (pauliOfBits w) s := fun s hs =>
      ((commute_iff_pauliBits (hle hs) hR).2 (by
        rw [pauliBits_pauliOfBits]
        exact hw _ ⟨s, hs, rfl⟩)).symm
    have hRP : ¬Commute (pauliOfBits w) P := fun h3 => hwP (by
      rw [← pauliBits_pauliOfBits w]
      exact (commute_iff_pauliBits hR h.1).1 h3)
    obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (StabilizerGroup.codeSpace_ne_bot hS)
    have h4 := congrArg (fun A : QubitSpace ι →L[ℂ] QubitSpace ι => A ψ)
      (mul_eq_neg_one_smul_mul_of_not_commute hR h.1 hRP)
    simp only [mul_apply_eq_comp, smul_apply, hc ψ hψ, hc _ (apply_mem_codeSpace hRS hψ),
      map_smul] at h4
    have h5 : c • (pauliOfBits w).1 ψ = 0 := (smul_eq_zero.1 (by
      linear_combination (norm := module) h4 : (2 : ℂ) • c • (pauliOfBits w).1 ψ = 0)).resolve_left
        two_ne_zero
    have key : ∀ U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι), U.1 ψ ≠ 0 := fun U hU => hψ0 (by
      rw [← norm_eq_zero, ← ContinuousLinearMap.norm_map_of_mem_unitary U.2 ψ, hU, norm_zero])
    refine (smul_eq_zero.1 h5).elim (fun h6 => key P ?_) (key _)
    rw [hc ψ hψ, h6, zero_smul]
  · rintro ⟨hP, h1, h2⟩
    refine ⟨hP, commute_of_mapsTo hle (StabilizerGroup.codeSpace_ne_bot hS) hP h1, ?_⟩
    rintro ⟨a, s, hs, h3⟩
    refine h2 ⟨Complex.I ^ a, fun ψ hψ => ?_⟩
    rw [h3, smul_apply, (mem_stabilizerCodeSpace_iff ψ).1 hψ s hs]

end Checks.UndetectableError
