/-
The trace of the antipode of a semisimple Hopf algebra in positive characteristic: proof.
-/
import Canon.Lemmas.HandleCalculus.Cosemisimple
import Canon.Lemmas.FurtherTheorems.HopfFrobeniusSchur.Involutory
import Canon.Lemmas.StandardForms.FrobeniusSchur.CharacterSum
import Canon.FurtherTheorems.HopfFrobeniusSchur.Statements

/-!
# The trace of the antipode as a sum over the irreducible characters

The library has the formula for a finite list of representations. The list runs once through the
set of irreducible characters, and the second indicator of a representation depends only on its
character.
-/

namespace FurtherTheorems.HopfFrobeniusSchur

open Hopf

/-- The trace of the antipode is the sum of `ν₂ χ * χ 1` over the irreducible characters.

Route: the antipode is an involution by Larson and Radford in characteristic zero and by Etingof and
Gelaki in positive characteristic (`isInvolutory_and_finrank_ne_zero`). Departure: the source
computes the trace with the dual bases of the matrix blocks; here it comes from Radford's trace
formula and the decomposition of the regular character
(`StandardForms.FrobeniusSchur.exists_trace_antipode_eq_sum`). -/
theorem trace_antipode_eq_sum_frobeniusSchurIndicator_proved {k H : Type*} [Field k]
    [IsAlgClosed k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    (hk : ∀ p : ℕ, p ≠ 0 → CharP k p → p ≠ 2 ∧ HandleCalculus.IsCosemisimple k H) :
    (irreducibleCharacters k H).Finite ∧
      ∀ (n : irreducibleCharacters k H → ℕ) (ρ : ∀ χ, H →ₐ[k] Module.End k (Fin (n χ) → k)),
        (∀ χ h, χ.1 h = LinearMap.trace k (Fin (n χ) → k) (ρ χ h)) →
          LinearMap.trace k H (HopfAlgebra.antipode k) =
            ∑ᶠ χ, frobeniusSchurIndicator 2 (ρ χ) * χ.1 1 := by
  obtain ⟨hS, hd⟩ := isInvolutory_and_finrank_ne_zero fun p hp h =>
    HandleCalculus.Coalg.isSemisimpleRing_dual_iff.2 (hk p hp h).2
  obtain ⟨m, d, τ, hτ, hinj, hall, hsum⟩ :=
    StandardForms.FrobeniusSchur.exists_trace_antipode_eq_sum hS hd
  let χ (i : Fin m) : irreducibleCharacters k H :=
    ⟨LinearMap.trace k _ ∘ₗ (τ i).toLinearMap, d i, τ i, hτ i, fun _ => rfl⟩
  have hχ : Function.Bijective χ := by
    refine ⟨fun i j h => hinj (funext fun a => LinearMap.congr_fun (congrArg Subtype.val h) a), ?_⟩
    rintro ⟨φ, n, σ, hσ, hφ⟩
    obtain ⟨i, hi⟩ := hall n σ hσ
    exact ⟨i, Subtype.ext (LinearMap.ext fun a => ((hφ a).trans (hi a)).symm)⟩
  have := Finite.of_surjective χ hχ.2
  refine ⟨Set.toFinite _, fun n ρ hρ => ?_⟩
  rw [hsum, ← finsum_eq_sum_of_fintype]
  refine finsum_eq_of_bijective χ hχ fun i => ?_
  simp only [frobeniusSchurIndicator, ← hρ]
  rfl

end FurtherTheorems.HopfFrobeniusSchur
