/-
The second indicator of an irreducible module in positive characteristic: proof.
-/
import Canon.Lemmas.HandleCalculus.Cosemisimple
import Canon.Lemmas.FurtherTheorems.HopfFrobeniusSchur.Involutory
import Canon.FurtherTheorems.HopfFrobeniusSchur.Statements

/-!
# The second indicator of an irreducible module

The library reads the second indicator off the invariant forms of a module when the antipode is an
involution and the dimension is not zero in the field.
-/

namespace FurtherTheorems.HopfFrobeniusSchur

open Hopf

/-- The second indicator of an irreducible module is `0`, `1` or `-1`, and it tells which kind of
non-degenerate invariant form the module has.

Route: the antipode is an involution by Larson and Radford in characteristic zero and by Etingof and
Gelaki in positive characteristic (`isInvolutory_and_finrank_ne_zero`). Departure: the source
computes the indicator with the dual bases of the matrix blocks; here it comes from Schur's lemma on
invariant forms with the flip (`StandardForms.FrobeniusSchur.indicator_two_cases`). -/
theorem frobeniusSchurIndicator_two_classification_proved {k H V : Type*} [Field k]
    [IsAlgClosed k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    (hk : ∀ p : ℕ, p ≠ 0 → CharP k p → p ≠ 2 ∧ HandleCalculus.IsCosemisimple k H)
    [AddCommGroup V] [Module k V] (ρ : H →ₐ[k] Module.End k V) (hρ : IsIrreducibleRep ρ) :
    FiniteDimensional k V ∧
      (frobeniusSchurIndicator 2 ρ = 0 ∨ frobeniusSchurIndicator 2 ρ = 1 ∨
        frobeniusSchurIndicator 2 ρ = -1) ∧
      (frobeniusSchurIndicator 2 ρ ≠ 0 ↔
        ∃ e : V ≃ₗ[k] Module.Dual k V, IsRepHom ρ (dualRep ρ) e.toLinearMap) ∧
      (frobeniusSchurIndicator 2 ρ = 1 ↔
        ∃ β : LinearMap.BilinForm k V,
          β.Nondegenerate ∧ (∀ v w, β w v = β v w) ∧ IsInvariantForm ρ β) ∧
      (frobeniusSchurIndicator 2 ρ = -1 ↔
        ∃ β : LinearMap.BilinForm k V,
          β.Nondegenerate ∧ (∀ v w, β w v = -β v w) ∧ IsInvariantForm ρ β) := by
  obtain ⟨hS, hd⟩ := isInvolutory_and_finrank_ne_zero fun p hp h =>
    HandleCalculus.Coalg.isSemisimpleRing_dual_iff.2 (hk p hp h).2
  simpa only [and_comm (a := IsInvariantForm ρ _)] using
    StandardForms.FrobeniusSchur.indicator_two_cases hS hd ρ hρ

end FurtherTheorems.HopfFrobeniusSchur
