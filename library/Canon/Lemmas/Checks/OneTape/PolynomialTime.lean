/-
Polynomial time on machines with one tape.
-/
import Canon.Lemmas.Checks.OneTape.FromStacks
import Canon.Lemmas.Checks.OneTape.ToStacks

/-!
# Polynomial time on machines with one tape

The function problems of `Complexity.InFP` are those that a deterministic Turing machine with one
tape, finitely many letters and finitely many states solves in a time that is polynomial in the
length of the input.  So it plays no role that the machines in the definition have several stacks,
nor that the alphabets of their working stacks may be infinite.

## Main results

* `Checks.OneTape.inFP_iff_exists_machine`: the characterisation.
-/

namespace Checks.OneTape

/-- **The class FP on machines with one tape.**  A function problem lies in FP exactly when its
codes are injective and a machine with one tape computes it in polynomial time. -/
theorem inFP_iff_exists_machine {α β Γ₀ Γ₁ : Type} [Finite Γ₁] {enc : α → List Γ₀}
    {out : β → List Γ₁} {f : α → β} :
    Complexity.InFP enc out f ↔ Function.Injective enc ∧ Function.Injective out ∧
      ∃ (M : Machine Γ₀ Γ₁) (p : Polynomial ℕ),
        ∀ a, M.OutputsWithin (enc a) (out (f a)) (p.eval (enc a).length) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨M, p, h⟩
    obtain ⟨M', D, h'⟩ := exists_outputsWithin_cost M
    obtain ⟨q, hq⟩ := exists_eval_eq_cost D p
    exact ⟨M', q, fun a => hq (enc a).length ▸ h' _ _ _ (h a)⟩
  · rintro ⟨M, p, h⟩
    exact ⟨M.toStacks, 4 * .X + 3 * p + 6, fun a => by
      simpa using Machine.outputsWithin_toStacks (h a)⟩

end Checks.OneTape
