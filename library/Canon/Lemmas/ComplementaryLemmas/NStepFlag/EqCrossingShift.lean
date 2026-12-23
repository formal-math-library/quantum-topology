import Canon.Lemmas.ComplementaryLemmas.NStepFlag.CrossingShift
import Canon.Lemmas.ComplementaryLemmas.NStepFlag.EqCrossingDegree

/-!
# The equivariant crossing maps between shifted bimodules
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open _root_.NStepFlag

variable {r : ℕ}

/-- A map of equivariant bimodules of words of two letters that changes the degree by `δ` is a
2-morphism between the shifted bimodules, if the shifts differ by `δ` where both words can be
applied. -/
theorem mem_eqTwoMorphisms_of {k : DimSeq r} {s s' : ℤˣ × Fin r}
    {f : (eqIterated k [s, s']).1 →+ (eqIterated k [s', s]).1} (hf : IsEqBimodHom k f) {δ t t' : ℤ}
    (hd : ∀ d, ∀ x ∈ eqIteratedDeg k [s, s'] d, f x ∈ eqIteratedDeg k [s', s] (d + δ))
    (ht : (signedAction [s, s'] k).isSome → (signedAction [s', s] k).isSome → t = t' + δ) :
    f ∈ eqTwoMorphisms k [s, s'] [s', s] t t' := by
  refine ⟨hf, fun e x hx => ?_⟩
  by_cases h₁ : (signedAction [s, s'] k).isSome
  · by_cases h₂ : (signedAction [s', s] k).isSome
    · rw [show e - t' = e - t + δ by rw [ht h₁ h₂]; ring]
      exact hd _ x hx
    · have := subsingleton_eqIterated (k := k) (.inr h₂)
      rw [Subsingleton.elim (f x) 0]
      exact zero_mem _
  · have := subsingleton_eqIterated (k := k) (.inr h₁)
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _

end ComplementaryLemmas.NStepFlag
