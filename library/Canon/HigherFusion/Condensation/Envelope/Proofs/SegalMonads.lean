import Canon.HigherFusion.Condensation.Envelope.Proofs

/-!
# The monads and bimodules form a Segal space

For a locally condensation complete category the space of condensation monads, bimodules and their
higher morphisms is an (n+1)-fold Segal space, so it has a completion, which is the condensation
completion.

## Main results

* `HigherFusion.Condensation.isNFoldSegal_monadsAndBimodules_of_isLocallyCondensationComplete`
* `HigherFusion.Condensation.exists_isCompletion_monadsAndBimodules`
-/

universe u

open CategoryTheory HigherCat

namespace HigherFusion.Condensation

variable {n : ℕ} (C : InftyNCat.{u} (n + 1))

/-- **The monads and bimodules of a locally condensation complete category form a Segal space.** -/
theorem isNFoldSegal_monadsAndBimodules_of_isLocallyCondensationComplete
    (hC : IsLocallyCondensationComplete C.obj) : IsNFoldSegal (monadsAndBimodules C.obj) := by
  obtain ⟨K, f, hf, -, cK⟩ := exists_extension C hC
  exact isNFoldSegal_monadsAndBimodules (restrictionEquivalence n) C.property K.property hf cK

/-- The monads and bimodules of a locally condensation complete category have a completion. -/
theorem exists_isCompletion_monadsAndBimodules (hC : IsLocallyCondensationComplete C.obj) :
    ∃ (T : InftyNCat.{u} (n + 1)) (c : monadsAndBimodules C.obj ⟶ T.obj), IsCompletion c := by
  obtain ⟨Y, c, hc⟩ :=
    exists_isCompletion (isNFoldSegal_monadsAndBimodules_of_isLocallyCondensationComplete C hC)
  exact ⟨⟨Y, hc.2.1⟩, c, hc⟩

end HigherFusion.Condensation
