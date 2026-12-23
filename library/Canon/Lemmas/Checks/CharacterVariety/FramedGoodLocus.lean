/-
The good representations form an open subvariety of the framed character variety.
-/
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalFiniteType

/-!
# The good locus of the framed character variety

Ganev, Jordan and Safronov take the open subvariety of the framed character variety whose points are
the representations with a closed orbit and the centre as their stabiliser.  Here it is shown that
these representations do form an open subvariety.

## Main results

* `ChainFactorization.ClassicalCharacterVariety.Representation.exists_setOf_isGood_eq`
-/

noncomputable section

open ShortProofs.GoodLocus

namespace ChainFactorization.ClassicalCharacterVariety.Representation

/-- **The good representations form an open subvariety** of the framed character variety of a
closed surface, for every connected reductive group: they are the representations at which one of
some functions is not zero. -/
theorem exists_setOf_isGood_eq {I Λ : Type*} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (G : QuantumGroup.ReductiveDatum I Λ) (g : ℕ) :
    ∃ S : Set (RepRing (ClassicalFunctions G) g),
      {ρ : Representation (ClassicalFunctions G) g | ρ.IsGood} =
        {ρ : Representation (ClassicalFunctions G) g | ∃ f ∈ S, ρ.eval f ≠ 0} := by
  have := isDomain_classicalFunctions G
  have := finiteType_classicalFunctions G
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_classicalFunctions G
  refine ⟨{f | ∀ σ : Representation (ClassicalFunctions G) g, σ.eval f ≠ 0 → σ.IsGood},
    Set.ext fun ρ => ⟨fun hρ => ?_, fun ⟨f, hf, hρ⟩ => hf ρ hρ⟩⟩
  obtain ⟨f, hf, hgood⟩ := exists_invariant_forall_isGood hμ hρ
  exact ⟨f, hgood, hf⟩

end ChainFactorization.ClassicalCharacterVariety.Representation

end
