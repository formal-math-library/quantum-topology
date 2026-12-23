/-
Composites of centered bimodule categories are unique up to equivalence.
-/
import Canon.Lemmas.PrTensor.BimoduleCompositeExistence
import Canon.Lemmas.PrTensor.InducedFunctorCentered

/-!
# Uniqueness of composites of centered bimodule categories

The composite of two centered bimodule categories is given by a presentation of their relative
tensor product. Any two composites are related by an equivalence of bimodule categories that
respects the centered structures and carries one presentation to the other.

## Main statements

* `Checks.exists_centeredHom_isEquivalence`
-/

universe u

open CategoryTheory PrTensor

namespace Checks

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}
  {M : CenteredBimod C D} {N : CenteredBimod D E} {Q Q' : CenteredBimod C E}

/-- Between two composites of the centered bimodule categories `M` and `N` there is a centered
bimodule functor induced by the identities of `M` and `N`, and it is an equivalence. -/
theorem exists_centeredHom_isEquivalence (c : CenteredBimod.Composite M N Q)
    (c' : CenteredBimod.Composite M N Q') :
    ∃ H : Q ⟶ Q',
      TensorCat.IsInducedFunctor c.toComposite.functor c'.toComposite.functor
        (𝟙 M : M ⟶ M).toHom.toBimoduleFunctor (𝟙 N : N ⟶ N).toHom.toBimoduleFunctor
        H.toHom.toBimoduleFunctor ∧
      H.toHom.toBimoduleFunctor.toFunctor.IsEquivalence := by
  obtain ⟨H, hH, he⟩ := c.toComposite.exists_hom_isEquivalence c'.toComposite
  exact ⟨⟨H, PrTensorLemmas.centering_comm_of_isInducedFunctor c c' (𝟙 M) (𝟙 N) H hH⟩, hH, he⟩

end Checks
