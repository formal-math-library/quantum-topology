import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Criterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FilteredExtensionExists
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv

/-!
# Uniqueness of Ind-completions

Two Ind-completions of an essentially small infinity-category are equivalent, compatibly with the
two maps out of it.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.10 and 5.3.5.11.

## Main results

* `InfinityCat.IsIndCompletion.exists_isEquivalence`
-/

universe w

open CategoryTheory SSet Simplicial Opposite CobordismGeneral.Localisation

namespace InfinityCat

/-- **Ind-completions are unique up to a compatible equivalence.** -/
theorem IsIndCompletion.exists_isEquivalence {C A A' J : SSet.{w + 1}} [∀ n, Small.{w} (J.obj n)]
    {φ : J ⟶ C} (hφ : IsEquivalence φ) {j : C ⟶ A} (hj : IsIndCompletion.{w} j) {j' : C ⟶ A'}
    (hj' : IsIndCompletion.{w} j') :
    ∃ E : A ⟶ A', IsEquivalence E ∧ SSet.NatEquiv (j ≫ E) j' := by
  obtain ⟨_, _, hA, hff, hcpt, hgen⟩ := id hj
  obtain ⟨_, _, hA', hff', hcpt', hgen'⟩ := id hj'
  obtain ⟨E, hE⟩ := hj.exists_isFilteredExtension hφ (fun K hK hf p => hA' K hK p hf) j'
  exact ⟨E, (isEquivalence_iff_of_isFilteredExtension (fun K hK hf p => hA K hK p hf)
      (isFullyFaithful_iff.2 hff) hcpt
    (fun P hP hcl => hgen P (fun a => hP _ ⟨a, rfl⟩) hcl) hE).2
      ⟨(isFullyFaithful_iff.2 hff'), hcpt', fun P hP hcl => hgen' P (fun a => hP _ ⟨a, rfl⟩) hcl⟩,
    natEquiv_of_areNaturallyEquivalent hE.2⟩

end InfinityCat
