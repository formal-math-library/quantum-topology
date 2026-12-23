import Canon.Lemmas.ComparisonTheorems.InjectiveReplacement
import Canon.Lemmas.SSet.MonoSequences
import Canon.Lemmas.TangleGeneral.Fibration.Trivial
import Mathlib.AlgebraicTopology.ModelCategory.Basic

/-!
# The Kan–Quillen model structure on simplicial sets

Simplicial sets form a model category whose weak equivalences are the weak homotopy equivalences;
its cofibrations are the injective maps, and it has the Kan fibrations.
-/

universe u

open CategoryTheory HomotopicalAlgebra MorphismProperty SSet.modelCategoryQuillen

namespace ComplementaryLemmas

/-- The weak homotopy equivalences of simplicial sets. -/
@[instance_reducible]
def kanQuillenWeakEquivalences : CategoryWithWeakEquivalences SSet.{u} :=
  ⟨fun _ _ f => HigherCat.IsWeakEquivalence f⟩

attribute [local instance] kanQuillenWeakEquivalences

theorem trivialFibrations_eq_rlp :
    trivialFibrations SSet.{u} = (monomorphisms SSet.{u}).rlp := by
  refine le_antisymm (fun X Y p hp => ?_) fun X Y p hp => ⟨?_, ?_⟩
  · have : Fibration p := ⟨hp.1⟩
    exact TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence hp.2
  · exact antitone_rlp J_le_monomorphisms _ hp
  · exact CobordismLow.isWeakEquivalence_of_rlp fun i _ => hp i ‹_›

theorem trivialCofibrations_eq_llp :
    trivialCofibrations SSet.{u} = (fibrations SSet.{u}).llp := by
  refine le_antisymm (fun X Y i hi => ?_) fun X Y i hi => ⟨?_, ?_⟩
  · have : Mono i := hi.1
    exact TangleGeneral.anodyneExtensions_of_isWeakEquivalence hi.2
  · exact ComparisonTheorems.InjectiveReplacement.mono_of_anodyneExtensions hi
  · exact HigherCat.IsWeakEquivalence.of_anodyneExtensions hi

/-- The Kan–Quillen model structure on simplicial sets. -/
@[instance_reducible]
noncomputable def kanQuillenModelCategory : ModelCategory SSet.{u} := by
  have : (weakEquivalences SSet.{u}).HasTwoOutOfThreeProperty :=
    { comp_mem := fun _ _ hf hg => HigherCat.IsWeakEquivalence.comp hf hg
      of_postcomp := fun _ _ hg h => HigherCat.IsWeakEquivalence.of_comp_right hg h
      of_precomp := fun _ _ hf h => HigherCat.IsWeakEquivalence.of_comp_left hf h }
  have : (trivialFibrations SSet.{u}).IsStableUnderRetracts := by
    rw [trivialFibrations_eq_rlp]
    infer_instance
  have : (trivialCofibrations SSet.{u}).IsStableUnderRetracts := by
    rw [trivialCofibrations_eq_llp]
    infer_instance
  have : HasFactorization (cofibrations SSet.{u}) (trivialFibrations SSet.{u}) := ⟨fun f => by
    obtain ⟨Z, i, p, hi, hp, h⟩ := SSet.exists_mono_comp_trivialFibration f
    exact ⟨{ Z := Z, i := i, p := p, hi := hi, hp := trivialFibrations_eq_rlp ▸ hp, fac := h }⟩⟩
  have : HasFactorization (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) := by
    rw [trivialCofibrations_eq_llp]
    exact inferInstanceAs (HasFactorization J.{u}.rlp.llp J.{u}.rlp)
  have : IsWeakFactorizationSystem (cofibrations SSet.{u}) (trivialFibrations SSet.{u}) :=
    .mk' _ _ fun i p hi hp => by
      rw [trivialFibrations_eq_rlp] at hp
      exact hp i hi
  have : IsWeakFactorizationSystem (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) :=
    .mk' _ _ fun i p hi hp => by
      rw [trivialCofibrations_eq_llp] at hi
      exact hi p hp
  exact ModelCategory.mk' SSet.{u}

end ComplementaryLemmas
