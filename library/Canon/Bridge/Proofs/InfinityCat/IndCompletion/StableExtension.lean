import Canon.Bridge.Proofs.InfinityCat.IndCompletion.StableTarget
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.RightExactInclusion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SmallModel
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Stable.StablePushouts

/-!
# Extensions out of Ind-completions of essentially small stable infinity-categories

Every right exact functor from an essentially small stable infinity-category to a cocomplete
infinity-category with small fillers extends to a functor on an Ind-completion that preserves
small colimits.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.10 and 5.5.1.9.

## Main results

* `InfinityCat.IsIndCompletion.exists_preservesSmallColimits_extension`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CobordismGeneral.Localisation
open scoped Cardinal

namespace InfinityCat

variable {C A E : SSet.{w + 1}} {j : C ⟶ A} {J : SSet.{w + 1}} [∀ n, Small.{w} (J.obj n)]
  {φ : J ⟶ C}

/-- **Right exact functors extend to colimit-preserving ones.** -/
theorem IsIndCompletion.exists_preservesSmallColimits_extension [Quasicategory E]
    (hj : IsIndCompletion.{w} j) (hφ : IsEquivalence φ) (hC : IsStableCategory C)
    (hEc : SSet.IsCocomplete.{w} E) (hEf : HasSmallFillers.{w} E) {f : C ⟶ E}
    (hf : SSet.IsRightExact f) :
    ∃ F : A ⟶ E, SSet.PreservesSmallColimits.{w} F ∧ SSet.NatEquiv (j ≫ F) f := by
  obtain ⟨-, _, hA⟩ := hj.isStableCategory_isPresentable hφ hC
  have := hC.quasicategory
  obtain ⟨F, hFf, hjF⟩ := hj.exists_isFilteredExtension hφ (fun K hK _ p => hEc K hK p) f
  have hjx : SSet.IsRightExact j := hj.isRightExact fun N _ =>
    hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_isCocomplete hA.1) N
  have hrep : ∀ a : C _⦋0⦌, ∃ s ∈ Set.range (φ.app (op ⦋0⦌)),
      ∃ e : Edge (j.app _ s) (j.app _ a), IsInvertibleEdge e := fun a => by
    obtain ⟨x, ⟨i⟩⟩ := hφ.exists_vertexIso_app a
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso (a := φ.app _ x) (b := a) i
    exact ⟨_, ⟨x, rfl⟩, e.map j, he.map j⟩
  have hjF' : SSet.IsRightExact (j ≫ F) :=
    isRightExact_of_areNaturallyEquivalent (hasFiniteColimits_of_isCocomplete hEc) hf hjF.symm
  obtain ⟨_, _, -, hff, -, -⟩ := id hj
  refine ⟨F, (InfinityCat.preservesSmallColimits_iff F).2 fun K _ h x hh => ?_,
    natEquiv_of_areNaturallyEquivalent hjF⟩
  exact hh.map_of_overObjects (hj.exists_isStronglyFinal_overObjects
    (hasSmallFillers_of_locallySmall hA.2.1) hEf hFf _ hrep fun N _ p hp =>
      exists_isColimitCocone_values (hasFiniteColimits_of_stable hC) hff hjx _ hrep hjF' N p hp)

end InfinityCat
