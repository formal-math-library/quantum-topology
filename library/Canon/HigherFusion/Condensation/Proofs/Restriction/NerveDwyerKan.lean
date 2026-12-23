import Canon.HigherFusion.Condensation.Proofs.Existence.NerveMap
import Canon.Lemmas.HigherCat.IdentityCompletion

/-!
# Dwyer–Kan equivalences of nerves

The map of nerves of an enriched functor which is surjective on objects and an equivalence on
morphisms is a Dwyer–Kan equivalence.

## Main results

* `HigherFusion.Condensation.isDwyerKanEquivalence_enrichedNerveMap`
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {C D : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]
  [EnrichedCategory (NUpleSimplicialSpace.{u} n) D]
  (F : EnrichedFunctor (NUpleSimplicialSpace.{u} n) C D)

/-- **An enriched functor surjective on objects which is an equivalence on morphisms gives a
Dwyer–Kan equivalence of nerves.** -/
theorem isDwyerKanEquivalence_enrichedNerveMap (hobj : Function.Surjective F.obj)
    (hC : ∀ (x y : C) k, SSet.KanComplex ((enrichedHom (n := n) x y).obj k))
    (hD : ∀ (x y : D) k, SSet.KanComplex ((enrichedHom (n := n) x y).obj k))
    (hF : ∀ (x y : C) k, IsWeakEquivalence ((F.map x y).app k)) :
    IsDwyerKanEquivalence (enrichedNerveMap F) :=
  ⟨fun z => by
    obtain ⟨d, rfl⟩ := exists_enrichedNerveObj_eq z
    obtain ⟨c, rfl⟩ := hobj d
    exact ⟨enrichedNerveObj c, (objMap_enrichedNerveMap F c).symm ▸ isEquivalentObj_self _ _⟩,
    isFullyFaithful_enrichedNerveMap F hC hD hF⟩

end HigherFusion.Condensation
