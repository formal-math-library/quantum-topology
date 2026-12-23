import Canon.Lemmas.ComparisonTheorems.InjectiveReplacement
import Canon.Lemmas.ComparisonTheorems.LocalObject.LocalFibrant
import Canon.FurtherNotions.LocalObject.Statements

/-!
# Local fibrant objects by strict mapping spaces: proof
-/

universe u

open CategoryTheory Limits SimplicialPresheaf

namespace ComparisonTheorems.LocalObject

/-- For the injective model structure on the diagrams of simplicial sets over a small category:
every object is cofibrant and has a fibrant replacement, two replacements give naturally equivalent
homotopy function complexes, strict mapping spaces into a fibrant object are homotopy function
complexes, and `IsLocal S` picks out the `S`-local fibrant objects, which are the fibrant objects of
the localisation at `S`.

Route: Hirschhorn's homotopy function complexes need fibrant replacements; they are
`InjectiveReplacement.exists_injectiveFibrations`, by a cobar construction instead of the small
object argument. That derived mapping spaces preserve weak equivalences (Ken Brown's lemma and the
axiom SM7 for a simplicial model category) is `weakEquivalences_postcomp`; departing from this, a
weak equivalence of fibrant objects is inverted up to homotopy by invariance in the source,
`isWeakEquivalence_mappingSpacePrecomp_of_app`. Independence of the replacement is
`exists_comparison`, naturality is `precomp_postcomp`, and the two notions of local object are
compared by two out of three, `weakEquivalences_precomp_iff`. Barwick's theorem on the fibrant
objects of the localisation is `isLocal_iff_localFibrations`, proved by pushout-products for every
class `S`, without the existence of the localised model structure. -/
theorem isLocal_iff_isLocalObject_proved {J : Type u} [SmallCategory J] :
    (∀ A : J ⥤ SSet.{u}, injectiveCofibrations J (initial.to A)) ∧
    (∀ Z : J ⥤ SSet.{u}, Nonempty (FibrantReplacement Z) ∧
      ∀ R R' : FibrantReplacement Z,
        ∃ η : homotopyFunctionComplex R ⟶ homotopyFunctionComplex R',
          ∀ A, SSet.weakEquivalences (η.app A)) ∧
    (∀ Z : J ⥤ SSet.{u}, injectiveFibrations J (terminal.from Z) → ∀ R : FibrantReplacement Z,
      (∀ A, SSet.weakEquivalences (Export.mappingSpacePostcomp A R.map)) ∧
      ∀ ⦃A B : J ⥤ SSet.{u}⦄ (s : A ⟶ B),
        Export.mappingSpacePostcomp B R.map ≫ (homotopyFunctionComplex R).map s.op =
          mappingSpacePrecomp s Z ≫ Export.mappingSpacePostcomp A R.map) ∧
    ∀ (S : MorphismProperty (J ⥤ SSet.{u})) (Z : J ⥤ SSet.{u}),
      (IsLocal S Z ↔ injectiveFibrations J (terminal.from Z) ∧ IsLocalObject S Z) ∧
      (IsLocal S Z ↔ localFibrations S (terminal.from Z)) := by
  refine ⟨injectiveCofibrations_initial_to, fun Z ↦ ⟨?_, fun R R' ↦ ?_⟩, fun Z hZ R ↦
    ⟨fun A ↦ weakEquivalences_postcomp A R.weakEquivalence hZ R.fibrant,
      fun A B s ↦ (precomp_postcomp s R.map).symm⟩,
    fun S Z ↦ ⟨⟨fun hZ ↦ ⟨hZ.1, fun R A B s hs ↦ ?_⟩, fun ⟨hZ, h⟩ ↦ ⟨hZ, fun A B s hs ↦ ?_⟩⟩,
      isLocal_iff_localFibrations S Z⟩⟩
  · obtain ⟨R, q, -, hq, hR⟩ := InjectiveReplacement.exists_injectiveFibrations Z
    exact ⟨⟨R, q, hq, hR⟩⟩
  · obtain ⟨h, -, hh⟩ := exists_comparison R.weakEquivalence R'.weakEquivalence R.fibrant R'.fibrant
    exact ⟨{ app := fun A ↦ Export.mappingSpacePostcomp A.unop h
             naturality := fun _ _ s ↦ precomp_postcomp s.unop h }, fun A ↦ hh A.unop⟩
  · exact (weakEquivalences_precomp_iff
      (fun A ↦ weakEquivalences_postcomp A R.weakEquivalence hZ.1 R.fibrant) s).1 (hZ.2 s hs)
  · exact h ⟨Z, 𝟙 Z, fun j ↦ SSet.KanHomotopy.weakEquivalences_isIso _, hZ⟩ s hs

end ComparisonTheorems.LocalObject
