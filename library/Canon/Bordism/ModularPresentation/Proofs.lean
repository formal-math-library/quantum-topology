/-
The bordism bicategory is presented by the anomaly-free modular presentation: proof.
-/
import Canon.Bordism.ModularPresentation.Statements
import Canon.Lemmas.Bicategory.FreeSymmetric.Existence
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Biequivalence

/-!
# The presentation of the oriented bordism bicategory: proof

The values of the generators built from the circle, a pair of pants, a disc and their folds form
an anomaly-free modular object.  Their model reaches all closed 1-manifolds, all surfaces and all
classes of 3-bordisms, and paragraphs with one value in it have one value in every model of the
presentation, so it satisfies the biequivalence criterion.

## Main results

* `BordismB.BordismBicat.exists_equivalence_free_anomalyFreeModularPresentation_proved`: the
  proof.
-/

open CategoryTheory Bicategory

namespace BordismB

namespace BordismBicat

/-- **The oriented bordism bicategory is presented by `O`**: proof of
`BordismB.BordismBicat.exists_equivalence_free_anomalyFreeModularPresentation`.

Route: the free bicategory:
`CategoryTheory.Bicategory.SymmetricMonoidalPresentation.exists_isFree`.
Route: the relations of `O` for the bordism values of the generators:
`BordismPresentation.Model.exists_isCircleInput` and
`BordismPresentation.Model.BuildInput.IsCircleInput.isAnomalyFree_data`.
Route: the presentation of bordisms by higher Cerf theory which the published proof cites, in its
part on generation: `BordismPresentation.Surfaces.exists_model_sentence_iso` for surfaces and
`BordismPresentation.Generation.exists_paragraph_eq_builtModel` for classes of 3-bordisms.
Route: the same presentation in its part on relations, with the simplification of its relations
to those of `O`: `BordismPresentation.paragraph_eq_of_isCircleInput`, by bending to closed
paragraphs, normal forms, and `BordismPresentation.Surgery.Rules.exists_isExtension`.
Route: the biequivalence criterion: `BordismPresentation.isBiequivalence_modelOfData` and
`BordismPresentation.Universal.exists_isEquivalence_of_isFree`.
Route: departures: the 2-Morse presentation is not formed; generation comes from Morse functions,
and the relations are checked on closed surfaces through mapping class groups and rules of
surgery.  The second hexagon of `O`, which the source calls redundant, is used. -/
theorem exists_equivalence_free_anomalyFreeModularPresentation_proved :
    (∃ F : SymMonBicat.{0, 0, 0}, anomalyFreeModularPresentation.{0}.IsFree F) ∧
      ∀ F : SymMonBicat.{0, 0, 0}, anomalyFreeModularPresentation.{0}.IsFree F →
        ∃ H : SymmetricMonoidalHomomorphism F (BordismBicat 1), H.IsEquivalence :=
  ⟨anomalyFreeModularPresentation.{0}.exists_isFree, fun _ hF =>
    BordismPresentation.exists_isEquivalence_bordismBicat_of_isFree hF⟩

end BordismBicat

end BordismB
