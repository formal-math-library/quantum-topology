/-
The free bicategory on the anomaly-free modular presentation reaches every surface: proof.
-/
import Canon.BordismPresentation.Surfaces.Statements
import Canon.Lemmas.Bicategory.FreeSymmetric.Existence
import Canon.Lemmas.BordismPresentation.Generation.Standard.BuildModel
import Canon.Lemmas.BordismPresentation.Model.Proofs.Assembly
import Canon.Lemmas.BordismPresentation.Surfaces.Transport
import Canon.Lemmas.BordismPresentation.Universal.Carries

/-!
# Surfaces in the presentation of the bordism bicategory: proof

The data of the circle built from a pair of pants, a disc and their folds form an anomaly-free
modular object, so they are the values of a model in the bordism bicategory.  The homomorphism out
of a free bicategory given by this model is essentially surjective on surfaces between images of
objects, as every surface is glued from pairs of pants, discs, their reverses and mapping
cylinders.

## Main results

* `BordismPresentation.exists_homomorphism_locally_essentiallySurjective_proved`: the proof.
-/

open CategoryTheory Bicategory BordismB

namespace BordismPresentation

/-- **Every surface comes from the presentation**: proof of
`BordismPresentation.exists_homomorphism_locally_essentiallySurjective`.

Route: the free bicategory: `SymmetricMonoidalPresentation.exists_isFree`.
Route: the values of the generators and the relations of `O` for them:
`BordismPresentation.Model.exists_isCircleInput` and
`BordismPresentation.Model.BuildInput.IsCircleInput.isAnomalyFree_data`.
Route: the universal property of the free bicategory:
`BordismPresentation.Universal.exists_model_homomorphism_carriesTo`.
Route: generation of surfaces by Morse theory, the part on 1-morphisms of the presentation by
higher Cerf theory which the published proof cites: `BordismB.generated`, used through
`BordismPresentation.Surfaces.exists_model_sentence_iso`.
Route: departures: the relations are checked on the bordisms directly, in place of composing
with the 2-Morse presentation, and only 1-morphisms are treated. -/
theorem exists_homomorphism_locally_essentiallySurjective_proved :
    (∃ F : SymMonBicat.{0, 0, 0}, anomalyFreeModularPresentation.{0}.IsFree F) ∧
      ∀ F : SymMonBicat.{0, 0, 0}, anomalyFreeModularPresentation.{0}.IsFree F →
        ∃ Z : SymmetricMonoidalHomomorphism F (BordismBicat 1),
          ∀ (x y : F.carrier) (g : Z.obj x ⟶ Z.obj y),
            ∃ f : x ⟶ y, Nonempty (Z.map f ≅ g) := by
  refine ⟨anomalyFreeModularPresentation.{0}.exists_isFree, fun F hF => ?_⟩
  obtain ⟨I, hI⟩ := Model.exists_isCircleInput
  let φ := modelOfData I.data hI.isAnomalyFree_data
  obtain ⟨κ, Z, -, -, -, hZ⟩ := Universal.exists_model_homomorphism_carriesTo hF φ
  exact ⟨Z, hZ fun _ _ g => Surfaces.exists_model_sentence_iso φ rfl
    (heq_of_eq (Generation.classOf_mul hI)) (heq_of_eq (Generation.classOf_comul hI))
    (heq_of_eq (Generation.classOf_unit hI)) (heq_of_eq (Generation.classOf_counit hI)) g⟩

end BordismPresentation
