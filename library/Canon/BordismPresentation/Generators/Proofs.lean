/-
Proof that the presentation generates the bordism bicategory.
-/
import Canon.BordismPresentation.Generators.Statements
import Canon.Lemmas.Bicategory.FreeSymmetric.Existence
import Canon.Lemmas.BordismPresentation.Generation.Proofs.GeneratorsMain

/-!
# The presentation generates the bordism bicategory: proof

The model built from the pair of pants, the disc, their mapping cylinders and folds is standard
and anomaly-free.  The homomorphism out of a free bicategory which carries the generators to it
reaches every object and surface by the classification of surfaces, and every class of
3-bordisms by Morse theory and the twists which generate mapping class groups.
-/

open CategoryTheory Bicategory BordismB

-- the quiver of the homs of a bordism bicategory is that of its category structure, as stated
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

namespace BordismPresentation

/-- The presentation generates the bordism bicategory.

Route: the papers deduce the claim from their classification of bordisms, whose proof (by Cerf
theory) they quote.  Generation needs less and is proved directly.
* `Universal.exists_model_homomorphism_carriesTo`: the homomorphism out of a free bicategory.
* `Model.exists_isCircleInput`, `Model.BuildInput.IsCircleInput.isStandardModel`: the standard
  model.
* `Surfaces.exists_iso_map_bordism`, `exists_nonempty_equivalence_evalWord`: classification of
  1-manifolds and surfaces.
* `Generation.isParagraphValue_builtModel`: by bending and normal forms only closed surfaces
  occur; there Morse functions decompose a bordism into diffeomorphisms and handles, handles of
  one index and pattern agree up to diffeomorphisms, and time reversal turns index 2, 3 into 1, 0.
* `Generation.exists_handleCurves_circleInput`: the Dehn twists of a Humphries system are values
  of paragraphs, so all mapping classes are; twists about longitudes come from the belts of two
  neighbouring handles, in place of the composite A of the papers. -/
theorem exists_homomorphism_standard_generating_proved :
    (∃ F : SymMonBicat.{0, 0, 0}, anomalyFreeModularPresentation.{0}.IsFree F) ∧
      ∀ F : SymMonBicat.{0, 0, 0}, anomalyFreeModularPresentation.{0}.IsFree F →
        ∃ (κ : anomalyFreeModularPresentation.{0}.Model F)
          (φ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))
          (Z : SymmetricMonoidalHomomorphism F (BordismBicat 1)),
          κ.IsBiequivalence ∧ IsStandardModel φ ∧ CarriesTo Z κ φ ∧
          (∀ c : (BordismBicat 1).carrier,
            ∃ x : F.carrier, Nonempty (Bicategory.Equivalence (Z.obj x) c)) ∧
          (∀ (x y : F.carrier) (g : Z.obj x ⟶ Z.obj y),
            ∃ f : x ⟶ y, Nonempty (Z.map f ≅ g)) ∧
          ∀ (x y : F.carrier) (f g : x ⟶ y) (c : Z.map f ⟶ Z.map g),
            ∃ a : f ⟶ g, Z.map₂ a = c :=
  ⟨anomalyFreeModularPresentation.exists_isFree, fun _ hF =>
    have ⟨_, hI⟩ := Model.exists_isCircleInput
    Generation.exists_standard_carriesTo_reaches hI hI.isAnomalyFree_data hF⟩

end BordismPresentation
