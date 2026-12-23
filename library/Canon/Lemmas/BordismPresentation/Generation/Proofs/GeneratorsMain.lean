/-
The step on generators from an input of the circle.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Final
import Canon.Lemmas.BordismPresentation.Generation.Proofs.BuiltModelMain
import Canon.Lemmas.BordismPresentation.Model.Proofs.StandardAssembly

/-!
# Generation from an input of the circle

The model of an input of the circle whose Frobeniusators are mapping cylinders is standard, and
out of every bicategory free on the presentation a homomorphism carrying the generators to it
reaches every object, surface and class of 3-bordisms.

## Main results

* `BordismPresentation.Generation.exists_standard_carriesTo_reaches`: this step.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Generation

/-- A standard model carried to by a homomorphism which reaches everything. -/
theorem exists_standard_carriesTo_reaches {I : BuildInput} (hI : I.IsCircleInput)
    (hA : I.data.IsAnomalyFree)
    {F : SymMonBicat.{0, 0, 0}} (hF : anomalyFreeModularPresentation.{0}.IsFree F) :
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
  have ⟨κ, Z, hκ, hZ, h⟩ := exists_carriesTo_reaches (φ := modelOfData.{1, 1, 1, 0} I.data hA) hF
    rfl (heq_of_eq (classOf_mul hI)) (heq_of_eq (classOf_comul hI)) (heq_of_eq (classOf_unit hI))
    (heq_of_eq (classOf_counit hI))
    fun f g x => exists_paragraph_eq_builtModel hI hA f g x
  ⟨κ, _, Z, hκ, hI.isStandardModel rfl, hZ.toCarriesTo, h⟩

end BordismPresentation.Generation
