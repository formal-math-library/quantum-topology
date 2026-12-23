/-
A carried homomorphism to bordisms reaches everything when the paragraphs of the model do.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Carried
import Canon.Lemmas.BordismPresentation.Surfaces.Transport
import Canon.Lemmas.BordismPresentation.Surfaces.WordValues
import Canon.Lemmas.BordismPresentation.Universal.Carries

/-!
# Generation by a carried homomorphism

Let `Z : F → Bord` carry a generating model `κ`, every object of `F` being the value of a word,
to a model `φ` with the circle and the four elementary surfaces as values of the generators, all
2-cells between values of sentences under `φ` being values of paragraphs.  Then `Z` reaches
every closed 1-manifold up to equivalence, every surface up to isomorphism and every class of
3-bordisms.

## Main results

* `BordismPresentation.Generation.reaches_of_carriesTo`: the three properties.
* `BordismPresentation.Generation.exists_carriesTo_reaches`: such a homomorphism out of every
  free bicategory on the presentation.
-/

open CategoryTheory Bicategory BordismB

namespace BordismPresentation.Generation

variable {F : SymMonBicat.{0, 0, 0}} {Z : SymmetricMonoidalHomomorphism F (BordismBicat 1)}
  {κ : anomalyFreeModularPresentation.{0}.Model F}
  {φ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}

/-- A homomorphism which carries `κ` to a standard-valued model `φ` whose paragraphs give all
2-cells reaches all objects, 1-cells and 2-cells. -/
theorem reaches_of_carriesTo (hκ : κ.IsBiequivalence) (hword : Function.Surjective κ.word)
    (hZ : CarriesComposites Z κ φ) (hobj : φ.obj = fun _ => circle)
    (hpants : Surfaces.classOf (φ.hom .pants) ≍ Hom.mk pants)
    (hcopants : Surfaces.classOf (φ.hom .copants) ≍ Hom.mk copants)
    (hcup : Surfaces.classOf (φ.hom .cup) ≍ Hom.mk disc)
    (hcap : Surfaces.classOf (φ.hom .cap) ≍ Hom.mk cap)
    (hφ : ∀ {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
      (f g : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b)
      (x : φ.sentence f ⟶ φ.sentence g),
      ∃ p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g, φ.paragraph p = x) :
    (∀ c : (BordismBicat 1).carrier,
      ∃ x : F.carrier, Nonempty (Bicategory.Equivalence (Z.obj x) c)) ∧
    (∀ (x y : F.carrier) (g : Z.obj x ⟶ Z.obj y),
      ∃ f : x ⟶ y, Nonempty (Z.map f ≅ g)) ∧
    ∀ (x y : F.carrier) (f g : x ⟶ y) (c : Z.map f ⟶ Z.map g),
      ∃ a : f ⟶ g, Z.map₂ a = c := by
  refine ⟨fun c => ?_,
    Surfaces.exists_iso_map_bordism Z κ φ hword hZ.word hZ.sentence hobj hpants hcopants hcup hcap,
    exists_map₂_eq_of_carriesTo hκ hZ hφ⟩
  obtain ⟨w, hw⟩ := exists_nonempty_equivalence_evalWord (o := φ.obj) (congrFun hobj _) c
  exact ⟨κ.word w, by rw [hZ.word w]; exact hw⟩

/-- Out of every bicategory free on the presentation some homomorphism, carrying a generating
model to such a `φ`, reaches all objects, 1-cells and 2-cells. -/
theorem exists_carriesTo_reaches {F : SymMonBicat.{0, 0, 0}}
    (hF : anomalyFreeModularPresentation.{0}.IsFree F) (hobj : φ.obj = fun _ => circle)
    (hpants : Surfaces.classOf (φ.hom .pants) ≍ Hom.mk pants)
    (hcopants : Surfaces.classOf (φ.hom .copants) ≍ Hom.mk copants)
    (hcup : Surfaces.classOf (φ.hom .cup) ≍ Hom.mk disc)
    (hcap : Surfaces.classOf (φ.hom .cap) ≍ Hom.mk cap)
    (hφ : ∀ {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
      (f g : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b)
      (x : φ.sentence f ⟶ φ.sentence g),
      ∃ p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g, φ.paragraph p = x) :
    ∃ (κ : anomalyFreeModularPresentation.{0}.Model F)
      (Z : SymmetricMonoidalHomomorphism F (BordismBicat 1)),
      κ.IsBiequivalence ∧ CarriesComposites Z κ φ ∧
      (∀ c : (BordismBicat 1).carrier,
        ∃ x : F.carrier, Nonempty (Bicategory.Equivalence (Z.obj x) c)) ∧
      (∀ (x y : F.carrier) (g : Z.obj x ⟶ Z.obj y),
        ∃ f : x ⟶ y, Nonempty (Z.map f ≅ g)) ∧
      ∀ (x y : F.carrier) (f g : x ⟶ y) (c : Z.map f ⟶ Z.map g),
        ∃ a : f ⟶ g, Z.map₂ a = c :=
  have ⟨κ, Z, hκ, hZ, hword, _⟩ := Universal.exists_model_homomorphism_carriesTo hF φ
  ⟨κ, Z, hκ, hZ, reaches_of_carriesTo hκ hword.2 hZ hobj hpants hcopants hcup hcap hφ⟩

end BordismPresentation.Generation
