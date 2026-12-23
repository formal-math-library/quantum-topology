/-
Homomorphisms with the values of a model reach as many 1-cells as the model.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Free
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.BordismPresentation.Surfaces.Sentences

/-!
# From models to homomorphisms

Let `Z : M → N` be a homomorphism which has the values of a model `φ` on the words and sentences
of a model `κ` in `M`, every object of `M` being the value of a word.  If the values of sentences
under `φ` reach every 1-cell between values of words up to isomorphism, then `Z` is essentially
surjective on 1-morphisms between images of objects.

A model in the bordism bicategory which sends the generating object to the circle and the four
generating 1-morphisms to bordisms in the classes of the pair of pants, the reversed pair of
pants, the disc and the cap has this property.

## Main results

* `BordismPresentation.Surfaces.exists_iso_map`: the transport.
* `BordismPresentation.Surfaces.exists_model_sentence_iso`: the property for such models.
* `BordismPresentation.Surfaces.exists_iso_map_bordism`: the two combined.
-/

open CategoryTheory Bicategory BordismB

universe w₁ v₁ u₁ w₂ v₂ u₂ u

namespace BordismPresentation.Surfaces

section Transport

variable {P : SymmetricMonoidalPresentation.{u}} {M : SymMonBicat.{w₁, v₁, u₁}}
  {N : SymMonBicat.{w₂, v₂, u₂}}

/-- An isomorphism of 1-cells is carried along equalities of their sources and targets. -/
theorem nonempty_iso_of_heq {A A' B B' : N.carrier} (hA : A = A') (hB : B = B') {e g : A ⟶ B}
    {e' g' : A' ⟶ B'} (he : e ≍ e') (hg : g ≍ g') (h : Nonempty (e' ≅ g')) : Nonempty (e ≅ g) := by
  subst hA hB
  cases he
  cases hg
  exact h

/-- A homomorphism which has the values of a model `φ` on the words and sentences of a model `κ`
reaches every 1-cell between images of objects up to isomorphism, when the values of sentences
under `φ` do so between values of words and every object is the value of a word under `κ`. -/
theorem exists_iso_map (Z : SymmetricMonoidalHomomorphism M N) (κ : P.Model M) (φ : P.Model N)
    (hκ : Function.Surjective κ.word) (hword : ∀ a, Z.obj (κ.word a) = φ.word a)
    (hsent : ∀ {a b : FreeMonoidalCategory P.gen₀} (f : BinarySentence P.gen₁ a b),
      Z.map (κ.sentence f) ≍ φ.sentence f)
    (h : ∀ {a b : FreeMonoidalCategory P.gen₀} (g : φ.word a ⟶ φ.word b),
      ∃ f : BinarySentence P.gen₁ a b, Nonempty (φ.sentence f ≅ g))
    (x y : M.carrier) (g : Z.obj x ⟶ Z.obj y) : ∃ f : x ⟶ y, Nonempty (Z.map f ≅ g) := by
  obtain ⟨a, rfl⟩ := hκ x
  obtain ⟨b, rfl⟩ := hκ y
  have hcast : (Z.obj (κ.word a) ⟶ Z.obj (κ.word b)) = (φ.word a ⟶ φ.word b) := by
    rw [hword a, hword b]
  obtain ⟨f, hf⟩ := h (cast hcast g)
  exact ⟨κ.sentence f,
    nonempty_iso_of_heq (hword a) (hword b) (hsent f) (cast_heq hcast g).symm hf⟩

end Transport

/-- The values of sentences under a model in the bordism bicategory with standard values of the
generating 1-morphisms reach every surface between values of words, up to isomorphism. -/
theorem exists_model_sentence_iso
    (φ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))
    (hobj : φ.obj = fun _ => circle)
    (hpants : classOf (φ.hom .pants) ≍ Hom.mk pants)
    (hcopants : classOf (φ.hom .copants) ≍ Hom.mk copants)
    (hcup : classOf (φ.hom .cup) ≍ Hom.mk disc)
    (hcap : classOf (φ.hom .cap) ≍ Hom.mk cap)
    {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
    (g : φ.word a ⟶ φ.word b) :
    ∃ f : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b,
      Nonempty (φ.sentence f ≅ g) := by
  obtain ⟨obj, hom, hom₂, rel⟩ := φ
  subst hobj
  exact exists_sentence_iso hom (eq_of_heq hpants) (eq_of_heq hcopants) (eq_of_heq hcup)
    (eq_of_heq hcap) g

/-- A homomorphism from a symmetric monoidal bicategory, every object of which is the value of a
word under the model `κ`, to the bordism bicategory with standard values on the generators is
essentially surjective on 1-morphisms between images of objects. -/
theorem exists_iso_map_bordism {F : SymMonBicat.{0, 0, 0}}
    (Z : SymmetricMonoidalHomomorphism F (BordismBicat 1))
    (κ : anomalyFreeModularPresentation.{0}.Model F)
    (φ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))
    (hκ : Function.Surjective κ.word) (hword : ∀ a, Z.obj (κ.word a) = φ.word a)
    (hsent : ∀ {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
      (f : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b),
      Z.map (κ.sentence f) ≍ φ.sentence f)
    (hobj : φ.obj = fun _ => circle)
    (hpants : classOf (φ.hom .pants) ≍ Hom.mk pants)
    (hcopants : classOf (φ.hom .copants) ≍ Hom.mk copants)
    (hcup : classOf (φ.hom .cup) ≍ Hom.mk disc)
    (hcap : classOf (φ.hom .cap) ≍ Hom.mk cap)
    (x y : F.carrier) (g : Z.obj x ⟶ Z.obj y) : ∃ f : x ⟶ y, Nonempty (Z.map f ≅ g) :=
  exists_iso_map Z κ φ hκ hword hsent
    (fun g => exists_model_sentence_iso φ hobj hpants hcopants hcup hcap g) x y g

end BordismPresentation.Surfaces
