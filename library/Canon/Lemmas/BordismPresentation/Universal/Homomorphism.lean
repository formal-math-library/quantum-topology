/-
The symmetric monoidal homomorphism out of a free bicategory given by a model.
-/
import Canon.Lemmas.BordismPresentation.Universal.CellNaturality
import Canon.Lemmas.BordismPresentation.Universal.MonoidalAxioms
import Canon.Lemmas.BordismPresentation.Universal.BraidedAxioms

/-!
# The homomorphism out of a free bicategory given by a model

A model `φ` of a presentation `P` in a symmetric monoidal bicategory `N` of any size gives a
symmetric monoidal homomorphism from a bicategory free on `P` to `N`, which takes the values of
words, sentences and paragraphs to their values under `φ`.

* `BordismPresentation.Universal.Coordinates.homomorphism`: the homomorphism, for coordinates of
  the free bicategory, with its values `homomorphism_obj_word`, `homomorphism_map_sentence`,
  `homomorphism_map₂_paragraph`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Universal

namespace Coordinates

variable {P : SymmetricMonoidalPresentation.{u}} {F : SymMonBicat.{u, u, u}}
  (c : Coordinates P F) {N : SymMonBicat.{w, v, u₁}} (φ : P.Model N)

/-- The symmetric monoidal homomorphism from a free bicategory given by a model. -/
def homomorphism : SymmetricMonoidalHomomorphism F N where
  toPseudofunctor := c.pseudofunctor φ
  χ := c.tensorComparison φ
  ι := c.unitComparison φ
  ω := c.omegaCell φ
  ω_naturality := c.omega_naturality φ
  γ := c.gammaCell φ
  γ_naturality := c.gamma_naturality φ
  δ := c.deltaCell φ
  δ_naturality := c.delta_naturality φ
  u := c.braidCell φ
  u_naturality := c.u_naturality φ
  hta1 := c.hta1 φ
  hta2 := c.hta2 φ
  bha1 := c.bha1 φ
  bha2 := c.bha2 φ
  sha1 := c.sha1 φ

/-- The homomorphism takes the object of a word to the value of the word. -/
theorem homomorphism_obj_word (a : FreeMonoidalCategory P.gen₀) :
    (c.homomorphism φ).obj (c.word a) = φ.word a :=
  c.pseudofunctor_obj_word φ a

/-- The homomorphism takes the 1-morphism of a sentence to the value of the sentence. -/
theorem homomorphism_map_sentence {a b : FreeMonoidalCategory P.gen₀}
    (f : BinarySentence P.gen₁ a b) :
    HEq ((c.homomorphism φ).map (c.sentence f)) (φ.sentence f) :=
  c.pseudofunctor_map_sentence φ f

/-- The homomorphism takes the 2-morphism of a paragraph to the value of the paragraph. -/
theorem homomorphism_map₂_paragraph {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (p : Paragraph P.gen₂ f g) :
    HEq ((c.homomorphism φ).map₂ (c.paragraph p)) (φ.paragraph p) := by
  change HEq (c.liftValue φ
    (c.homLift (c.objLift (c.word a)) (c.objLift (c.word b)) (c.sentence f))
    (c.homLift (c.objLift (c.word a)) (c.objLift (c.word b)) (c.sentence g)) (c.paragraph p)) _
  iterate 2
    generalize c.objLift (c.word _) = l
    obtain rfl : l = ⟨_, rfl⟩ := Subsingleton.elim _ _
  iterate 2
    generalize c.homLift _ _ (c.sentence _) = l
    obtain rfl : l = ⟨_, HEq.rfl⟩ := Subsingleton.elim _ _
  exact heq_of_eq (c.value_paragraph φ p)

/-- If every 1-morphism between values of words is isomorphic to the value of a sentence, the
homomorphism is essentially surjective on 1-morphisms between images of objects. -/
theorem homomorphism_exists_map_iso
    (hS : ∀ (a b : FreeMonoidalCategory P.gen₀) (g : φ.word a ⟶ φ.word b),
      ∃ f : BinarySentence P.gen₁ a b, Nonempty (φ.sentence f ≅ g))
    (x y : F.carrier) (g : (c.homomorphism φ).obj x ⟶ (c.homomorphism φ).obj y) :
    ∃ f : x ⟶ y, Nonempty ((c.homomorphism φ).map f ≅ g) := by
  obtain ⟨r, hr⟩ := hS (c.objLift x).1 (c.objLift y).1 g
  have key : ∀ (lx : c.ObjLift x) (ly : c.ObjLift y) (s : BinarySentence P.gen₁ lx.1 ly.1),
      ∃ f : x ⟶ y, ∀ l : c.HomLift lx ly f, l.1 = s := by
    rintro ⟨a, rfl⟩ ⟨b, rfl⟩ s
    exact ⟨c.sentence s, fun l =>
      congrArg Subtype.val (Subsingleton.elim l ⟨s, HEq.rfl⟩)⟩
  obtain ⟨f, hf⟩ := key (c.objLift x) (c.objLift y) r
  refine ⟨f, ?_⟩
  change Nonempty (φ.sentence (c.homLift (c.objLift x) (c.objLift y) f).1 ≅ g)
  rwa [hf]

end Coordinates

end BordismPresentation.Universal
