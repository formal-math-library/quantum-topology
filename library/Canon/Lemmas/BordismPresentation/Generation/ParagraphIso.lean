/-
Isomorphisms of values of sentences by values of paragraphs.
-/
import Canon.Lemmas.BordismPresentation.Generation.ParagraphValues

/-!
# Isomorphisms by values of paragraphs

Two binary sentences between the same words are paragraph-isomorphic, for given values of the
generators, when their values are isomorphic by a 2-cell which is, with its inverse, the value of
a paragraph.  This is an equivalence relation, respected by composition and tensor product, and
it contains the sources and targets of the structure symbols.

## Main definitions

* `BordismPresentation.Generation.IsParagraphIso`: both directions of an isomorphism are values
  of paragraphs.
* `BordismPresentation.Generation.ParagraphIsomorphic`: some isomorphism of the values is one.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace BordismPresentation.Generation

variable {N : SymMonBicat.{w, v, u₁}} {G₀ : Type u} {o : G₀ → N.carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g)}
  {a b c d a' b' : FreeMonoidalCategory G₀}

variable (N o m t) in
/-- Both directions of the isomorphism `e` between the values of the sentences `f` and `g` are
values of paragraphs. -/
def IsParagraphIso (f g : BinarySentence G₁ a b)
    (e : N.evalSentence o m f ≅ N.evalSentence o m g) : Prop :=
  IsParagraphValue N o m t f g e.hom ∧ IsParagraphValue N o m t g f e.inv

variable (N o m t) in
/-- The values of the sentences `f` and `g` are isomorphic by values of paragraphs. -/
def ParagraphIsomorphic (f g : BinarySentence G₁ a b) : Prop :=
  ∃ e, IsParagraphIso N o m t f g e

namespace IsParagraphIso

/-- The inverse of an isomorphism from paragraphs is one. -/
theorem symm {f g : BinarySentence G₁ a b} {e : N.evalSentence o m f ≅ N.evalSentence o m g}
    (he : IsParagraphIso N o m t f g e) : IsParagraphIso N o m t g f e.symm :=
  ⟨he.2, he.1⟩

/-- The identity isomorphism is one from paragraphs. -/
theorem refl (f : BinarySentence G₁ a b) :
    IsParagraphIso N o m t f f (Iso.refl (N.evalSentence o m f)) :=
  ⟨.id f, .id f⟩

/-- A composite of isomorphisms from paragraphs is one. -/
theorem trans {f g h : BinarySentence G₁ a b}
    {e : N.evalSentence o m f ≅ N.evalSentence o m g}
    {e' : N.evalSentence o m g ≅ N.evalSentence o m h}
    (he : IsParagraphIso N o m t f g e) (he' : IsParagraphIso N o m t g h e') :
    IsParagraphIso N o m t f h (e ≪≫ e') :=
  ⟨he.1.comp he'.1, he'.2.comp he.2⟩

/-- An isomorphism from paragraphs whiskered by a sentence applied first is one. -/
theorem whiskerLeft (h : BinarySentence G₁ a b) {f g : BinarySentence G₁ b c}
    {e : N.evalSentence o m f ≅ N.evalSentence o m g} (he : IsParagraphIso N o m t f g e) :
    IsParagraphIso N o m t (f.comp h) (g.comp h)
      (whiskerLeftIso (N.evalSentence o m h) e) :=
  ⟨he.1.whiskerLeft h, he.2.whiskerLeft h⟩

/-- An isomorphism from paragraphs whiskered by a sentence applied afterwards is one. -/
theorem whiskerRight {f g : BinarySentence G₁ a b}
    {e : N.evalSentence o m f ≅ N.evalSentence o m g} (he : IsParagraphIso N o m t f g e)
    (h : BinarySentence G₁ b c) :
    IsParagraphIso N o m t (h.comp f) (h.comp g)
      (whiskerRightIso e (N.evalSentence o m h)) :=
  ⟨he.1.whiskerRight h, he.2.whiskerRight h⟩

/-- A tensor product of isomorphisms from paragraphs is one. -/
theorem tensor {f g : BinarySentence G₁ a b} {f' g' : BinarySentence G₁ a' b'}
    {e : N.evalSentence o m f ≅ N.evalSentence o m g}
    {e' : N.evalSentence o m f' ≅ N.evalSentence o m g'}
    (he : IsParagraphIso N o m t f g e) (he' : IsParagraphIso N o m t f' g' e') :
    IsParagraphIso N o m t (f.tensor f') (g.tensor g') (N.monoidal.tensorHomIso e e') :=
  ⟨he.1.tensor he'.1, he.2.tensor he'.2⟩

/-- The value of a structure symbol is an isomorphism from paragraphs. -/
theorem symbol {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g) :
    IsParagraphIso N o m t f g (N.evalSymbol₂ o m x) :=
  ⟨.sym x, .symInv x⟩

/-- The associator of `N` at values of sentences is an isomorphism from paragraphs. -/
theorem associator (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    (h : BinarySentence G₁ c d) :
    IsParagraphIso N o m t (h.comp (g.comp f)) ((h.comp g).comp f)
      (α_ (N.evalSentence o m f) (N.evalSentence o m g) (N.evalSentence o m h)) :=
  (IsParagraphIso.symbol (.assocComp h g f)).symm

/-- The left unitor of `N` at the value of a sentence is an isomorphism from paragraphs. -/
theorem leftUnitor (f : BinarySentence G₁ a b) :
    IsParagraphIso N o m t (f.comp (.id a)) f (λ_ (N.evalSentence o m f)) :=
  IsParagraphIso.symbol (.rightUnitComp f)

/-- The right unitor of `N` at the value of a sentence is an isomorphism from paragraphs. -/
theorem rightUnitor (f : BinarySentence G₁ a b) :
    IsParagraphIso N o m t (BinarySentence.comp (.id b) f) f (ρ_ (N.evalSentence o m f)) :=
  IsParagraphIso.symbol (.leftUnitComp f)

/-- The tensorator at values of sentences is an isomorphism from paragraphs. -/
theorem tensorator (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    {a₁ b₁ c₁ : FreeMonoidalCategory G₀} (f' : BinarySentence G₁ a₁ b₁)
    (g' : BinarySentence G₁ b₁ c₁) :
    IsParagraphIso N o m t ((g.tensor g').comp (f.tensor f'))
      ((g.comp f).tensor (g'.comp f'))
      (CategoryTheory.Bicategory.tensorator N.monoidal.tensor (N.evalSentence o m f)
        (N.evalSentence o m g) (N.evalSentence o m f') (N.evalSentence o m g')) :=
  IsParagraphIso.symbol (.tensorator g g' f f')

/-- The unit comparison of the tensor product is an isomorphism from paragraphs. -/
theorem tensorIdIso (a b : FreeMonoidalCategory G₀) :
    IsParagraphIso N o m t ((BinarySentence.id a).tensor (.id b)) (.id (a.tensor b))
      (N.monoidal.tensorIdIso (N.evalWord o a) (N.evalWord o b)) :=
  (IsParagraphIso.symbol (.tensorUnit a b)).symm

end IsParagraphIso

namespace ParagraphIsomorphic

/-- A sentence is paragraph-isomorphic to itself. -/
theorem refl (f : BinarySentence G₁ a b) : ParagraphIsomorphic N o m t f f :=
  ⟨_, .refl f⟩

/-- Paragraph-isomorphism is symmetric. -/
theorem symm {f g : BinarySentence G₁ a b} (h : ParagraphIsomorphic N o m t f g) :
    ParagraphIsomorphic N o m t g f :=
  let ⟨_, he⟩ := h
  ⟨_, he.symm⟩

/-- Paragraph-isomorphism is transitive. -/
theorem trans {f g k : BinarySentence G₁ a b} (h : ParagraphIsomorphic N o m t f g)
    (h' : ParagraphIsomorphic N o m t g k) : ParagraphIsomorphic N o m t f k :=
  let ⟨_, he⟩ := h
  let ⟨_, he'⟩ := h'
  ⟨_, he.trans he'⟩

/-- Composition respects paragraph-isomorphism. -/
theorem comp {f f' : BinarySentence G₁ b c} {g g' : BinarySentence G₁ a b}
    (hf : ParagraphIsomorphic N o m t f f') (hg : ParagraphIsomorphic N o m t g g') :
    ParagraphIsomorphic N o m t (f.comp g) (f'.comp g') :=
  let ⟨_, he⟩ := hf
  let ⟨_, he'⟩ := hg
  ⟨_, (he'.whiskerRight f).trans (he.whiskerLeft g')⟩

/-- The tensor product respects paragraph-isomorphism. -/
theorem tensor {f f' : BinarySentence G₁ a b} {g g' : BinarySentence G₁ a' b'}
    (hf : ParagraphIsomorphic N o m t f f') (hg : ParagraphIsomorphic N o m t g g') :
    ParagraphIsomorphic N o m t (f.tensor g) (f'.tensor g') :=
  let ⟨_, he⟩ := hf
  let ⟨_, he'⟩ := hg
  ⟨_, he.tensor he'⟩

/-- The source and target of a structure symbol are paragraph-isomorphic. -/
theorem ofSymbol {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g) :
    ParagraphIsomorphic N o m t f g :=
  ⟨_, IsParagraphIso.symbol x⟩

/-- Composition of sentences is associative up to paragraphs. -/
theorem assoc (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    (h : BinarySentence G₁ c d) :
    ParagraphIsomorphic N o m t ((h.comp g).comp f) (h.comp (g.comp f)) :=
  .ofSymbol (.assocComp h g f)

/-- An identity sentence may be left out before a sentence. -/
theorem comp_id (f : BinarySentence G₁ a b) :
    ParagraphIsomorphic N o m t (f.comp (.id a)) f :=
  .ofSymbol (.rightUnitComp f)

/-- An identity sentence may be left out after a sentence. -/
theorem id_comp (f : BinarySentence G₁ a b) :
    ParagraphIsomorphic N o m t (BinarySentence.comp (.id b) f) f :=
  .ofSymbol (.leftUnitComp f)

/-- The tensor product of composites is the composite of the tensor products. -/
theorem tensor_comp (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    {a₁ b₁ c₁ : FreeMonoidalCategory G₀} (f' : BinarySentence G₁ a₁ b₁)
    (g' : BinarySentence G₁ b₁ c₁) :
    ParagraphIsomorphic N o m t ((g.comp f).tensor (g'.comp f'))
      ((g.tensor g').comp (f.tensor f')) :=
  (ParagraphIsomorphic.ofSymbol (.tensorator g g' f f')).symm

/-- The tensor product of identity sentences is an identity sentence. -/
theorem tensor_id (a b : FreeMonoidalCategory G₀) :
    ParagraphIsomorphic N o m t ((BinarySentence.id a).tensor (.id b)) (.id (a.tensor b)) :=
  (ParagraphIsomorphic.ofSymbol (.tensorUnit a b)).symm

end ParagraphIsomorphic

end BordismPresentation.Generation
