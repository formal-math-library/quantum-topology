/-
Coordinates of a free symmetric monoidal bicategory and corresponding 2-cells in a model.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.Existence

/-!
# Coordinates of a free symmetric monoidal bicategory

For a symmetric monoidal bicategory `F` free on a presentation `P`, a choice of coordinates
reads objects as binary words, 1-morphisms as binary sentences and 2-morphisms as classes of
paragraphs. A model `φ` of `P` in a symmetric monoidal bicategory of any size then gives each
cell of `F` a value.

* `BordismPresentation.Universal.paragraph_eq_of_forall`: paragraphs equal in all models in the
  universe of `P` are equal in models of every size, so that no small copy of the target is
  needed.
* `BordismPresentation.Universal.Coordinates`: the coordinates, which exist by
  `BordismPresentation.Universal.nonempty_coordinates`.
* `BordismPresentation.Universal.Coordinates.ObjLift`, `HomLift`: the word of an object and the
  sentence of a 1-morphism, both unique.
* `BordismPresentation.Universal.Coordinates.Corresponds`: a 2-cell of `F` and a 2-cell of the
  target are values of one paragraph, with the rules for all operations and symbols.
* `BordismPresentation.Universal.Coordinates.value`: the value of a 2-cell of `F`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Universal

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}}

/-- Paragraphs with equal values in every model in the universe of the presentation have equal
values in every model of any size: they have the same class in the syntactic free bicategory. -/
theorem paragraph_eq_of_forall (φ : P.Model N) {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} {p q : Paragraph P.gen₂ f g}
    (h : ∀ (M : SymMonBicat.{u, u, u}) (ψ : P.Model M), ψ.paragraph p = ψ.paragraph q) :
    φ.paragraph p = φ.paragraph q :=
  φ.eq_of_freeRel ((P.tautModel_paragraph_eq_iff _ _ p q).1 (h P.freeQuotient P.freeModel))

/-- If sentences are the 1-morphisms between values of words, a 1-morphism between objects with
given words is the value of a sentence between these words. -/
theorem exists_sentence {F : SymMonBicat.{u, u, u}} (o : P.gen₀ → F.carrier)
    (j : ∀ a : FreeMonoidalCategory P.gen₀, F.evalWord o a ⟶ F.evalWord o a)
    (m : ∀ {a b : FreeMonoidalCategory P.gen₀},
      P.gen₁ a b → (F.evalWord o a ⟶ F.evalWord o b))
    (h : ∀ a b : FreeMonoidalCategory P.gen₀,
      Function.Bijective fun f : BinarySentence P.gen₁ a b => F.evalSentenceWith o j m f)
    {x y : F.carrier} (lx : { a // F.evalWord o a = x }) (ly : { a // F.evalWord o a = y })
    (g : x ⟶ y) :
    ∃ f : BinarySentence P.gen₁ lx.1 ly.1, HEq (F.evalSentenceWith o j m f) g := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  exact (h a b).2 g |>.imp fun _ e => heq_of_eq e

/-- Coordinates of a bicategory free on `P`: values of the generators, and of the formal
inverses of identity symbols, under which words, sentences and classes of paragraphs are the
objects, 1-morphisms and 2-morphisms. -/
structure Coordinates (P : SymmetricMonoidalPresentation.{u}) (F : SymMonBicat.{u, u, u}) where
  /-- The values of the generating objects. -/
  obj : P.gen₀ → F.carrier
  /-- The values of the formal inverses of the identity symbols. -/
  idInv : ∀ a : FreeMonoidalCategory P.gen₀, F.evalWord obj a ⟶ F.evalWord obj a
  /-- The units of the formal inverses of the identity symbols. -/
  idInvIso : ∀ a : FreeMonoidalCategory P.gen₀, 𝟙 (F.evalWord obj a) ≅ idInv a
  /-- The values of the generating 1-morphisms. -/
  hom : ∀ {a b : FreeMonoidalCategory P.gen₀},
    P.gen₁ a b → (F.evalWord obj a ⟶ F.evalWord obj b)
  /-- The values of the generating 2-morphisms. -/
  hom₂ : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}, P.gen₂ f g →
    (F.evalSentenceWith obj idInv hom f ⟶ F.evalSentenceWith obj idInv hom g)
  /-- The objects are the words. -/
  word_bijective : Function.Bijective (F.evalWord obj)
  /-- The 1-morphisms are the sentences. -/
  sentence_bijective : ∀ a b : FreeMonoidalCategory P.gen₀,
    Function.Bijective fun f : BinarySentence P.gen₁ a b => F.evalSentenceWith obj idInv hom f
  /-- Every 2-morphism is the value of a paragraph. -/
  paragraph_surjective : ∀ {a b : FreeMonoidalCategory P.gen₀}
    (f g : BinarySentence P.gen₁ a b),
    Function.Surjective fun p : Paragraph P.gen₂ f g =>
      F.evalParagraphWith obj idInv idInvIso hom hom₂ p
  /-- The word that denotes an object. -/
  wordLift : ∀ x : F.carrier, { a : FreeMonoidalCategory P.gen₀ // F.evalWord obj a = x }
  /-- The sentence that denotes a 1-morphism. -/
  sentenceLift : ∀ {x y : F.carrier} (g : x ⟶ y),
    { f : BinarySentence P.gen₁ (wordLift x).1 (wordLift y).1 //
      HEq (F.evalSentenceWith obj idInv hom f) g }
  /-- Paragraphs with equal values are equal in every model. -/
  paragraph_eq : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p q : Paragraph P.gen₂ f g),
    F.evalParagraphWith obj idInv idInvIso hom hom₂ p =
      F.evalParagraphWith obj idInv idInvIso hom hom₂ q →
    ∀ (M : SymMonBicat.{u, u, u}) (ψ : P.Model M), ψ.paragraph p = ψ.paragraph q

/-- A bicategory free on `P` has coordinates. -/
theorem nonempty_coordinates {F : SymMonBicat.{u, u, u}} (h : P.IsFree F) :
    Nonempty (Coordinates P F) := by
  obtain ⟨o, j, θ, m, t, h₀, h₁, h₂, h₃⟩ := h.exists_values
  let L := fun x => Classical.indefiniteDescription _ (h₀.2 x)
  exact ⟨⟨o, j, θ, m, t, h₀, h₁, h₂, L, fun g => Classical.indefiniteDescription _
    (exists_sentence o j m h₁ (L _) (L _) g), fun p q => (h₃ p q).1⟩⟩

namespace Coordinates

variable {F : SymMonBicat.{u, u, u}} (c : Coordinates P F)

/-- The object of `F` that a word denotes. -/
abbrev word (a : FreeMonoidalCategory P.gen₀) : F.carrier :=
  F.evalWord c.obj a

/-- The 1-morphism of `F` that a sentence denotes. -/
abbrev sentence {a b : FreeMonoidalCategory P.gen₀} (f : BinarySentence P.gen₁ a b) :
    c.word a ⟶ c.word b :=
  F.evalSentenceWith c.obj c.idInv c.hom f

/-- The 2-morphism of `F` that a paragraph denotes. -/
abbrev paragraph {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p : Paragraph P.gen₂ f g) : c.sentence f ⟶ c.sentence g :=
  F.evalParagraphWith c.obj c.idInv c.idInvIso c.hom c.hom₂ p

/-- The words that denote an object. -/
abbrev ObjLift (x : F.carrier) : Type u :=
  { a : FreeMonoidalCategory P.gen₀ // c.word a = x }

/-- An object is denoted by one word only. -/
instance (x : F.carrier) : Subsingleton (c.ObjLift x) :=
  ⟨fun l l' => Subtype.ext (c.word_bijective.1 (l.2.trans l'.2.symm))⟩

/-- The word that denotes an object. -/
def objLift (x : F.carrier) : c.ObjLift x :=
  c.wordLift x

/-- The lift of the object denoted by a word is that word. -/
theorem objLift_word (a : FreeMonoidalCategory P.gen₀) : c.objLift (c.word a) = ⟨a, rfl⟩ :=
  Subsingleton.elim _ _

/-- The sentences between the words of two objects that denote a given 1-morphism. -/
def HomLift {x y : F.carrier} (lx : c.ObjLift x) (ly : c.ObjLift y) (g : x ⟶ y) : Type u :=
  { f : BinarySentence P.gen₁ lx.1 ly.1 // HEq (c.sentence f) g }

/-- A 1-morphism is denoted by one sentence only. -/
instance {x y : F.carrier} (lx : c.ObjLift x) (ly : c.ObjLift y) (g : x ⟶ y) :
    Subsingleton (c.HomLift lx ly g) := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  exact ⟨fun l l' => Subtype.ext ((c.sentence_bijective a b).1
    (eq_of_heq (l.2.trans l'.2.symm)))⟩

/-- The sentence that denotes a 1-morphism, between any words of its ends. -/
def homLift {x y : F.carrier} (lx : c.ObjLift x) (ly : c.ObjLift y) (g : x ⟶ y) :
    c.HomLift lx ly g := by
  obtain rfl : c.wordLift x = lx := Subsingleton.elim _ _
  obtain rfl : c.wordLift y = ly := Subsingleton.elim _ _
  exact c.sentenceLift g

variable (φ : P.Model N)

/-- A 2-cell `η` of `F` and a 2-cell `ν` of the target of a model *correspond* if they are the
values of one paragraph. -/
def Corresponds {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (η : c.sentence f ⟶ c.sentence g) (ν : φ.sentence f ⟶ φ.sentence g) : Prop :=
  ∃ p : Paragraph P.gen₂ f g, c.paragraph p = η ∧ φ.paragraph p = ν

/-- Invertible 2-cells correspond if they and their inverses do. -/
def CorrespondsIso {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (η : c.sentence f ≅ c.sentence g) (ν : φ.sentence f ≅ φ.sentence g) : Prop :=
  c.Corresponds φ η.hom ν.hom ∧ c.Corresponds φ η.inv ν.inv

section Value

variable {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}

/-- The value under a model of a 2-cell of `F`. -/
def value (η : c.sentence f ⟶ c.sentence g) : φ.sentence f ⟶ φ.sentence g :=
  φ.paragraph (c.paragraph_surjective f g η).choose

/-- A 2-cell corresponds to its value. -/
theorem corresponds_value (η : c.sentence f ⟶ c.sentence g) :
    c.Corresponds φ η (c.value φ η) :=
  ⟨_, (c.paragraph_surjective f g η).choose_spec, rfl⟩

variable {c φ}

/-- A 2-cell of `F` corresponds to one 2-cell of the target only. -/
theorem Corresponds.unique {η : c.sentence f ⟶ c.sentence g}
    {ν ν' : φ.sentence f ⟶ φ.sentence g} (h : c.Corresponds φ η ν)
    (h' : c.Corresponds φ η ν') : ν = ν' := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, rfl⟩ := h'
  exact paragraph_eq_of_forall φ fun M ψ => c.paragraph_eq p q (hp.trans hq.symm) M ψ

/-- The value of a 2-cell is any 2-cell that corresponds to it. -/
theorem Corresponds.value_eq {η : c.sentence f ⟶ c.sentence g}
    {ν : φ.sentence f ⟶ φ.sentence g} (h : c.Corresponds φ η ν) : c.value φ η = ν :=
  (c.corresponds_value φ η).unique h

variable (c φ)

/-- The value of the class of a paragraph is the value of the paragraph. -/
theorem value_paragraph (p : Paragraph P.gen₂ f g) :
    c.value φ (c.paragraph p) = φ.paragraph p :=
  Corresponds.value_eq ⟨p, rfl, rfl⟩

/-- The values of a symbol of Table 2.5 correspond. -/
theorem correspondsIso_sym (x : BinaryWord₂.Symbol P.gen₁ f g) :
    c.CorrespondsIso φ (F.evalSymbol₂With c.obj c.idInv c.idInvIso c.hom x)
      (N.evalSymbol₂ φ.obj φ.hom x) :=
  ⟨⟨.single (.word (.sym x)), rfl, rfl⟩, ⟨.single (.word (.symInv x)), rfl, rfl⟩⟩

/-- Identities correspond. -/
theorem corresponds_id (f : BinarySentence P.gen₁ a b) :
    c.Corresponds φ (𝟙 (c.sentence f)) (𝟙 (φ.sentence f)) :=
  ⟨.single (.word (.sym (.id f))), rfl, rfl⟩

/-- Identity isomorphisms correspond. -/
theorem correspondsIso_refl (f : BinarySentence P.gen₁ a b) :
    c.CorrespondsIso φ (Iso.refl (c.sentence f)) (Iso.refl (φ.sentence f)) :=
  ⟨c.corresponds_id φ f, c.corresponds_id φ f⟩

end Value

section Operations

variable {c φ} {a b d a' b' : FreeMonoidalCategory P.gen₀}

/-- Vertical composites of corresponding cells correspond. -/
theorem Corresponds.comp {f g h : BinarySentence P.gen₁ a b} {η : c.sentence f ⟶ c.sentence g}
    {θ : c.sentence g ⟶ c.sentence h} {ν : φ.sentence f ⟶ φ.sentence g}
    {μ : φ.sentence g ⟶ φ.sentence h} (hη : c.Corresponds φ η ν) (hθ : c.Corresponds φ θ μ) :
    c.Corresponds φ (η ≫ θ) (ν ≫ μ) := by
  obtain ⟨p, rfl, rfl⟩ := hη
  obtain ⟨q, rfl, rfl⟩ := hθ
  exact ⟨q.append p, F.evalParagraphWith_append c.obj c.idInv c.idInvIso c.hom c.hom₂ q p,
    N.evalParagraph_append φ.obj φ.hom φ.hom₂ q p⟩

/-- Correspondence passes along equalities of 2-cells. -/
theorem Corresponds.congr {f g : BinarySentence P.gen₁ a b}
    {η η' : c.sentence f ⟶ c.sentence g} {ν ν' : φ.sentence f ⟶ φ.sentence g}
    (h : c.Corresponds φ η ν) (e : η = η') (e' : ν = ν') : c.Corresponds φ η' ν' :=
  e ▸ e' ▸ h

/-- Horizontal composites of corresponding cells correspond. -/
theorem Corresponds.hcomp {f g : BinarySentence P.gen₁ a b} {f' g' : BinarySentence P.gen₁ b d}
    {η : c.sentence f ⟶ c.sentence g} {θ : c.sentence f' ⟶ c.sentence g'}
    {ν : φ.sentence f ⟶ φ.sentence g} {μ : φ.sentence f' ⟶ φ.sentence g'}
    (hη : c.Corresponds φ η ν) (hθ : c.Corresponds φ θ μ) :
    c.Corresponds φ (f := f'.comp f) (g := g'.comp g)
      (η ▷ c.sentence f' ≫ c.sentence g ◁ θ) (ν ▷ φ.sentence f' ≫ φ.sentence g ◁ μ) := by
  obtain ⟨p, rfl, rfl⟩ := hη
  obtain ⟨q, rfl, rfl⟩ := hθ
  exact ⟨.single (.hcomp q p), rfl, rfl⟩

/-- Whiskering on the left keeps correspondence. -/
theorem Corresponds.whiskerLeft (f : BinarySentence P.gen₁ a b)
    {g h : BinarySentence P.gen₁ b d} {η : c.sentence g ⟶ c.sentence h}
    {ν : φ.sentence g ⟶ φ.sentence h} (hη : c.Corresponds φ η ν) :
    c.Corresponds φ (f := g.comp f) (g := h.comp f)
      (c.sentence f ◁ η) (φ.sentence f ◁ ν) :=
  ((c.corresponds_id φ f).hcomp hη).congr
    ((congrArg (· ≫ c.sentence f ◁ η) (id_whiskerRight _ _)).trans (Category.id_comp _))
    ((congrArg (· ≫ φ.sentence f ◁ ν) (id_whiskerRight _ _)).trans (Category.id_comp _))

/-- Whiskering on the right keeps correspondence. -/
theorem Corresponds.whiskerRight {f g : BinarySentence P.gen₁ a b}
    {η : c.sentence f ⟶ c.sentence g} {ν : φ.sentence f ⟶ φ.sentence g}
    (hη : c.Corresponds φ η ν) (h : BinarySentence P.gen₁ b d) :
    c.Corresponds φ (f := h.comp f) (g := h.comp g)
      (η ▷ c.sentence h) (ν ▷ φ.sentence h) :=
  (hη.hcomp (c.corresponds_id φ h)).congr
    ((congrArg (η ▷ c.sentence h ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _))
    ((congrArg (ν ▷ φ.sentence h ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _))

/-- Tensor products of corresponding cells correspond. -/
theorem Corresponds.tensor {f g : BinarySentence P.gen₁ a b}
    {f' g' : BinarySentence P.gen₁ a' b'} {η : c.sentence f ⟶ c.sentence g}
    {θ : c.sentence f' ⟶ c.sentence g'} {ν : φ.sentence f ⟶ φ.sentence g}
    {μ : φ.sentence f' ⟶ φ.sentence g'}
    (hη : c.Corresponds φ η ν) (hθ : c.Corresponds φ θ μ) :
    c.Corresponds φ (f := f.tensor f') (g := g.tensor g')
      (tensorMap₂ F.monoidal.tensor η θ) (tensorMap₂ N.monoidal.tensor ν μ) := by
  obtain ⟨p, rfl, rfl⟩ := hη
  obtain ⟨q, rfl, rfl⟩ := hθ
  exact ⟨.single (.tensor p q), rfl, rfl⟩

/-- The inverses of corresponding isomorphisms correspond. -/
theorem CorrespondsIso.symm {f g : BinarySentence P.gen₁ a b}
    {η : c.sentence f ≅ c.sentence g} {ν : φ.sentence f ≅ φ.sentence g}
    (h : c.CorrespondsIso φ η ν) : c.CorrespondsIso φ η.symm ν.symm :=
  ⟨h.2, h.1⟩

/-- Composites of corresponding isomorphisms correspond. -/
theorem CorrespondsIso.trans {f g h : BinarySentence P.gen₁ a b}
    {η : c.sentence f ≅ c.sentence g} {θ : c.sentence g ≅ c.sentence h}
    {ν : φ.sentence f ≅ φ.sentence g} {μ : φ.sentence g ≅ φ.sentence h}
    (hη : c.CorrespondsIso φ η ν) (hθ : c.CorrespondsIso φ θ μ) :
    c.CorrespondsIso φ (η ≪≫ θ) (ν ≪≫ μ) :=
  ⟨hη.1.comp hθ.1, hθ.2.comp hη.2⟩

/-- Whiskering an isomorphism on the left keeps correspondence. -/
theorem CorrespondsIso.whiskerLeft (f : BinarySentence P.gen₁ a b)
    {g h : BinarySentence P.gen₁ b d} {η : c.sentence g ≅ c.sentence h}
    {ν : φ.sentence g ≅ φ.sentence h} (hη : c.CorrespondsIso φ η ν) :
    c.CorrespondsIso φ (f := g.comp f) (g := h.comp f)
      (whiskerLeftIso (c.sentence f) η) (whiskerLeftIso (φ.sentence f) ν) :=
  ⟨hη.1.whiskerLeft f, hη.2.whiskerLeft f⟩

/-- Whiskering an isomorphism on the right keeps correspondence. -/
theorem CorrespondsIso.whiskerRight {f g : BinarySentence P.gen₁ a b}
    {η : c.sentence f ≅ c.sentence g} {ν : φ.sentence f ≅ φ.sentence g}
    (hη : c.CorrespondsIso φ η ν) (h : BinarySentence P.gen₁ b d) :
    c.CorrespondsIso φ (f := h.comp f) (g := h.comp g)
      (whiskerRightIso η (c.sentence h)) (whiskerRightIso ν (φ.sentence h)) :=
  ⟨hη.1.whiskerRight h, hη.2.whiskerRight h⟩

/-- Tensor products of corresponding isomorphisms correspond. -/
theorem CorrespondsIso.tensor {f g : BinarySentence P.gen₁ a b}
    {f' g' : BinarySentence P.gen₁ a' b'} {η : c.sentence f ≅ c.sentence g}
    {θ : c.sentence f' ≅ c.sentence g'} {ν : φ.sentence f ≅ φ.sentence g}
    {μ : φ.sentence f' ≅ φ.sentence g'}
    (hη : c.CorrespondsIso φ η ν) (hθ : c.CorrespondsIso φ θ μ) :
    c.CorrespondsIso φ (f := f.tensor f') (g := g.tensor g')
      (F.monoidal.tensorHomIso η θ) (N.monoidal.tensorHomIso ν μ) :=
  ⟨hη.1.tensor hθ.1, hη.2.tensor hθ.2⟩

end Operations

end Coordinates

end BordismPresentation.Universal
