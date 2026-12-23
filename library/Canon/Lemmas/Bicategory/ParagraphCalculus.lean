/-
Writing paragraphs of a symmetric monoidal computad step by step, with coherence paragraphs
found by instance search, and computing their values.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Paragraph
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid

/-!
# A calculus of paragraphs

An equation between 2-cells of a symmetric monoidal bicategory `N` becomes a relation of a
presentation once its two sides are written as paragraphs.  This file makes the transcription
mechanical: a composite of 2-cells `η₁ ⊗≫ η₂ ⊗≫ η₃` is transcribed step by step, and the
associativity and unit paragraphs needed between two steps are found by instance search, as
they are for 2-cells by `⊗≫`.

Sentences compose as in `BinarySentence.comp`: the sentence `g.comp f` is `f` followed by `g`,
and its value is `f ≫ g` for the values of `f` and `g`.

## Main definitions

* `ParagraphCalculus.seq p q`: the concatenation of two paragraphs, first `p`.
* `ParagraphCalculus.Coh G₂ f g`: a chosen paragraph from `f` to `g` made of associativity and
  unit symbols; `ParagraphCalculus.cohSeq p q`: the concatenation of `p`, the chosen paragraph
  and `q`.
* `ParagraphCalculus.tensorCompLeftHom`, `ParagraphCalculus.tensorCompRightHom`,
  `ParagraphCalculus.leftTensorUnit`, `ParagraphCalculus.tensorRight₂₃`,
  `ParagraphCalculus.tensorInterchange₂` and their variants: the paragraphs of the structure
  cells of the tensor product which occur in the equations of a pseudomonoid.

## Main statements

* `ParagraphCalculus.evalParagraph_seq`, `ParagraphCalculus.evalParagraph_whiskerLeft`,
  `ParagraphCalculus.evalParagraph_whiskerRight`: the value of a paragraph built with these
  operations is built from the values of its parts with the operations of `N`.
* `ParagraphCalculus.evalParagraph_leftZigzagPara`,
  `ParagraphCalculus.evalParagraph_rightZigzagPara`: the values of the zig-zag paragraphs
  `ParagraphCalculus.leftZigzagPara` and `ParagraphCalculus.rightZigzagPara` of two paragraphs
  are the zig-zags of their values.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace ParagraphCalculus

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}

/-- The concatenation of two paragraphs: first `p`, then `q`. -/
abbrev seq {a b : FreeMonoidalCategory G₀} {f g h : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g) (q : Paragraph G₂ g h) : Paragraph G₂ f h :=
  q.append p

section Structural

variable {a b c d : FreeMonoidalCategory G₀}

/-- The associativity paragraph from `h.comp (g.comp f)` to `(h.comp g).comp f`. -/
abbrev assocHom (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    (h : BinarySentence G₁ c d) : Paragraph G₂ (h.comp (g.comp f)) ((h.comp g).comp f) :=
  .ofSymInv (.assocComp h g f)

/-- The associativity paragraph from `(h.comp g).comp f` to `h.comp (g.comp f)`. -/
abbrev assocInv (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    (h : BinarySentence G₁ c d) : Paragraph G₂ ((h.comp g).comp f) (h.comp (g.comp f)) :=
  .ofSym (.assocComp h g f)

/-- The unit paragraph from `f.comp 1` to `f`. -/
abbrev leftUnitHom (f : BinarySentence G₁ a b) : Paragraph G₂ (f.comp (.id a)) f :=
  .ofSym (.rightUnitComp f)

/-- The unit paragraph from `f` to `f.comp 1`. -/
abbrev leftUnitInv (f : BinarySentence G₁ a b) : Paragraph G₂ f (f.comp (.id a)) :=
  .ofSymInv (.rightUnitComp f)

/-- The unit paragraph from `1.comp f` to `f`. -/
abbrev rightUnitHom (f : BinarySentence G₁ a b) : Paragraph G₂ (BinarySentence.comp (.id b) f) f :=
  .ofSym (.leftUnitComp f)

/-- The unit paragraph from `f` to `1.comp f`. -/
abbrev rightUnitInv (f : BinarySentence G₁ a b) : Paragraph G₂ f (BinarySentence.comp (.id b) f) :=
  .ofSymInv (.leftUnitComp f)

end Structural

/-- A chosen coherence paragraph from the sentence `f` to the sentence `g`, made of
associativity and unit symbols.  The instances are those of `BicategoricalCoherence`, so that a
paragraph is found between two sentences whenever `⊗≫` finds a 2-cell between their values. -/
class Coh (G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u) {a b : FreeMonoidalCategory G₀}
    (f g : BinarySentence G₁ a b) where
  /-- The coherence paragraph. -/
  hom : Paragraph G₂ f g

/-- The concatenation of two paragraphs with the chosen coherence paragraph between the target
of the first and the source of the second. -/
abbrev cohSeq {a b : FreeMonoidalCategory G₀} {f g h i : BinarySentence G₁ a b} [Coh G₂ g h]
    (p : Paragraph G₂ f g) (q : Paragraph G₂ h i) : Paragraph G₂ f i :=
  seq p (seq Coh.hom q)

namespace Coh

variable {a b c d : FreeMonoidalCategory G₀}

/-- The coherence paragraph from a sentence to itself is the identity paragraph. -/
@[simps]
instance refl (f : BinarySentence G₁ a b) : Coh G₂ f f :=
  ⟨.idCell f⟩

/-- The coherence paragraph from `g.comp f` to `h.comp f`, given one from `g` to `h`. -/
@[simps]
instance whiskerLeft (f : BinarySentence G₁ a b) (g h : BinarySentence G₁ b c) [Coh G₂ g h] :
    Coh G₂ (g.comp f) (h.comp f) :=
  ⟨Paragraph.whiskerRight Coh.hom f⟩

/-- The coherence paragraph from `h.comp f` to `h.comp g`, given one from `f` to `g`. -/
@[simps]
instance whiskerRight (f g : BinarySentence G₁ a b) (h : BinarySentence G₁ b c) [Coh G₂ f g] :
    Coh G₂ (h.comp f) (h.comp g) :=
  ⟨Paragraph.whiskerLeft h Coh.hom⟩

/-- The coherence paragraph from `f` to `g.comp f`, given one from the identity sentence to `g`. -/
@[simps]
instance tensorRight (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b b)
    [Coh G₂ (.id b) g] : Coh G₂ f (g.comp f) :=
  ⟨seq (rightUnitInv f) (Paragraph.whiskerRight Coh.hom f)⟩

/-- The coherence paragraph from `g.comp f` to `f`, given one from `g` to the identity sentence. -/
@[simps]
instance tensorRight' (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b b)
    [Coh G₂ g (.id b)] : Coh G₂ (g.comp f) f :=
  ⟨seq (Paragraph.whiskerRight Coh.hom f) (rightUnitHom f)⟩

/-- The coherence paragraph from `f.comp (.id a)` to `g`, given one from `f` to `g`. -/
@[simps]
instance left (f g : BinarySentence G₁ a b) [Coh G₂ f g] : Coh G₂ (f.comp (.id a)) g :=
  ⟨seq (leftUnitHom f) Coh.hom⟩

/-- The coherence paragraph from `f` to `g.comp (.id a)`, given one from `f` to `g`. -/
@[simps]
instance left' (f g : BinarySentence G₁ a b) [Coh G₂ f g] : Coh G₂ f (g.comp (.id a)) :=
  ⟨seq Coh.hom (leftUnitInv g)⟩

/-- The coherence paragraph from the composite of `f` with the identity sentence of `b` to `g`,
given one from `f` to `g`. -/
@[simps]
instance right (f g : BinarySentence G₁ a b) [Coh G₂ f g] :
    Coh G₂ (BinarySentence.comp (.id b) f) g :=
  ⟨seq (rightUnitHom f) Coh.hom⟩

/-- The coherence paragraph from `f` to the composite of `g` with the identity sentence of `b`,
given one from `f` to `g`. -/
@[simps]
instance right' (f g : BinarySentence G₁ a b) [Coh G₂ f g] :
    Coh G₂ f (BinarySentence.comp (.id b) g) :=
  ⟨seq Coh.hom (rightUnitInv g)⟩

/-- The coherence paragraph from `h.comp (g.comp f)` to `i`, given one from `(h.comp g).comp f` to
`i`. -/
@[simps]
instance assoc (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    (h : BinarySentence G₁ c d) (i : BinarySentence G₁ a d) [Coh G₂ ((h.comp g).comp f) i] :
    Coh G₂ (h.comp (g.comp f)) i :=
  ⟨seq (assocHom f g h) Coh.hom⟩

/-- The coherence paragraph from `i` to `h.comp (g.comp f)`, given one from `i` to `(h.comp g).comp
f`. -/
@[simps]
instance assoc' (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    (h : BinarySentence G₁ c d) (i : BinarySentence G₁ a d) [Coh G₂ i ((h.comp g).comp f)] :
    Coh G₂ i (h.comp (g.comp f)) :=
  ⟨seq Coh.hom (assocInv f g h)⟩

end Coh

section Tensor

variable {a b c : FreeMonoidalCategory G₀}

/-- The paragraph from `1_z ⊗ (y.comp x)` to `(1_z ⊗ y).comp (1_z ⊗ x)`, whose value is
`TensorAssociator.tensorCompLeft`. -/
def tensorCompLeftHom (z : FreeMonoidalCategory G₀) (x : BinarySentence G₁ a b)
    (y : BinarySentence G₁ b c) :
    Paragraph G₂ ((BinarySentence.id z).tensor (y.comp x))
      (((BinarySentence.id z).tensor y).comp ((BinarySentence.id z).tensor x)) :=
  seq ((leftUnitInv (.id z)).tensor (.idCell (y.comp x))) <|
    .ofSymInv (.tensorator (.id z) y (.id z) x)

/-- The paragraph from `(1_z ⊗ y).comp (1_z ⊗ x)` to `1_z ⊗ (y.comp x)`. -/
def tensorCompLeftInv (z : FreeMonoidalCategory G₀) (x : BinarySentence G₁ a b)
    (y : BinarySentence G₁ b c) :
    Paragraph G₂ (((BinarySentence.id z).tensor y).comp ((BinarySentence.id z).tensor x))
      ((BinarySentence.id z).tensor (y.comp x)) :=
  seq (.ofSym (.tensorator (.id z) y (.id z) x)) <|
    (leftUnitHom (.id z)).tensor (.idCell (y.comp x))

/-- The paragraph from `(y.comp x) ⊗ 1_z` to `(y ⊗ 1_z).comp (x ⊗ 1_z)`, whose value is
`TensorAssociator.tensorCompRight`. -/
def tensorCompRightHom (x : BinarySentence G₁ a b) (y : BinarySentence G₁ b c)
    (z : FreeMonoidalCategory G₀) :
    Paragraph G₂ ((y.comp x).tensor (.id z)) ((y.tensor (.id z)).comp (x.tensor (.id z))) :=
  seq ((Paragraph.idCell (y.comp x)).tensor (leftUnitInv (.id z))) <|
    .ofSymInv (.tensorator y (.id z) x (.id z))

/-- The paragraph from `(y ⊗ 1_z).comp (x ⊗ 1_z)` to `(y.comp x) ⊗ 1_z`. -/
def tensorCompRightInv (x : BinarySentence G₁ a b) (y : BinarySentence G₁ b c)
    (z : FreeMonoidalCategory G₀) :
    Paragraph G₂ ((y.tensor (.id z)).comp (x.tensor (.id z))) ((y.comp x).tensor (.id z)) :=
  seq (.ofSym (.tensorator y (.id z) x (.id z))) <|
    (Paragraph.idCell (y.comp x)).tensor (leftUnitHom (.id z))

/-- For a paragraph `x` from `1_v` to `g.comp f`, the paragraph from `1_{z ⊗ v}` to
`(1_z ⊗ g).comp (1_z ⊗ f)`. -/
def leftTensorUnit (z : FreeMonoidalCategory G₀) {f : BinarySentence G₁ a b}
    {g : BinarySentence G₁ b a} (x : Paragraph G₂ (.id a) (g.comp f)) :
    Paragraph G₂ (.id (z.tensor a))
      (((BinarySentence.id z).tensor g).comp ((BinarySentence.id z).tensor f)) :=
  seq (.ofSym (.tensorUnit z a)) <|
    seq ((Paragraph.idCell (.id z)).tensor x) (tensorCompLeftHom z f g)

/-- For a paragraph `x` from `g.comp f` to `1_v`, the paragraph from
`(1_z ⊗ g).comp (1_z ⊗ f)` to `1_{z ⊗ v}`. -/
def leftTensorCounit (z : FreeMonoidalCategory G₀) {f : BinarySentence G₁ a b}
    {g : BinarySentence G₁ b a} (x : Paragraph G₂ (g.comp f) (.id a)) :
    Paragraph G₂ (((BinarySentence.id z).tensor g).comp ((BinarySentence.id z).tensor f))
      (.id (z.tensor a)) :=
  seq (tensorCompLeftInv z f g) <|
    seq ((Paragraph.idCell (.id z)).tensor x) (.ofSymInv (.tensorUnit z a))

/-- For a paragraph `x` from `1_v` to `g.comp f`, the paragraph from `1_{v ⊗ z}` to
`(g ⊗ 1_z).comp (f ⊗ 1_z)`. -/
def rightTensorUnit {f : BinarySentence G₁ a b} {g : BinarySentence G₁ b a}
    (x : Paragraph G₂ (.id a) (g.comp f)) (z : FreeMonoidalCategory G₀) :
    Paragraph G₂ (.id (a.tensor z)) ((g.tensor (.id z)).comp (f.tensor (.id z))) :=
  seq (.ofSym (.tensorUnit a z)) <|
    seq (x.tensor (.idCell (.id z))) (tensorCompRightHom f g z)

/-- For a paragraph `x` from `g.comp f` to `1_v`, the paragraph from
`(g ⊗ 1_z).comp (f ⊗ 1_z)` to `1_{v ⊗ z}`. -/
def rightTensorCounit {f : BinarySentence G₁ a b} {g : BinarySentence G₁ b a}
    (x : Paragraph G₂ (g.comp f) (.id a)) (z : FreeMonoidalCategory G₀) :
    Paragraph G₂ ((g.tensor (.id z)).comp (f.tensor (.id z))) (.id (a.tensor z)) :=
  seq (tensorCompRightInv f g z) <|
    seq (x.tensor (.idCell (.id z))) (.ofSymInv (.tensorUnit a z))

variable {b' c' d : FreeMonoidalCategory G₀}

/-- For a paragraph `e` from `x₂.comp x₁` to `(y₃.comp y₂).comp y₁`, the paragraph `e ⊗ 1_z`
between the composites of the factors tensored with `1_z`, whose value is
`TensorAssociator.tensorRightIso₂₃`. -/
def tensorRight₂₃ {x₁ : BinarySentence G₁ a b} {x₂ : BinarySentence G₁ b c}
    {y₁ : BinarySentence G₁ a b'} {y₂ : BinarySentence G₁ b' c'} {y₃ : BinarySentence G₁ c' c}
    (e : Paragraph G₂ (x₂.comp x₁) ((y₃.comp y₂).comp y₁)) (z : FreeMonoidalCategory G₀) :
    Paragraph G₂ ((x₂.tensor (.id z)).comp (x₁.tensor (.id z)))
      (((y₃.tensor (.id z)).comp (y₂.tensor (.id z))).comp (y₁.tensor (.id z))) :=
  seq (tensorCompRightInv x₁ x₂ z) <|
    seq (e.tensor (.idCell (.id z))) <|
    seq (tensorCompRightHom y₁ (y₃.comp y₂) z) <|
    Paragraph.whiskerRight (tensorCompRightHom y₂ y₃ z) (y₁.tensor (.id z))

/-- For a paragraph `e` from `x₂.comp x₁` to `(y₃.comp y₂).comp y₁`, the paragraph `1_z ⊗ e`
between the composites of `1_z` tensored with the factors, whose value is
`TensorAssociator.tensorLeftIso₂₃`. -/
def tensorLeft₂₃ (z : FreeMonoidalCategory G₀) {x₁ : BinarySentence G₁ a b}
    {x₂ : BinarySentence G₁ b c} {y₁ : BinarySentence G₁ a b'} {y₂ : BinarySentence G₁ b' c'}
    {y₃ : BinarySentence G₁ c' c} (e : Paragraph G₂ (x₂.comp x₁) ((y₃.comp y₂).comp y₁)) :
    Paragraph G₂ (((BinarySentence.id z).tensor x₂).comp ((BinarySentence.id z).tensor x₁))
      ((((BinarySentence.id z).tensor y₃).comp ((BinarySentence.id z).tensor y₂)).comp
        ((BinarySentence.id z).tensor y₁)) :=
  seq (tensorCompLeftInv z x₁ x₂) <|
    seq ((Paragraph.idCell (.id z)).tensor e) <|
    seq (tensorCompLeftHom z y₁ (y₃.comp y₂)) <|
    Paragraph.whiskerRight (tensorCompLeftHom z y₂ y₃) ((BinarySentence.id z).tensor y₁)

/-- The interchange paragraph from `(1 ⊗ g).comp (f ⊗ 1)` to `(f ⊗ 1).comp (1 ⊗ g)`, whose
value is `TensorAssociator.tensorInterchange`. -/
def tensorInterchange (f : BinarySentence G₁ a b) (g : BinarySentence G₁ c d) :
    Paragraph G₂ (((BinarySentence.id b).tensor g).comp (f.tensor (.id c)))
      ((f.tensor (.id d)).comp ((BinarySentence.id a).tensor g)) :=
  seq (.ofSym (.tensorator (.id b) g f (.id c))) <|
    seq ((seq (rightUnitHom f) (leftUnitInv f)).tensor (seq (leftUnitHom g) (rightUnitInv g))) <|
    .ofSymInv (.tensorator f (.id d) (.id a) g)

/-- The interchange paragraph of two sentences out of tensor products, from
`(1 ⊗ g).comp (f ⊗ (1 ⊗ 1))` to `(f ⊗ 1).comp ((1 ⊗ 1) ⊗ g)`, whose value is
`TensorAssociator.tensorInterchange₂`. -/
def tensorInterchange₂ {x x' y y' : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ (x.tensor x') b) (g : BinarySentence G₁ (y.tensor y') d) :
    Paragraph G₂
      (((BinarySentence.id b).tensor g).comp (f.tensor ((BinarySentence.id y).tensor (.id y'))))
      ((f.tensor (.id d)).comp (((BinarySentence.id x).tensor (.id x')).tensor g)) :=
  seq (Paragraph.whiskerLeft ((BinarySentence.id b).tensor g)
      ((Paragraph.idCell f).tensor (.ofSymInv (.tensorUnit y y')))) <|
    seq (tensorInterchange f g) <|
    Paragraph.whiskerLeft (f.tensor (.id d))
      ((Paragraph.ofSym (.tensorUnit x x')).tensor (.idCell g))

end Tensor

section Values

variable (N : SymMonBicat.{w, v, u₁}) (o : G₀ → N.carrier)
  (j : ∀ a : FreeMonoidalCategory G₀, N.evalWord o a ⟶ N.evalWord o a)
  (θ : ∀ a : FreeMonoidalCategory G₀, 𝟙 (N.evalWord o a) ≅ j a)
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g))

variable {a b c : FreeMonoidalCategory G₀}

/-- The value of a concatenation is the composite of the values. -/
theorem evalParagraph_seq {f g h : BinarySentence G₁ a b} (p : Paragraph G₂ f g)
    (q : Paragraph G₂ g h) :
    N.evalParagraphWith o j θ m t (seq p q) =
      N.evalParagraphWith o j θ m t p ≫ N.evalParagraphWith o j θ m t q :=
  N.evalParagraphWith_append o j θ m t q p

/-- The value of `p.whiskerRight x`, the paragraph `p` after the sentence `x`, is the value of
`p` whiskered on the left by the value of `x`. -/
theorem evalParagraph_whiskerRight (x : BinarySentence G₁ a b) {f g : BinarySentence G₁ b c}
    (p : Paragraph G₂ f g) :
    N.evalParagraphWith o j θ m t (Paragraph.whiskerRight p x) =
      N.evalSentenceWith o j m x ◁ N.evalParagraphWith o j θ m t p := by
  change 𝟙 _ ▷ _ ≫ _ ◁ N.evalParagraphWith o j θ m t p = _
  rw [id_whiskerRight, Category.id_comp]

/-- The value of `Paragraph.whiskerLeft x p`, the paragraph `p` before the sentence `x`, is the
value of `p` whiskered on the right by the value of `x`. -/
theorem evalParagraph_whiskerLeft {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g)
    (x : BinarySentence G₁ b c) :
    N.evalParagraphWith o j θ m t (Paragraph.whiskerLeft x p) =
      N.evalParagraphWith o j θ m t p ▷ N.evalSentenceWith o j m x := by
  change N.evalParagraphWith o j θ m t p ▷ _ ≫ _ ◁ 𝟙 _ = _
  rw [whiskerLeft_id, Category.comp_id]

/-- The value of an identity paragraph is an identity 2-cell. -/
theorem evalParagraph_idCell (f : BinarySentence G₁ a b) :
    N.evalParagraphWith o j θ m t (.idCell f : Paragraph G₂ f f) = 𝟙 _ :=
  rfl

/-- The value of a tensor product of paragraphs is the tensor product of the values. -/
theorem evalParagraph_tensor {a' b' : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    {f' g' : BinarySentence G₁ a' b'} (p : Paragraph G₂ f g) (p' : Paragraph G₂ f' g') :
    N.evalParagraphWith o j θ m t (p.tensor p') =
      tensorMap₂ N.monoidal.tensor (N.evalParagraphWith o j θ m t p)
        (N.evalParagraphWith o j θ m t p') :=
  rfl

/-- The value of the paragraph of a generating 2-morphism is the value of the generator. -/
theorem evalParagraph_ofGen {f g : BinarySentence G₁ a b} (e : G₂ f g) :
    N.evalParagraphWith o j θ m t (.ofGen e) = t e :=
  rfl

/-- The value of the paragraph of a structure symbol. -/
theorem evalParagraph_ofSym {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g) :
    N.evalParagraphWith o j θ m t (.ofSym x : Paragraph G₂ f g) = (N.evalSymbol₂With o j θ m x).hom :=
  rfl

/-- The value of the paragraph of the formal inverse of a structure symbol. -/
theorem evalParagraph_ofSymInv {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g) :
    N.evalParagraphWith o j θ m t (.ofSymInv x : Paragraph G₂ g f) = (N.evalSymbol₂With o j θ m x).inv :=
  rfl

end Values

section Zigzags

variable {a b : FreeMonoidalCategory G₀}

/-- The paragraph of the left zig-zag of `x : I ⇒ G ∘ F` and `y : F ∘ G ⇒ I`, from `F ∘ I` to
`I ∘ F`: whisker `x` by `F`, reassociate, and whisker `y` by `F`. -/
def leftZigzagPara (F : BinarySentence G₁ a b) (G : BinarySentence G₁ b a)
    (x : Paragraph G₂ (.id a) (G.comp F)) (y : Paragraph G₂ (F.comp G) (.id b)) :
    Paragraph G₂ (F.comp (.id a)) (BinarySentence.comp (.id b) F) :=
  .cons (.hcomp y (Paragraph.idCell F))
    (.cons (.word (.symInv (.assocComp F G F))) (.single (.hcomp (Paragraph.idCell F) x)))

/-- The paragraph of the right zig-zag of `x : I ⇒ G ∘ F` and `y : F ∘ G ⇒ I`, from `I ∘ G` to
`G ∘ I`: whisker `x` by `G`, reassociate, and whisker `y` by `G`. -/
def rightZigzagPara (F : BinarySentence G₁ a b) (G : BinarySentence G₁ b a)
    (x : Paragraph G₂ (.id a) (G.comp F)) (y : Paragraph G₂ (F.comp G) (.id b)) :
    Paragraph G₂ (BinarySentence.comp (.id a) G) (G.comp (.id b)) :=
  .cons (.hcomp (Paragraph.idCell G) y)
    (.cons (.word (.sym (.assocComp G F G))) (.single (.hcomp x (Paragraph.idCell G))))

/-- The paragraph of the coherence cell from `F ∘ I` to `I ∘ F`. -/
def unitSwapPara (F : BinarySentence G₁ a b) :
    Paragraph G₂ (F.comp (.id a)) (BinarySentence.comp (.id b) F) :=
  .cons (.word (.symInv (.leftUnitComp F))) (.single (.word (.sym (.rightUnitComp F))))

/-- The paragraph of the coherence cell from `I ∘ G` to `G ∘ I`. -/
def unitSwapPara' (G : BinarySentence G₁ b a) :
    Paragraph G₂ (BinarySentence.comp (.id a) G) (G.comp (.id b)) :=
  .cons (.word (.symInv (.rightUnitComp G))) (.single (.word (.sym (.leftUnitComp G))))

variable (N : SymMonBicat.{w, v, u₁}) (o : G₀ → N.carrier)
  (j : ∀ a : FreeMonoidalCategory G₀, N.evalWord o a ⟶ N.evalWord o a)
  (θ : ∀ a : FreeMonoidalCategory G₀, 𝟙 (N.evalWord o a) ≅ j a)
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g))

/-- The value of the left zig-zag paragraph is the left zig-zag of the values, for any values of
the generators and of the formal inverses of the identity symbols. -/
theorem evalParagraph_leftZigzagPara (F : BinarySentence G₁ a b) (G : BinarySentence G₁ b a)
    (x : Paragraph G₂ (.id a) (G.comp F)) (y : Paragraph G₂ (F.comp G) (.id b)) :
    N.evalParagraphWith o j θ m t (leftZigzagPara F G x y) =
      leftZigzag (N.evalParagraphWith o j θ m t x) (N.evalParagraphWith o j θ m t y) := by
  have h : N.evalParagraphWith o j θ m t (leftZigzagPara F G x y) =
      ((N.evalParagraphWith o j θ m t x ▷ N.evalSentenceWith o j m F ≫ _ ◁ 𝟙 (N.evalSentenceWith o j m F)) ≫
        (α_ (N.evalSentenceWith o j m F) (N.evalSentenceWith o j m G) (N.evalSentenceWith o j m F)).hom) ≫
        (𝟙 (N.evalSentenceWith o j m F) ▷ _ ≫ N.evalSentenceWith o j m F ◁ N.evalParagraphWith o j θ m t y) :=
    rfl
  rw [h]
  unfold leftZigzag
  bicategory

/-- The value of the right zig-zag paragraph is the right zig-zag of the values. -/
theorem evalParagraph_rightZigzagPara (F : BinarySentence G₁ a b) (G : BinarySentence G₁ b a)
    (x : Paragraph G₂ (.id a) (G.comp F)) (y : Paragraph G₂ (F.comp G) (.id b)) :
    N.evalParagraphWith o j θ m t (rightZigzagPara F G x y) =
      rightZigzag (N.evalParagraphWith o j θ m t x) (N.evalParagraphWith o j θ m t y) := by
  have h : N.evalParagraphWith o j θ m t (rightZigzagPara F G x y) =
      ((𝟙 (N.evalSentenceWith o j m G) ▷ _ ≫ N.evalSentenceWith o j m G ◁ N.evalParagraphWith o j θ m t x) ≫
        (α_ (N.evalSentenceWith o j m G) (N.evalSentenceWith o j m F) (N.evalSentenceWith o j m G)).inv) ≫
        (N.evalParagraphWith o j θ m t y ▷ N.evalSentenceWith o j m G ≫ _ ◁ 𝟙 (N.evalSentenceWith o j m G)) :=
    rfl
  rw [h]
  unfold rightZigzag
  bicategory

/-- The values of the two coherence paragraphs exchanging an identity sentence past a
sentence. -/
theorem evalParagraph_unitSwapPara (F : BinarySentence G₁ a b) (G : BinarySentence G₁ b a) :
    N.evalParagraphWith o j θ m t (unitSwapPara F : Paragraph G₂ _ _) =
        (λ_ (N.evalSentenceWith o j m F)).hom ≫ (ρ_ (N.evalSentenceWith o j m F)).inv ∧
      N.evalParagraphWith o j θ m t (unitSwapPara' G : Paragraph G₂ _ _) =
        (ρ_ (N.evalSentenceWith o j m G)).hom ≫ (λ_ (N.evalSentenceWith o j m G)).inv :=
  ⟨rfl, rfl⟩

end Zigzags

end ParagraphCalculus

end CategoryTheory.Bicategory
