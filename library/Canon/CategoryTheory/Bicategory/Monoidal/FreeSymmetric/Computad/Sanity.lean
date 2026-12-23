/-
Tests for the predicate of being the free symmetric monoidal bicategory on a 2-computad: the
syntactic bicategory of words, sentences and classes of paragraphs is free, the relation on
paragraphs is the finest admissible congruence, the loop computad, and bicategories that are
not free.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Computad
import Canon.CategoryTheory.Bicategory.Monoidal.Presentation.Sanity
import Canon.Lemmas.Bicategory.FreeSymmetric.ComputadQuotient

namespace CategoryTheory.Bicategory.FreeComputadSanity

open CategoryTheory Bicategory SymmetricMonoidalComputad PresentationSanity

universe u

section Syntactic

variable (G : SymmetricMonoidalComputad.{u})

/-- The real example: the symmetric monoidal bicategory built from the syntax of `G`, with the
classes of paragraphs under the finest admissible congruence as 2-morphisms, is free on `G`. -/
theorem isFree_freeQuotient : G.IsFree G.freeQuotient :=
  G.isFree_freeQuotient

/-- The objects of the syntactic bicategory are the binary words in the generating objects, its
1-morphisms the binary sentences in the generating 1-morphisms, and its 2-morphisms the classes
of paragraphs in the generating 2-morphisms under the finest admissible congruence. -/
theorem freeQuotient_cells :
    G.freeQuotient.carrier = FreeMonoidalCategory G.gen₀ ∧
      (∀ a b : G.freeQuotient.carrier, (a ⟶ b) = BinarySentence G.gen₁ a b) ∧
      ∀ (a b : G.freeQuotient.carrier) (f g : a ⟶ b),
        (f ⟶ g) = Quot fun p q : Paragraph G.gen₂ f g => G.freeRel p q :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Every symmetric monoidal 2-computad has a free symmetric monoidal bicategory. -/
theorem exists_isFree : ∃ F : SymMonBicat.{u, u, u}, G.IsFree F :=
  ⟨G.freeQuotient, G.isFree_freeQuotient⟩

end Syntactic

section Relation

variable {G : SymmetricMonoidalComputad.{u}}

/-- In a free symmetric monoidal bicategory on `G`, under suitable values of the generators,
the objects are the binary words, every 1-morphism is isomorphic to the value of a binary
sentence, every 2-morphism is the value of a paragraph, and two paragraphs have the same value exactly when the finest
admissible congruence, the relation `~` of the syntactic construction, relates them. -/
theorem IsFree.exists_model_eq_iff_freeRel {F : SymMonBicat.{u, u, u}} (h : G.IsFree F) :
    ∃ κ : G.toPresentation.Model F,
      Function.Bijective κ.word ∧
      (∀ (a b : FreeMonoidalCategory G.gen₀) (g : κ.word a ⟶ κ.word b),
        ∃ f : BinarySentence G.gen₁ a b, Nonempty (κ.sentence f ≅ g)) ∧
      (∀ {a b : FreeMonoidalCategory G.gen₀} (f g : BinarySentence G.gen₁ a b),
        Function.Surjective fun p : Paragraph G.gen₂ f g => κ.paragraph p) ∧
      ∀ {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b}
        (p q : Paragraph G.gen₂ f g), κ.paragraph p = κ.paragraph q ↔ G.freeRel p q := by
  obtain ⟨κ, h₀, h₁, h₂, h₃⟩ := SymmetricMonoidalPresentation.IsFree.exists_model h
  exact ⟨κ, h₀, h₁, h₂, fun p q => (h₃ p q).trans (G.freeRel_iff_forall_model p q).symm⟩

/-- The relation `~` is the smallest admissible congruence. -/
theorem freeRel_le (r : ParRel G) (hr : IsAdmissible r) {a b : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ a b} {p q : Paragraph G.gen₂ f g} (h : G.freeRel p q) :
    r p q :=
  h r hr

/-- The relation `~` is an equivalence relation compatible with concatenation, with horizontal
composition and with the tensor product of paragraphs. -/
theorem freeRel_isCongruence : IsCongruence G.freeRel :=
  G.isAdmissible_freeRel.fst.fst

/-- The relation `~` relates a structure symbol `x` of Table 2.5 followed by its formal inverse
to the identity paragraph. -/
theorem freeRel_symInv_comp_sym {a b : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ a b} (x : BinaryWord₂.Symbol G.gen₁ f g) :
    G.freeRel (.cons (.word (.symInv x)) (.single (.word (.sym x))))
      (.single (.word (.sym (.id f)))) :=
  (G.freeRel_iff_forall_model _ _).2 fun _ _ => Iso.hom_inv_id _

/-- The free symmetric monoidal bicategory on a computad is unique up to bijections of its
cells: two free symmetric monoidal bicategories on the same computad have, under suitable
values of the generators and of the formal inverses of identities, the same objects, the same
1-morphisms between the values of two binary words and the same 2-morphisms between the values
of two binary sentences, by bijections that carry the value of a word, sentence or paragraph to
its value. -/
theorem IsFree.exists_cells_equiv {F F' : SymMonBicat.{u, u, u}} (h : G.IsFree F)
    (h' : G.IsFree F') :
    ∃ (o : G.gen₀ → F.carrier)
      (j : ∀ a : FreeMonoidalCategory G.gen₀, F.evalWord o a ⟶ F.evalWord o a)
      (θ : ∀ a : FreeMonoidalCategory G.gen₀, 𝟙 (F.evalWord o a) ≅ j a)
      (m : ∀ {a b : FreeMonoidalCategory G.gen₀},
        G.gen₁ a b → (F.evalWord o a ⟶ F.evalWord o b))
      (t : ∀ {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b}, G.gen₂ f g →
        (F.evalSentenceWith o j m f ⟶ F.evalSentenceWith o j m g))
      (o' : G.gen₀ → F'.carrier)
      (j' : ∀ a : FreeMonoidalCategory G.gen₀, F'.evalWord o' a ⟶ F'.evalWord o' a)
      (θ' : ∀ a : FreeMonoidalCategory G.gen₀, 𝟙 (F'.evalWord o' a) ≅ j' a)
      (m' : ∀ {a b : FreeMonoidalCategory G.gen₀},
        G.gen₁ a b → (F'.evalWord o' a ⟶ F'.evalWord o' b))
      (t' : ∀ {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b}, G.gen₂ f g →
        (F'.evalSentenceWith o' j' m' f ⟶ F'.evalSentenceWith o' j' m' g)),
      (∃ e : F.carrier ≃ F'.carrier, ∀ a : FreeMonoidalCategory G.gen₀,
        e (F.evalWord o a) = F'.evalWord o' a) ∧
      (∀ a b : FreeMonoidalCategory G.gen₀,
        ∃ e : (F.evalWord o a ⟶ F.evalWord o b) ≃ (F'.evalWord o' a ⟶ F'.evalWord o' b),
          ∀ f : BinarySentence G.gen₁ a b,
            e (F.evalSentenceWith o j m f) = F'.evalSentenceWith o' j' m' f) ∧
      ∀ {a b : FreeMonoidalCategory G.gen₀} (f g : BinarySentence G.gen₁ a b),
        ∃ e : (F.evalSentenceWith o j m f ⟶ F.evalSentenceWith o j m g) ≃
            (F'.evalSentenceWith o' j' m' f ⟶ F'.evalSentenceWith o' j' m' g),
          ∀ p : Paragraph G.gen₂ f g,
            e (F.evalParagraphWith o j θ m t p) = F'.evalParagraphWith o' j' θ' m' t' p := by
  obtain ⟨o, j, θ, m, t, h₀, h₁, h₂, h₃⟩ := SymmetricMonoidalPresentation.IsFree.exists_values h
  obtain ⟨o', j', θ', m', t', h₀', h₁', h₂', h₃'⟩ := SymmetricMonoidalPresentation.IsFree.exists_values h'
  refine ⟨o, j, θ, m, t, o', j', θ', m', t',
    ⟨(Equiv.ofBijective _ h₀).symm.trans (Equiv.ofBijective _ h₀'),
      fun a => congrArg (F'.evalWord o') ((Equiv.ofBijective _ h₀).symm_apply_apply a)⟩,
    fun a b => ⟨(Equiv.ofBijective _ (h₁ a b)).symm.trans (Equiv.ofBijective _ (h₁' a b)),
      fun f => congrArg (fun f => F'.evalSentenceWith o' j' m' f)
        ((Equiv.ofBijective _ (h₁ a b)).symm_apply_apply f)⟩, fun f g => ?_⟩
  have key : ∀ p q : Paragraph G.gen₂ f g,
      F.evalParagraphWith o j θ m t p = F.evalParagraphWith o j θ m t q ↔
        F'.evalParagraphWith o' j' θ' m' t' p = F'.evalParagraphWith o' j' θ' m' t' q :=
    fun p q => (h₃ p q).trans (h₃' p q).symm
  have hval : ∀ p : Paragraph G.gen₂ f g,
      F'.evalParagraphWith o' j' θ' m' t'
          (Function.surjInv (h₂ f g) (F.evalParagraphWith o j θ m t p)) =
        F'.evalParagraphWith o' j' θ' m' t' p :=
    fun p => (key _ _).1 (Function.surjInv_eq (h₂ f g) (F.evalParagraphWith o j θ m t p))
  refine ⟨Equiv.ofBijective
    (fun x => F'.evalParagraphWith o' j' θ' m' t' (Function.surjInv (h₂ f g) x))
    ⟨fun x y hxy => ?_, fun y => ?_⟩, hval⟩
  · have := (key _ _).2 hxy
    rwa [Function.surjInv_eq (h₂ f g) x, Function.surjInv_eq (h₂ f g) y] at this
  · obtain ⟨q, rfl⟩ := h₂' f g y
    exact ⟨F.evalParagraphWith o j θ m t q, hval q⟩

end Relation

section Loop

/-- The generating 2-morphisms of the loop computad: a single 2-morphism `e` from the identity
sentence of the unit word to itself. -/
inductive LoopGen : {a b : FreeMonoidalCategory PEmpty.{1}} →
    BinarySentence (fun _ _ : FreeMonoidalCategory PEmpty.{1} => PEmpty.{1}) a b →
    BinarySentence (fun _ _ : FreeMonoidalCategory PEmpty.{1} => PEmpty.{1}) a b → Type
  | e : LoopGen (.word (.sym (.id .unit))) (.word (.sym (.id .unit)))

/-- The loop computad: no generating objects or 1-morphisms, and one generating 2-morphism `e`
from the identity sentence of the unit word to itself. -/
def loopComputad : SymmetricMonoidalComputad.{0} :=
  ⟨PEmpty, fun _ _ => PEmpty, LoopGen⟩

/-- The paragraph `e` of the loop computad. -/
def loopPar : Paragraph LoopGen (.word (.sym (.id .unit))) (.word (.sym (.id .unit))) :=
  .single (.word (.gen .e))

/-- The identity paragraph on the identity sentence of the unit word. -/
def loopId : Paragraph LoopGen (.word (.sym (.id .unit))) (.word (.sym (.id .unit))) :=
  .single (.word (.sym (.id _)))

/-- The one-object symmetric monoidal bicategory whose 2-cells are the group `ℤ/2`, with all
structure cells trivial. -/
def xorSym : SymMonBicat.{0, 0, 0} where
  carrier := XorModel.{0}
  monoidal :=
    { toTensorAssociator := xorS
      pentagonator := xorπ
      associahedron := xorπ_associahedron
      tensorUnit := xorU
      twoUnitors := xorν
      unitPrism₂ := xorModel.{0}.unitPrism₂
      unitPrism₃ := xorModel.{0}.unitPrism₃ }
  sylleptic := xorSm.toSyllepticMonoidalBicategory
  isSymmetric := xorSm.symmetric

/-- The values in `xorSym` of the generators of the loop computad: `e` goes to the 2-cell
`v`. -/
def loopModel (v : Bool) : loopComputad.toPresentation.Model xorSym where
  obj := PEmpty.elim
  hom := fun x => PEmpty.elim x
  hom₂ := fun _ => XCell₂.mk v
  rel_eq := fun _ _ h => h.elim

/-- Under the values `loopModel v` the generating 2-morphism `e` has the value `v`, and the
identity paragraph the trivial value. -/
theorem loopModel_paragraph (v : Bool) :
    XCell₂.val ((loopModel v).paragraph loopPar) = v ∧
      XCell₂.val ((loopModel v).paragraph loopId) = false :=
  ⟨rfl, rfl⟩

/-- In a free symmetric monoidal bicategory on the loop computad the identity 1-morphism of
some object has two different 2-endomorphisms: the generating 2-morphism `e` is not an
identity, since the values `loopModel true` separate the two. -/
theorem IsFree.exists_endo_ne {F : SymMonBicat.{0, 0, 0}} (h : loopComputad.IsFree F) :
    ∃ (x : F.carrier) (η θ : 𝟙 x ⟶ 𝟙 x), η ≠ θ := by
  obtain ⟨κ, -, -, -, hκ⟩ := SymmetricMonoidalPresentation.IsFree.exists_model h
  refine ⟨κ.word .unit, κ.paragraph loopPar, κ.paragraph loopId, fun e => ?_⟩
  have := congrArg XCell₂.val ((hκ loopPar loopId).1 e xorSym (loopModel true))
  exact Bool.noConfusion this

/-- The free symmetric monoidal bicategory on the loop computad exists, and in it the identity
1-morphism of some object has two different 2-endomorphisms. -/
theorem exists_isFree_loopComputad :
    ∃ F : SymMonBicat.{0, 0, 0}, loopComputad.IsFree F ∧
      ∃ (x : F.carrier) (η θ : 𝟙 x ⟶ 𝟙 x), η ≠ θ :=
  ⟨loopComputad.freeQuotient, loopComputad.isFree_freeQuotient,
    IsFree.exists_endo_ne loopComputad.isFree_freeQuotient⟩

end Loop

section NotFree

/-- A symmetric monoidal bicategory with at most one object is free on no computad: the unit
word and its tensor square are different binary words. -/
theorem not_isFree_of_subsingleton (G : SymmetricMonoidalComputad.{u})
    (F : SymMonBicat.{u, u, u}) [Subsingleton F.carrier] : ¬ G.IsFree F := by
  rintro ⟨r, ⟨κ, j, θ, h, -⟩, -⟩
  have e : (FreeMonoidalCategory.unit : FreeMonoidalCategory G.gen₀) =
      FreeMonoidalCategory.tensor FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
    h.1 (Subsingleton.elim (α := F.carrier) _ _)
  cases e

/-- The one-object symmetric monoidal bicategory `xorSym` with 2-cells `ℤ/2` is not free on the
loop computad, although the generator `e` has values in it. -/
theorem not_isFree_xorSym :
    Nonempty (loopComputad.toPresentation.Model xorSym) ∧ ¬ loopComputad.IsFree xorSym :=
  haveI : Subsingleton xorSym.carrier := inferInstanceAs (Subsingleton PUnit)
  ⟨⟨loopModel true⟩, not_isFree_of_subsingleton loopComputad xorSym⟩

end NotFree

end CategoryTheory.Bicategory.FreeComputadSanity
