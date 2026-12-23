/-
Tests for the predicate of being the free symmetric monoidal bicategory on a presentation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Free
import Canon.CategoryTheory.Bicategory.Monoidal.Presentation.Sanity
import Canon.Lemmas.Bicategory.FreeSymmetric.Existence
import Canon.Lemmas.Bicategory.ThinSymmetric
import Canon.Lemmas.FurtherNotions.FreeSymmetric.IdentityZigzag
import Canon.Lemmas.FurtherNotions.FreeSymmetric.UnitAutomorphisms

namespace CategoryTheory.Bicategory.FreeSymmetricSanity

open CategoryTheory Bicategory PresentationSanity

universe w v u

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

/-- The generating 2-morphisms of the loop presentations: a single 2-morphism `e` from the
identity sentence of the unit word to itself. -/
inductive LoopGen : {a b : FreeMonoidalCategory PEmpty.{1}} →
    BinarySentence (fun _ _ : FreeMonoidalCategory PEmpty.{1} => PEmpty.{1}) a b →
    BinarySentence (fun _ _ : FreeMonoidalCategory PEmpty.{1} => PEmpty.{1}) a b → Type
  | e : LoopGen (.word (.sym (.id .unit))) (.word (.sym (.id .unit)))

/-- The relation of the killed loop presentation: `e` is the identity paragraph. -/
inductive LoopRel : {a b : FreeMonoidalCategory PEmpty.{1}} →
    {f g : BinarySentence (fun _ _ : FreeMonoidalCategory PEmpty.{1} => PEmpty.{1}) a b} →
    Paragraph LoopGen f g → Paragraph LoopGen f g → Prop
  | kill : LoopRel (.single (.word (.gen .e))) (.single (.word (.sym (.id _))))

/-- The loop presentation: no generating objects or 1-morphisms, one generating 2-morphism `e`
on the identity of the unit, and no relations. -/
def loop : SymmetricMonoidalPresentation.{0} where
  gen₀ := PEmpty
  gen₁ := fun _ _ => PEmpty
  gen₂ := LoopGen
  rel := fun _ _ => False

/-- The killed loop presentation: the loop presentation with the relation `e = id`. -/
def killedLoop : SymmetricMonoidalPresentation.{0} where
  gen₀ := PEmpty
  gen₁ := fun _ _ => PEmpty
  gen₂ := LoopGen
  rel := LoopRel

/-- The paragraph `e` of the loop presentations. -/
def loopPar : Paragraph LoopGen (.word (.sym (.id .unit))) (.word (.sym (.id .unit))) :=
  .single (.word (.gen .e))

/-- The identity paragraph on the identity sentence of the unit word. -/
def loopId : Paragraph LoopGen (.word (.sym (.id .unit))) (.word (.sym (.id .unit))) :=
  .single (.word (.sym (.id _)))

/-- The model of the loop presentation in `xorSym` sending `e` to the 2-cell `v`. -/
def loopModel (v : Bool) : loop.Model xorSym where
  obj := PEmpty.elim
  hom := fun x => PEmpty.elim x
  hom₂ := fun _ => XCell₂.mk v
  rel_eq := fun _ _ h => h.elim

/-- The model of the killed loop presentation in `xorSym`: `e` goes to the trivial 2-cell. -/
def killedLoopModel : killedLoop.Model xorSym where
  obj := PEmpty.elim
  hom := fun x => PEmpty.elim x
  hom₂ := fun _ => XCell₂.mk false
  rel_eq := by
    intro a b f g r s h
    cases h
    rfl

/-- Under the model `loopModel v` the generating 2-morphism `e` has the value `v`, and the
identity paragraph the trivial value. -/
theorem loopModel_paragraph (v : Bool) :
    XCell₂.val ((loopModel v).paragraph loopPar) = v ∧
      XCell₂.val ((loopModel v).paragraph loopId) = false :=
  ⟨rfl, rfl⟩

/-- In every model of the killed loop presentation the paragraph `e` and the identity paragraph
have the same value. -/
theorem killedLoop_paragraph_eq {N : SymMonBicat.{0, 0, 0}} (κ : killedLoop.Model N) :
    κ.paragraph loopPar = κ.paragraph loopId :=
  κ.rel_eq _ _ LoopRel.kill

/-- A symmetric monoidal bicategory with at most one object is free on no presentation: the
unit word and its tensor square are different binary words. -/
theorem not_isFree_of_subsingleton (P : SymmetricMonoidalPresentation.{u})
    (F : SymMonBicat.{u, u, u}) [Subsingleton F.carrier] : ¬ P.IsFree F := by
  rintro ⟨r, ⟨κ, j, θ, h, -⟩, -⟩
  have e : (FreeMonoidalCategory.unit : FreeMonoidalCategory P.gen₀) =
      FreeMonoidalCategory.tensor FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
    h.1 (Subsingleton.elim (α := F.carrier) _ _)
  cases e

/-- The one-object model `xorSym` is not free on the loop presentation, although the loop
presentation has models in it. -/
theorem not_isFree_xorSym : ¬ loop.IsFree xorSym :=
  haveI : Subsingleton xorSym.carrier := inferInstanceAs (Subsingleton PUnit)
  not_isFree_of_subsingleton loop xorSym

/-- The objects of a free symmetric monoidal bicategory on `P` are the binary words in the
generating objects of `P`: there is a bijection between the two. -/
theorem IsFree.exists_word_bijective {P : SymmetricMonoidalPresentation.{u}}
    {F : SymMonBicat.{u, u, u}} (h : P.IsFree F) :
    ∃ e : FreeMonoidalCategory P.gen₀ → F.carrier, Function.Bijective e :=
  h.exists_model.elim fun κ hκ => ⟨κ.word, hκ.1⟩

/-- In a free symmetric monoidal bicategory on `P`, distinct generating objects are distinct
objects. -/
theorem IsFree.exists_obj_injective {P : SymmetricMonoidalPresentation.{u}}
    {F : SymMonBicat.{u, u, u}} (h : P.IsFree F) :
    ∃ κ : P.Model F, Function.Injective κ.obj := by
  obtain ⟨κ, hκ, -⟩ := h.exists_model
  refine ⟨κ, fun x y hxy => ?_⟩
  have e : FreeMonoidalCategory.of x = FreeMonoidalCategory.of y := hκ.1 hxy
  cases e
  rfl

/-- In a free symmetric monoidal bicategory, the formal inverse `I_a*` of an identity symbol is
a 1-morphism different from the identity `I_a`, though isomorphic to it: the binary sentences
are the 1-morphisms. -/
theorem IsFree.exists_idInv_ne {P : SymmetricMonoidalPresentation.{u}}
    {F : SymMonBicat.{u, u, u}} (h : P.IsFree F) :
    ∃ (o : P.gen₀ → F.carrier)
      (j : ∀ a : FreeMonoidalCategory P.gen₀, F.evalWord o a ⟶ F.evalWord o a),
      (∀ a, Nonempty (𝟙 (F.evalWord o a) ≅ j a)) ∧ ∀ a, j a ≠ 𝟙 (F.evalWord o a) := by
  obtain ⟨o, j, θ, m, t, -, hs, -⟩ := SymmetricMonoidalPresentation.IsFree.exists_values h
  refine ⟨o, j, fun a => ⟨θ a⟩, fun a e => ?_⟩
  have e' : (BinarySentence.word (.symInv (.id a)) : BinarySentence P.gen₁ a a) =
      BinarySentence.word (.sym (.id a)) := (hs a a).1 e
  cases e'

/-- Two free symmetric monoidal bicategories on the same presentation identify the same
paragraphs. -/
theorem IsFree.exists_paragraph_eq_iff {P : SymmetricMonoidalPresentation.{u}}
    {F F' : SymMonBicat.{u, u, u}} (h : P.IsFree F) (h' : P.IsFree F') :
    ∃ (κ : P.Model F) (κ' : P.Model F'), ∀ {a b : FreeMonoidalCategory P.gen₀}
      {f g : BinarySentence P.gen₁ a b} (p q : Paragraph P.gen₂ f g),
      κ.paragraph p = κ.paragraph q ↔ κ'.paragraph p = κ'.paragraph q := by
  obtain ⟨κ, -, -, -, hκ⟩ := h.exists_model
  obtain ⟨κ', -, -, -, hκ'⟩ := h'.exists_model
  exact ⟨κ, κ', fun p q => ⟨fun e => (hκ p q).1 e F' κ', fun e => (hκ' p q).1 e F κ⟩⟩

/-- In a free symmetric monoidal bicategory on the loop presentation, the generating
2-morphism `e` is not an identity: the model `loopModel true` separates the two paragraphs. -/
theorem IsFree.loop_gen_ne {F : SymMonBicat.{0, 0, 0}} (h : loop.IsFree F) :
    ∃ κ : loop.Model F, κ.paragraph loopPar ≠ κ.paragraph loopId := by
  obtain ⟨κ, -, -, -, hκ⟩ := h.exists_model
  refine ⟨κ, fun e => ?_⟩
  have := congrArg XCell₂.val ((hκ loopPar loopId).1 e xorSym (loopModel true))
  exact Bool.noConfusion this

/-- In a free symmetric monoidal bicategory on the killed loop presentation, the generating
2-morphism `e` is an identity, whatever the model exhibiting it as free. -/
theorem IsFree.killedLoop_gen_eq {F : SymMonBicat.{0, 0, 0}} (h : killedLoop.IsFree F) :
    ∃ κ : killedLoop.Model F, κ.paragraph loopPar = κ.paragraph loopId :=
  h.exists_model.elim fun κ _ => ⟨κ, killedLoop_paragraph_eq κ⟩

/-- A free symmetric monoidal bicategory on the loop presentation is not free on the killed
loop presentation under a model with the same values: the killed loop presentation identifies
`e` with the identity, which the loop presentation does not. -/
theorem IsFree.loop_not_killed {F : SymMonBicat.{0, 0, 0}} (h : loop.IsFree F) :
    ∃ κ : loop.Model F, ¬ ∀ {a b : FreeMonoidalCategory PEmpty.{1}}
      {f g : BinarySentence (fun _ _ : FreeMonoidalCategory PEmpty.{1} => PEmpty.{1}) a b}
      (r s : Paragraph LoopGen f g), LoopRel r s → κ.paragraph r = κ.paragraph s := by
  obtain ⟨κ, hκ⟩ := IsFree.loop_gen_ne h
  exact ⟨κ, fun H => hκ (H _ _ LoopRel.kill)⟩

/-- The real example: for every presentation `P`, the symmetric monoidal bicategory of binary
words, binary sentences and classes of paragraphs under the finest admissible congruence
containing the relations of `P` is free on `P`. -/
theorem isFree_freeQuotient (P : SymmetricMonoidalPresentation.{u}) : P.IsFree P.freeQuotient :=
  P.isFree_freeQuotient

/-- The relations among which that of `F(P)` is the finest are those with the rules of
Schommer-Pries, Definition 2.73, that contain the relations of `P`: the congruences on paragraphs
for which the classes of the structure symbols are natural, invertible and satisfy the axioms of a
symmetric monoidal bicategory. -/
theorem exists_isSyntactic_iff (P : SymmetricMonoidalPresentation.{u})
    (r : SymmetricMonoidalComputad.ParRel P.toSymmetricMonoidalComputad) :
    (∃ F : SymMonBicat.{u, u, u}, P.IsSyntactic F r) ↔
      SymmetricMonoidalComputad.IsAdmissible r ∧
        ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
          (p q : Paragraph P.gen₂ f g), P.rel p q → r p q := by
  refine ⟨?_, fun h => ⟨_, P.isSyntactic_quotient h.1 h.2⟩⟩
  rintro ⟨F, κ, j, θ, -, -, -, h⟩
  obtain rfl : r = κ.ker := by
    funext a b f g p q
    exact propext ((h p q).symm.trans ((cancel_epi _).trans (cancel_mono _)))
  exact ⟨κ.isAdmissible_ker, fun _ _ _ _ _ _ => κ.ker_of_rel⟩

/-- A symmetric monoidal bicategory is free on `P` exactly when it consists of the binary words, the
binary sentences and the classes of paragraphs under the relation that the rules of Definition 2.73
and the relations of `P` generate. -/
theorem isFree_iff_isSyntactic_freeRel (P : SymmetricMonoidalPresentation.{u})
    (F : SymMonBicat.{u, u, u}) : P.IsFree F ↔ P.IsSyntactic F P.freeRel := by
  have key : ∀ {F' : SymMonBicat.{u, u, u}}
      {r : SymmetricMonoidalComputad.ParRel P.toSymmetricMonoidalComputad},
      P.IsSyntactic F' r → ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
        (p q : Paragraph P.gen₂ f g), P.freeRel p q → r p q := fun hr _ _ _ _ p q h =>
    have hr' := (exists_isSyntactic_iff P _).1 ⟨_, hr⟩
    (P.freeRel_iff p q).1 h _ hr'.1 hr'.2
  refine ⟨?_, fun h => ⟨_, h, fun _ _ h' => key h'⟩⟩
  rintro ⟨r, hr, h⟩
  obtain rfl : r = P.freeRel := by
    funext a b f g p q
    exact propext ⟨h _ _ (P.isSyntactic_quotient P.isAdmissible_freeRel
      fun _ _ _ _ _ _ => P.freeRel_of_rel) p q, key hr p q⟩
  exact hr

/-- The symmetric monoidal bicategory of the ordered monoid of natural numbers under addition: any
two parallel 2-morphisms are equal. -/
abbrev thinSym : SymMonBicat.{0, 0, 0} where
  carrier := LocallyDiscrete ℕ
  monoidal := ThinModel.monoidal ℕ
  sylleptic := (ThinModel.symmetric ℕ).toSyllepticMonoidalBicategory
  isSymmetric := (ThinModel.symmetric ℕ).symmetric

/-- The model of the loop presentation in `thinSym`. -/
def thinLoop : loop.Model thinSym where
  obj := PEmpty.elim
  hom := fun x => x.elim
  hom₂ := fun _ => (ThinModel.thinIso _ _).hom
  rel_eq := fun _ _ h => h.elim

/-- The relation has to be the finest one: identifying all parallel paragraphs of the loop
presentation also gives a symmetric monoidal bicategory of words, sentences and classes of
paragraphs, which is not free, since its 2-morphism `e` is an identity. -/
theorem exists_isSyntactic_and_not_isFree : ∃ F : SymMonBicat.{0, 0, 0},
    (∃ r, loop.IsSyntactic F r) ∧ ¬ loop.IsFree F := by
  refine ⟨_, ⟨_, loop.isSyntactic_quotient thinLoop.isAdmissible_ker fun _ _ _ _ _ _ h => h.elim⟩,
    fun h => ?_⟩
  obtain ⟨κ, hκ⟩ := IsFree.loop_gen_ne h
  refine hκ ?_
  generalize κ.paragraph loopPar = η, κ.paragraph loopId = θ
  induction η using Quot.ind
  induction θ using Quot.ind
  exact Quot.sound (Subsingleton.elim (thinLoop.paragraph _) _)

/-- The value of a paragraph with `I_u*` read as `j u` is found step by step: it is the evaluation
that takes `I_u*` to `j u` and its unit and counit to those that `θ u` gives. -/
theorem paragraphWith_eq_evalParagraphWith {P : SymmetricMonoidalPresentation.{u}}
    {N : SymMonBicat.{u, u, u}} (κ : P.Model N)
    (j : ∀ a : FreeMonoidalCategory P.gen₀, κ.word a ⟶ κ.word a)
    (θ : ∀ a : FreeMonoidalCategory P.gen₀, 𝟙 (κ.word a) ≅ j a)
    {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p : Paragraph P.gen₂ f g) :
    κ.paragraphWith j θ p = N.evalParagraphWith κ.obj j θ κ.hom
      (fun e => κ.paragraphWith j θ (.single (.word (.gen e)))) p := by
  have h : @SymMonBicat.canonicalValue N _ κ.obj j θ _ κ.hom _
      (fun e => κ.paragraphWith j θ (.single (.word (.gen e)))) = @κ.hom₂ := by
    funext a b f g e
    simp [SymMonBicat.canonicalValue, SymmetricMonoidalPresentation.Model.paragraphWith,
      SymmetricMonoidalPresentation.Model.paragraph, SymMonBicat.evalParagraphOf,
      SymMonBicat.evalAtomOf]
  rw [N.evalParagraphWith_eq_conj κ.obj j θ κ.hom, h]
  rfl

/-- The objects of the syntactic bicategory of a presentation are the binary words, and its
1-morphisms the binary sentences. -/
theorem freeQuotient_carrier (P : SymmetricMonoidalPresentation.{u}) :
    P.freeQuotient.carrier = FreeMonoidalCategory P.gen₀ ∧
      ∀ a b : P.freeQuotient.carrier, (a ⟶ b) = BinarySentence P.gen₁ a b :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Every presentation has a free symmetric monoidal bicategory. -/
theorem exists_isFree (P : SymmetricMonoidalPresentation.{u}) :
    ∃ F : SymMonBicat.{u, u, u}, P.IsFree F :=
  P.exists_isFree

/-- The loop presentation has a free symmetric monoidal bicategory, and in it the generating
2-morphism `e` is not an identity. -/
theorem exists_isFree_loop_gen_ne :
    ∃ F : SymMonBicat.{0, 0, 0}, loop.IsFree F ∧
      ∃ κ : loop.Model F, κ.paragraph loopPar ≠ κ.paragraph loopId :=
  ⟨loop.freeQuotient, loop.isFree_freeQuotient, IsFree.loop_gen_ne loop.isFree_freeQuotient⟩

/-- The killed loop presentation has a free symmetric monoidal bicategory, and in it the
generating 2-morphism `e` is an identity. -/
theorem exists_isFree_killedLoop_gen_eq :
    ∃ F : SymMonBicat.{0, 0, 0}, killedLoop.IsFree F ∧
      ∃ κ : killedLoop.Model F, κ.paragraph loopPar = κ.paragraph loopId :=
  ⟨killedLoop.freeQuotient, killedLoop.isFree_freeQuotient,
    IsFree.killedLoop_gen_eq killedLoop.isFree_freeQuotient⟩

/-- In a free symmetric monoidal bicategory the 2-morphisms between two sentences, the formal
inverses of identities being 1-morphisms of their own, are the values of paragraphs computed symbol
by symbol from values of the generators, and two of these are equal exactly when they are equal
in every model. -/
theorem IsFree.exists_stepwise_values {P : SymmetricMonoidalPresentation.{u}}
    {F : SymMonBicat.{u, u, u}} (h : P.IsFree F) :
    ∃ (o : P.gen₀ → F.carrier)
      (j : ∀ a : FreeMonoidalCategory P.gen₀, F.evalWord o a ⟶ F.evalWord o a)
      (θ : ∀ a : FreeMonoidalCategory P.gen₀, 𝟙 (F.evalWord o a) ≅ j a)
      (m : ∀ {a b : FreeMonoidalCategory P.gen₀},
        P.gen₁ a b → (F.evalWord o a ⟶ F.evalWord o b))
      (t : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}, P.gen₂ f g →
        (F.evalSentenceWith o j m f ⟶ F.evalSentenceWith o j m g)),
      (∀ {a b : FreeMonoidalCategory P.gen₀} (f g : BinarySentence P.gen₁ a b),
        Function.Surjective fun p : Paragraph P.gen₂ f g => F.evalParagraphWith o j θ m t p) ∧
      ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
        (p q : Paragraph P.gen₂ f g),
        F.evalParagraphWith o j θ m t p = F.evalParagraphWith o j θ m t q ↔
          ∀ (N : SymMonBicat.{u, u, u}) (φ : P.Model N), φ.paragraph p = φ.paragraph q := by
  obtain ⟨o, j, θ, m, t, -, -, hs, hi⟩ := h.exists_values
  exact ⟨o, j, θ, m, t, hs, hi⟩

/-- A free symmetric monoidal bicategory on `P` has the universal property on objects: the
values of the binary words under any model factor uniquely through its objects. -/
theorem IsFree.exists_unique_lift₀ {P : SymmetricMonoidalPresentation.{u}}
    {F : SymMonBicat.{u, u, u}} (h : P.IsFree F) :
    ∃ κ : P.Model F, ∀ (N : SymMonBicat.{u, u, u}) (φ : P.Model N),
      ∃! e : F.carrier → N.carrier,
        ∀ a : FreeMonoidalCategory P.gen₀, e (κ.word a) = φ.word a := by
  obtain ⟨κ, hw, -⟩ := h.exists_model
  refine ⟨κ, fun N φ => ⟨fun x => φ.word (Function.surjInv hw.2 x), fun a => ?_, fun e he => ?_⟩⟩
  · exact congrArg φ.word (hw.1 (Function.surjInv_eq hw.2 (κ.word a)))
  · funext x
    obtain ⟨a, rfl⟩ := hw.2 x
    exact (he a).trans (congrArg φ.word (hw.1 (Function.surjInv_eq hw.2 (κ.word a)))).symm

/-- A free symmetric monoidal bicategory on `P` has the universal property on 1-morphisms:
the values of the binary sentences under any model factor uniquely through its 1-morphisms
between the values of two binary words. -/
theorem IsFree.exists_unique_lift₁ {P : SymmetricMonoidalPresentation.{u}}
    {F : SymMonBicat.{u, u, u}} (h : P.IsFree F) :
    ∃ (o : P.gen₀ → F.carrier)
      (j : ∀ a : FreeMonoidalCategory P.gen₀, F.evalWord o a ⟶ F.evalWord o a)
      (m : ∀ {a b : FreeMonoidalCategory P.gen₀},
        P.gen₁ a b → (F.evalWord o a ⟶ F.evalWord o b)),
      Function.Bijective (F.evalWord o) ∧
      ∀ (N : SymMonBicat.{u, u, u}) (φ : P.Model N) (a b : FreeMonoidalCategory P.gen₀),
        ∃! L : (F.evalWord o a ⟶ F.evalWord o b) → (φ.word a ⟶ φ.word b),
          ∀ f : BinarySentence P.gen₁ a b,
            L (F.evalSentenceWith o j m f) = φ.sentence f := by
  obtain ⟨o, j, θ, m, t, hw, hs, -⟩ := SymmetricMonoidalPresentation.IsFree.exists_values h
  refine ⟨o, j, m, hw, fun N φ a b => ⟨fun x => φ.sentence (Function.surjInv (hs a b).2 x),
    fun f => ?_, fun L hL => ?_⟩⟩
  · exact congrArg (fun f => φ.sentence f)
      ((hs a b).1 (Function.surjInv_eq (hs a b).2 (F.evalSentenceWith o j m f)))
  · funext x
    obtain ⟨f, rfl⟩ := (hs a b).2 x
    exact (hL f).trans (congrArg (fun f => φ.sentence f)
      ((hs a b).1 (Function.surjInv_eq (hs a b).2 (F.evalSentenceWith o j m f)))).symm

/-- A free symmetric monoidal bicategory on `P` has the universal property on 2-morphisms:
every model of `P` factors through the model exhibiting it as free, by a unique map on the
2-morphisms between the values of two binary sentences. -/
theorem IsFree.exists_unique_lift₂ {P : SymmetricMonoidalPresentation.{u}}
    {F : SymMonBicat.{u, u, u}} (h : P.IsFree F) :
    ∃ κ : P.Model F, ∀ (N : SymMonBicat.{u, u, u}) (φ : P.Model N)
      {a b : FreeMonoidalCategory P.gen₀} (f g : BinarySentence P.gen₁ a b),
      ∃! L : (κ.sentence f ⟶ κ.sentence g) → (φ.sentence f ⟶ φ.sentence g),
        ∀ p : Paragraph P.gen₂ f g, L (κ.paragraph p) = φ.paragraph p := by
  obtain ⟨κ, -, -, hs, hκ⟩ := h.exists_model
  refine ⟨κ, fun N φ a b f g => ?_⟩
  refine ⟨fun x => φ.paragraph (Function.surjInv (hs f g) x), fun p => ?_, fun L hL => ?_⟩
  · exact (hκ _ p).1 (Function.surjInv_eq (hs f g) (κ.paragraph p)) N φ
  · funext x
    obtain ⟨p, rfl⟩ := hs f g x
    exact (hL p).trans ((hκ _ p).1 (Function.surjInv_eq (hs f g) (κ.paragraph p)) N φ).symm

/-- Under every model, and so in every free symmetric monoidal bicategory, the paragraph
`x⁻¹ ∘ x` of a structure symbol `x` of Table 2.5 followed by its formal inverse has the value
of the identity paragraph. -/
theorem Model.paragraph_symInv_comp_sym {P : SymmetricMonoidalPresentation.{u}}
    {N : SymMonBicat.{u, u, u}} (φ : P.Model N) {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (x : BinaryWord₂.Symbol P.gen₁ f g) :
    φ.paragraph (.cons (.word (.symInv x)) (.single (.word (.sym x)))) =
      φ.paragraph (.single (.word (.sym (.id f)))) :=
  Iso.hom_inv_id _

/-- It does not matter how the formal inverses `I_u*` of the identity symbols are read: in a free
symmetric monoidal bicategory two paragraphs are equal exactly when they have the same value for all
values of the generators, and all adjoint inverses `j u` of the identities with units `η u` and
counits `ε u` as the values of `I_u*`, for which the relations hold. -/
theorem IsFree.exists_eq_iff_forall_adjoint {P : SymmetricMonoidalPresentation.{u}}
    {F : SymMonBicat.{u, u, u}} (h : P.IsFree F) :
    ∃ κ : P.Model F, ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
      (p q : Paragraph P.gen₂ f g), κ.paragraph p = κ.paragraph q ↔
        ∀ (N : SymMonBicat.{u, u, u}) (o : P.gen₀ → N.carrier)
          (j : ∀ a : FreeMonoidalCategory P.gen₀, N.evalWord o a ⟶ N.evalWord o a)
          (η : ∀ a, 𝟙 (N.evalWord o a) ≅ 𝟙 (N.evalWord o a) ≫ j a)
          (ε : ∀ a, j a ≫ 𝟙 (N.evalWord o a) ≅ 𝟙 (N.evalWord o a))
          (_ : ∀ a, leftZigzagIso (η a) (ε a) =
            λ_ (𝟙 (N.evalWord o a)) ≪≫ (ρ_ (𝟙 (N.evalWord o a))).symm)
          (m : ∀ {a b : FreeMonoidalCategory P.gen₀}, P.gen₁ a b →
            (N.evalWord o a ⟶ N.evalWord o b))
          (t : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b},
            P.gen₂ f g → (N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g)),
          (∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
            (r s : Paragraph P.gen₂ f g), P.rel r s →
              N.evalParagraphOf o j m (N.evalSymbol₂Adj o η ε m) t r =
                N.evalParagraphOf o j m (N.evalSymbol₂Adj o η ε m) t s) →
          N.evalParagraphOf o j m (N.evalSymbol₂Adj o η ε m) t p =
            N.evalParagraphOf o j m (N.evalSymbol₂Adj o η ε m) t q := by
  obtain ⟨κ, -, -, -, hκ⟩ := h.exists_model
  exact ⟨κ, fun p q => (hκ p q).trans (P.forall_model_iff_forall_adjoint p q)⟩

/-- In a free symmetric monoidal bicategory the zigzag `I_u → I_u* ∘ I_u → I_u ∘ I_u* → I_u` of the
unit and the counit of `I_u*` is the identity: `I_u*` is an adjoint inverse of `I_u`. -/
theorem IsFree.exists_idZigzag_eq {P : SymmetricMonoidalPresentation.{u}}
    {F : SymMonBicat.{u, u, u}} (h : P.IsFree F) :
    ∃ κ : P.Model F, Function.Bijective κ.word ∧ ∀ a : FreeMonoidalCategory P.gen₀,
      κ.paragraph (Paragraph.idZigzag P.gen₂ a) = 𝟙 _ :=
  h.exists_model.elim fun κ hκ => ⟨κ, hκ.1, κ.paragraph_idZigzag⟩

/-- That zigzag is an identity by the adjunction alone: if `I_u*` is read as the identity with an
invertible unit and counit that satisfy no triangle identity, its value in `xorSym` is the
nontrivial 2-cell. -/
theorem exists_val_idZigzag_of_not_adjoint :
    ∃ (η : ∀ a, 𝟙 (xorSym.evalWord PEmpty.elim a) ≅ 𝟙 (xorSym.evalWord PEmpty.elim a) ≫ 𝟙 _)
      (ε : ∀ a, 𝟙 (xorSym.evalWord PEmpty.elim a) ≫ 𝟙 _ ≅ 𝟙 (xorSym.evalWord PEmpty.elim a)),
      ∀ a, XCell₂.val (xorSym.evalParagraphOf PEmpty.elim (fun _ => 𝟙 _) (fun x => PEmpty.elim x)
        (xorSym.evalSymbol₂Adj PEmpty.elim η ε fun x => PEmpty.elim x)
        (fun _ : LoopGen _ _ => XCell₂.mk false) (Paragraph.idZigzag LoopGen a)) = true :=
  ⟨fun _ => xiso _ _ true, fun _ => xiso _ _ false, fun _ => rfl⟩

/-- The cofibrancy theorem (Schommer-Pries, Proposition 2.77) forces the adjunction. It makes the
identity of `F(P)` equivalent to a homomorphism `K` that evaluates all symbols in `F(P)` and so
takes the zigzag of `I_x*` to an identity. Then the unit `η` and the counit `ε` of `j = I_x*`
satisfy the triangle identity. -/
theorem leftZigzagIso_eq_of_isEquivalentTo {F : SymMonBicat.{w, v, u}}
    {K : SymmetricMonoidalHomomorphism F F} (h : K.IsEquivalentTo (SymMonBicat.idHom F))
    {x : F.carrier} {j : x ⟶ x} (η : 𝟙 x ≅ 𝟙 x ≫ j) (ε : j ≫ 𝟙 x ≅ 𝟙 x)
    (hK : K.map₂ (η.hom ≫ (λ_ j).hom ≫ (ρ_ j).inv ≫ ε.hom) = 𝟙 _) :
    leftZigzagIso η ε = λ_ (𝟙 x) ≪≫ (ρ_ (𝟙 x)).symm :=
  h.leftZigzagIso_eq η ε hK

/-- A presentation of the oriented bordism bicategory needs the adjunction: if an inverse of the
identity of the unit object of `F` has a unit and a counit that do not satisfy the triangle
identity, then `F` is not equivalent to the bordism bicategory. -/
theorem not_isEquivalence_bordism {F : SymMonBicat.{w, v, u}} {n : ℕ}
    (H : SymmetricMonoidalHomomorphism F (BordismB.BordismBicat n))
    {j : F.monoidal.tensorUnit.unit ⟶ F.monoidal.tensorUnit.unit}
    (η : 𝟙 F.monoidal.tensorUnit.unit ≅ 𝟙 F.monoidal.tensorUnit.unit ≫ j)
    (ε : j ≫ 𝟙 F.monoidal.tensorUnit.unit ≅ 𝟙 F.monoidal.tensorUnit.unit)
    (h : leftZigzagIso η ε ≠ λ_ (𝟙 _) ≪≫ (ρ_ (𝟙 _)).symm) : ¬ H.IsEquivalence :=
  fun e => h (e.leftZigzagIso_eq_of_bordism η ε)

end CategoryTheory.Bicategory.FreeSymmetricSanity
