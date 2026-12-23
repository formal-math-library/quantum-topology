/-
The shifts of the values of binary words and sentences.
-/
import Canon.Lemmas.BordismPresentation.Signature.Shift.Passing
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval

/-!
# Shifts of words and sentences

Given monoids of loops on the values of the generating objects, the shifts of a word are the
tensor products of these loops, and those of a sentence are made of the shifts of the ends of its
words, horizontally composed and tensored as the sentence is.

* `BordismPresentation.Signature.wordShifts`, `sentenceShifts`: these sets.
* `BordismPresentation.Signature.IsLoopFamily`: the loops are closed under composition.
* `BordismPresentation.Signature.IsCarried`: every shift of a sentence is one at its source.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Signature

open Planar Set

section

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {g : a ⟶ b} {f : b ⟶ c}

/-- The horizontal composite of identities. -/
theorem hcomp_id : 𝟙 g ▷ f ≫ g ◁ 𝟙 f = 𝟙 (g ≫ f) := by simp

/-- Horizontal composition is compatible with vertical composition. -/
theorem hcomp_comp {g₀ g₁ : a ⟶ b} {f₀ f₁ : b ⟶ c} (x : g ⟶ g₀) (x' : g₀ ⟶ g₁) (y : f ⟶ f₀)
    (y' : f₀ ⟶ f₁) :
    (x ≫ x') ▷ f ≫ g₁ ◁ (y ≫ y') = (x ▷ f ≫ g₀ ◁ y) ≫ x' ▷ f₀ ≫ g₁ ◁ y' := by
  simp [whisker_exchange_assoc]

/-- A horizontal composite with an identity on the right. -/
theorem hcomp_id_right (x : g ⟶ g) : x ▷ f ≫ g ◁ 𝟙 f = x ▷ f := by simp

/-- A horizontal composite with an identity on the left. -/
theorem hcomp_id_left (y : f ⟶ f) : 𝟙 g ▷ f ≫ g ◁ y = g ◁ y := by simp

end

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}} (φ : P.Model N)
  (L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x)))

/-- A family of sets of loops each of which contains the identity and is closed under
composition. -/
structure IsLoopFamily : Prop where
  id_mem : ∀ x, 𝟙 _ ∈ L x
  comp_mem : ∀ x, ∀ ℓ ∈ L x, ∀ ℓ' ∈ L x, ℓ ≫ ℓ' ∈ L x

/-- The shifts of a word: tensor products of the given loops. -/
def wordShifts : ∀ a : FreeMonoidalCategory P.gen₀, Set (𝟙 (φ.word a) ⟶ 𝟙 (φ.word a))
  | .of x => L x
  | .unit => {𝟙 _}
  | .tensor a b => image2 (fun x y => pairLoop N.monoidal.toTensorAssociator x y)
      (wordShifts a) (wordShifts b)

/-- The shifts of a sentence: of its words at their ends, composed and tensored as it is. -/
def sentenceShifts : ∀ {a b : FreeMonoidalCategory P.gen₀} (f : BinarySentence P.gen₁ a b),
    Set (φ.sentence f ⟶ φ.sentence f)
  | a, b, .word _ => image2 (fun x y => inLoop x _ ≫ outLoop _ y)
      (wordShifts φ L a) (wordShifts φ L b)
  | _, _, .comp f g => image2 (fun y x => x ▷ φ.sentence f ≫ φ.sentence g ◁ y)
      (sentenceShifts f) (sentenceShifts g)
  | _, _, .tensor f g => image2 (fun x y => tensorMap₂ N.monoidal.tensor x y)
      (sentenceShifts f) (sentenceShifts g)

variable {φ L} (hL : IsLoopFamily φ L)
include hL

theorem id_mem_wordShifts : ∀ a, 𝟙 _ ∈ wordShifts φ L a
  | .of x => hL.id_mem x
  | .unit => mem_singleton _
  | .tensor a b => ⟨_, id_mem_wordShifts a, _, id_mem_wordShifts b, pairLoop_id _⟩

theorem comp_mem_wordShifts : ∀ a, ∀ ℓ ∈ wordShifts φ L a, ∀ ℓ' ∈ wordShifts φ L a,
    ℓ ≫ ℓ' ∈ wordShifts φ L a
  | .of x => hL.comp_mem x
  | .unit => by rintro _ rfl _ rfl; exact Category.id_comp _
  | .tensor a b => by
    rintro _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩
    exact ⟨_, comp_mem_wordShifts a x hx x' hx', _, comp_mem_wordShifts b y hy y' hy',
      pairLoop_comp _ _ _ _ _⟩

theorem id_mem_sentenceShifts : ∀ {a b} (f : BinarySentence P.gen₁ a b),
    𝟙 _ ∈ sentenceShifts φ L f
  | a, b, .word _ => ⟨_, id_mem_wordShifts hL a, _, id_mem_wordShifts hL b, by
      simp [inLoop_id, outLoop_id]⟩
  | _, _, .comp f g => ⟨_, id_mem_sentenceShifts f, _, id_mem_sentenceShifts g, hcomp_id⟩
  | _, _, .tensor f g => ⟨_, id_mem_sentenceShifts f, _, id_mem_sentenceShifts g,
      tensorMap₂_id _ _ _⟩

theorem comp_mem_sentenceShifts : ∀ {a b} (f : BinarySentence P.gen₁ a b),
    ∀ ℓ ∈ sentenceShifts φ L f, ∀ ℓ' ∈ sentenceShifts φ L f, ℓ ≫ ℓ' ∈ sentenceShifts φ L f
  | a, b, .word _ => by
    rintro _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩
    refine ⟨_, comp_mem_wordShifts hL a x hx x' hx', _, comp_mem_wordShifts hL b y hy y' hy', ?_⟩
    dsimp only
    rw [inLoop_comp, outLoop_comp, Category.assoc, Category.assoc,
      inLoop_natural_assoc x' (outLoop _ y) _]
  | _, _, .comp f g => by
    rintro _ ⟨y, hy, x, hx, rfl⟩ _ ⟨y', hy', x', hx', rfl⟩
    refine ⟨_, comp_mem_sentenceShifts f y hy y' hy', _, comp_mem_sentenceShifts g x hx x' hx', ?_⟩
    exact hcomp_comp x x' y y'
  | _, _, .tensor f g => by
    rintro _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩
    exact ⟨_, comp_mem_sentenceShifts f x hx x' hx', _, comp_mem_sentenceShifts g y hy y' hy',
      tensorMap₂_comp _ _ _ _ _⟩

theorem inLoop_mem : ∀ {a b} (f : BinarySentence P.gen₁ a b), ∀ x ∈ wordShifts φ L a,
    inLoop x (φ.sentence f) ∈ sentenceShifts φ L f
  | _, b, .word _, x, hx => ⟨x, hx, _, id_mem_wordShifts hL b, by simp [outLoop_id]⟩
  | _, _, .comp f g, x, hx => ⟨_, id_mem_sentenceShifts hL f, _, inLoop_mem g x hx, by
      change _ = inLoop x (φ.sentence g ≫ φ.sentence f)
      rw [inLoop_comp₁]; exact hcomp_id_right _⟩
  | _, _, .tensor f g, _, ⟨x, hx, y, hy, e⟩ => ⟨_, inLoop_mem f x hx, _, inLoop_mem g y hy, by
      subst e
      exact tensorMap₂_inLoop _ _ _ _ _⟩

theorem outLoop_mem : ∀ {a b} (f : BinarySentence P.gen₁ a b), ∀ y ∈ wordShifts φ L b,
    outLoop (φ.sentence f) y ∈ sentenceShifts φ L f
  | a, _, .word _, y, hy => ⟨_, id_mem_wordShifts hL a, y, hy, by simp [inLoop_id]⟩
  | _, _, .comp f g, y, hy => ⟨_, outLoop_mem f y hy, _, id_mem_sentenceShifts hL g, by
      change _ = outLoop (φ.sentence g ≫ φ.sentence f) y
      rw [outLoop_comp₂]; exact hcomp_id_left _⟩
  | _, _, .tensor f g, _, ⟨x, hx, y, hy, e⟩ => ⟨_, outLoop_mem f x hx, _, outLoop_mem g y hy, by
      subst e
      exact tensorMap₂_outLoop _ _ _ _ _⟩

omit hL

variable (φ L) in
/-- Every shift of the sentence is a loop at its source. -/
def IsCarried {a b : FreeMonoidalCategory P.gen₀} (f : BinarySentence P.gen₁ a b) : Prop :=
  ∀ ℓ ∈ sentenceShifts φ L f, ∃ x ∈ wordShifts φ L a, inLoop x (φ.sentence f) = ℓ

include hL

/-- A sentence of one word is carried if the loops at its target pass it. -/
theorem isCarried_word {a b : FreeMonoidalCategory P.gen₀} {w : BinaryWord₁ P.gen₁ a b}
    (h : ∀ y ∈ wordShifts φ L b, ∃ x ∈ wordShifts φ L a,
      inLoop x (φ.sentence (.word w)) = outLoop (φ.sentence (.word w)) y) :
    IsCarried φ L (.word w) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨x', hx', e⟩ := h y hy
  exact ⟨_, comp_mem_wordShifts hL a x hx x' hx', by rw [inLoop_comp, e]⟩

theorem isCarried_comp {a b c : FreeMonoidalCategory P.gen₀} {f : BinarySentence P.gen₁ b c}
    {g : BinarySentence P.gen₁ a b} (hf : IsCarried φ L f) (hg : IsCarried φ L g) :
    IsCarried φ L (f.comp g) := by
  rintro _ ⟨y, hy, x, hx, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hf y hy
  obtain ⟨x, hx', rfl⟩ := hg x hx
  obtain ⟨z', hz', e⟩ := hg _ (outLoop_mem hL g z hz)
  refine ⟨_, comp_mem_wordShifts hL a x hx' z' hz', ?_⟩
  change inLoop _ (φ.sentence g ≫ φ.sentence f) = _
  dsimp only
  rw [inLoop_comp₁, inLoop_comp, comp_whiskerRight, e, outLoop_whiskerRight]
  rfl

omit hL in
theorem isCarried_tensor {a b a' b' : FreeMonoidalCategory P.gen₀}
    {f : BinarySentence P.gen₁ a b} {g : BinarySentence P.gen₁ a' b'} (hf : IsCarried φ L f)
    (hg : IsCarried φ L g) : IsCarried φ L (f.tensor g) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨x, hx', rfl⟩ := hf x hx
  obtain ⟨y, hy', rfl⟩ := hg y hy
  exact ⟨_, ⟨x, hx', y, hy', rfl⟩, (tensorMap₂_inLoop _ _ _ _ _).symm⟩

/-- The structure 1-cells and their formal inverses are carried. -/
theorem isCarried_sym {a b : FreeMonoidalCategory P.gen₀} (s : BinaryWord₁.Symbol P.gen₀ a b) :
    IsCarried φ L (.word (.sym s)) ∧ IsCarried φ L (.word (.symInv s)) := by
  have key : ∀ y ∈ wordShifts φ L b, ∃ x ∈ wordShifts φ L a,
      inLoop x (N.evalSymbolHom φ.obj s) = outLoop (N.evalSymbolHom φ.obj s) y := by
    intro y hy
    cases s with
    | id a => exact ⟨y, hy, (outLoop_one y).symm⟩
    | assoc a b c =>
      obtain ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩ := hy
      exact ⟨_, ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩, inLoop_assocApp _ x y z⟩
    | leftUnitor a => exact ⟨_, ⟨_, mem_singleton _, y, hy, rfl⟩, inLoop_lApp y⟩
    | rightUnitor a =>
      obtain ⟨x, hx, _, rfl, rfl⟩ := hy
      exact ⟨x, hx, inLoop_of_inverse (N.monoidal.tensorUnit.rightUnitor.unitAppIso _)
        (N.monoidal.tensorUnit.rightUnitor.counitAppIso _) (inLoop_rightUnit x)⟩
    | braid a b =>
      obtain ⟨y, hy, x, hx, rfl⟩ := hy
      exact ⟨_, ⟨x, hx, y, hy, rfl⟩, inLoop_bApp _ _ x y⟩
  have key' : ∀ x ∈ wordShifts φ L a, ∃ y ∈ wordShifts φ L b,
      inLoop x (N.evalSymbolHom φ.obj s) = outLoop (N.evalSymbolHom φ.obj s) y := by
    intro x hx
    cases s with
    | id a => exact ⟨x, hx, (outLoop_one x).symm⟩
    | assoc a b c =>
      obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩ := hx
      exact ⟨_, ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩, inLoop_assocApp _ x y z⟩
    | leftUnitor a =>
      obtain ⟨_, rfl, y, hy, rfl⟩ := hx
      exact ⟨y, hy, inLoop_lApp y⟩
    | rightUnitor a =>
      exact ⟨_, ⟨x, hx, _, mem_singleton _, rfl⟩,
        inLoop_of_inverse (N.monoidal.tensorUnit.rightUnitor.unitAppIso _)
          (N.monoidal.tensorUnit.rightUnitor.counitAppIso _) (inLoop_rightUnit x)⟩
    | braid a b =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hx
      exact ⟨_, ⟨y, hy, x, hx, rfl⟩, inLoop_bApp _ _ x y⟩
  refine ⟨isCarried_word hL key, isCarried_word hL fun x hx => ?_⟩
  obtain ⟨y, hy, e⟩ := key' x hx
  exact ⟨y, hy, inLoop_of_inverse (N.evalSymbolUnit φ.obj _ (fun _ => Iso.refl _) s)
    (N.evalSymbolCounit φ.obj _ (fun _ => Iso.refl _) s) e⟩

/-- Every shift of a carried sentence commutes with every 2-cell to a carried sentence with the
same ends. -/
theorem conj_mem_of_isCarried {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (hf : IsCarried φ L f) (e : φ.sentence f ≅ φ.sentence g)
    {ℓ : φ.sentence f ⟶ φ.sentence f} (hℓ : ℓ ∈ sentenceShifts φ L f) :
    e.inv ≫ ℓ ≫ e.hom ∈ sentenceShifts φ L g := by
  obtain ⟨x, hx, rfl⟩ := hf ℓ hℓ
  rw [inLoop_natural, Iso.inv_hom_id_assoc]
  exact inLoop_mem hL g x hx

end BordismPresentation.Signature
