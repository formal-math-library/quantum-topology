/-
The shifts of paragraphs.
-/
import Canon.Lemmas.BordismPresentation.Signature.Shift.Symbols

/-!
# Shifts of paragraphs

The shifts of a paragraph are its values with shifts inserted at the two ends of each of its
words, composed as the paragraph is.  They absorb the shifts of its ends.

* `BordismPresentation.Signature.paragraphShifts`, `atomShifts`: these sets.
* `BordismPresentation.Signature.paragraphShifts_append`: those of a concatenation.
* `BordismPresentation.Signature.comp_mem_paragraphShifts_left`, `_right`: absorption.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Signature

open Planar Set

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}} (φ : P.Model N)
  (L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x)))

mutual

/-- The shifts of a paragraph. -/
def paragraphShifts : {a b : FreeMonoidalCategory P.gen₀} → {f g : BinarySentence P.gen₁ a b} →
    Paragraph P.gen₂ f g → Set (φ.sentence f ⟶ φ.sentence g)
  | _, _, _, _, .single x => atomShifts x
  | _, _, _, _, .cons x p => image2 (fun v w => v ≫ w) (paragraphShifts p) (atomShifts x)

/-- The shifts of an atom: of a word, its value between shifts of its ends. -/
def atomShifts : {a b : FreeMonoidalCategory P.gen₀} → {f g : BinarySentence P.gen₁ a b} →
    Paragraph.Atom P.gen₂ f g → Set (φ.sentence f ⟶ φ.sentence g)
  | _, _, f, g, .word e => image2 (fun l m => l ≫ φ.paragraph (.single (.word e)) ≫ m)
      (sentenceShifts φ L f) (sentenceShifts φ L g)
  | _, _, _, _, .hcomp p p' => image2 (fun v v' => v' ▷ _ ≫ _ ◁ v)
      (paragraphShifts p) (paragraphShifts p')
  | _, _, _, _, .tensor p p' => image2 (fun v v' => tensorMap₂ N.monoidal.tensor v v')
      (paragraphShifts p) (paragraphShifts p')

end

variable {φ L}

/-- The shifts of a concatenation are the composites of the shifts. -/
theorem paragraphShifts_append : ∀ {a b : FreeMonoidalCategory P.gen₀}
    {f g h : BinarySentence P.gen₁ a b} (p : Paragraph P.gen₂ g h) (q : Paragraph P.gen₂ f g),
    paragraphShifts φ L (p.append q) =
      image2 (fun v w => v ≫ w) (paragraphShifts φ L q) (paragraphShifts φ L p)
  | _, _, _, _, _, .single x, q => by simp [Paragraph.append, paragraphShifts]
  | _, _, _, _, _, .cons x p, q => by
    simp only [Paragraph.append, paragraphShifts, paragraphShifts_append p q]
    exact image2_assoc fun _ _ _ => Category.assoc _ _ _

variable (hL : IsLoopFamily φ L)
include hL

mutual

theorem paragraph_mem_paragraphShifts : {a b : FreeMonoidalCategory P.gen₀} →
    {f g : BinarySentence P.gen₁ a b} → (p : Paragraph P.gen₂ f g) →
    φ.paragraph p ∈ paragraphShifts φ L p
  | _, _, _, _, .single x => atom_mem_atomShifts x
  | _, _, _, _, .cons x p => by
    rw [paragraphShifts]
    exact ⟨_, paragraph_mem_paragraphShifts p, _, atom_mem_atomShifts x, rfl⟩

theorem atom_mem_atomShifts : {a b : FreeMonoidalCategory P.gen₀} →
    {f g : BinarySentence P.gen₁ a b} → (x : Paragraph.Atom P.gen₂ f g) →
    φ.paragraph (.single x) ∈ atomShifts φ L x
  | _, _, f, g, .word e => by
    rw [atomShifts]
    exact ⟨_, id_mem_sentenceShifts hL f, _, id_mem_sentenceShifts hL g,
      (Category.id_comp _).trans (Category.comp_id _)⟩
  | _, _, _, _, .hcomp p p' => by
    rw [atomShifts]
    exact ⟨_, paragraph_mem_paragraphShifts p, _, paragraph_mem_paragraphShifts p', rfl⟩
  | _, _, _, _, .tensor p p' => by
    rw [atomShifts]
    exact ⟨_, paragraph_mem_paragraphShifts p, _, paragraph_mem_paragraphShifts p', rfl⟩

end

mutual

theorem comp_mem_paragraphShifts_left : {a b : FreeMonoidalCategory P.gen₀} →
    {f g : BinarySentence P.gen₁ a b} → (p : Paragraph P.gen₂ f g) →
    ∀ l ∈ sentenceShifts φ L f, ∀ v ∈ paragraphShifts φ L p, l ≫ v ∈ paragraphShifts φ L p
  | _, _, _, _, .single x => by
    rw [paragraphShifts]
    exact comp_mem_atomShifts_left x
  | _, _, _, _, .cons x p => by
    rw [paragraphShifts]
    rintro l hl _ ⟨v, hv, w, hw, rfl⟩
    exact ⟨_, comp_mem_paragraphShifts_left p l hl v hv, w, hw, Category.assoc _ _ _⟩

theorem comp_mem_atomShifts_left : {a b : FreeMonoidalCategory P.gen₀} →
    {f g : BinarySentence P.gen₁ a b} → (x : Paragraph.Atom P.gen₂ f g) →
    ∀ l ∈ sentenceShifts φ L f, ∀ v ∈ atomShifts φ L x, l ≫ v ∈ atomShifts φ L x
  | _, _, _, _, .word e => by
    rw [atomShifts]
    rintro l hl _ ⟨l', hl', m, hm, rfl⟩
    exact ⟨_, comp_mem_sentenceShifts hL _ l hl l' hl', m, hm, Category.assoc _ _ _⟩
  | _, _, _, _, .hcomp p p' => by
    rw [atomShifts]
    rintro _ ⟨y, hy, x, hx, rfl⟩ _ ⟨v, hv, v', hv', rfl⟩
    exact ⟨_, comp_mem_paragraphShifts_left p y hy v hv, _,
      comp_mem_paragraphShifts_left p' x hx v' hv', hcomp_comp x v' y v⟩
  | _, _, _, _, .tensor p p' => by
    rw [atomShifts]
    rintro _ ⟨x, hx, y, hy, rfl⟩ _ ⟨v, hv, v', hv', rfl⟩
    exact ⟨_, comp_mem_paragraphShifts_left p x hx v hv, _,
      comp_mem_paragraphShifts_left p' y hy v' hv', tensorMap₂_comp _ _ _ _ _⟩

end

mutual

theorem comp_mem_paragraphShifts_right : {a b : FreeMonoidalCategory P.gen₀} →
    {f g : BinarySentence P.gen₁ a b} → (p : Paragraph P.gen₂ f g) →
    ∀ v ∈ paragraphShifts φ L p, ∀ m ∈ sentenceShifts φ L g, v ≫ m ∈ paragraphShifts φ L p
  | _, _, _, _, .single x => by
    rw [paragraphShifts]
    exact comp_mem_atomShifts_right x
  | _, _, _, _, .cons x p => by
    rw [paragraphShifts]
    rintro _ ⟨v, hv, w, hw, rfl⟩ m hm
    exact ⟨v, hv, _, comp_mem_atomShifts_right x w hw m hm, (Category.assoc _ _ _).symm⟩

theorem comp_mem_atomShifts_right : {a b : FreeMonoidalCategory P.gen₀} →
    {f g : BinarySentence P.gen₁ a b} → (x : Paragraph.Atom P.gen₂ f g) →
    ∀ v ∈ atomShifts φ L x, ∀ m ∈ sentenceShifts φ L g, v ≫ m ∈ atomShifts φ L x
  | _, _, _, _, .word e => by
    rw [atomShifts]
    rintro _ ⟨l, hl, m', hm', rfl⟩ m hm
    exact ⟨l, hl, _, comp_mem_sentenceShifts hL _ m' hm' m hm,
      (congrArg (l ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm⟩
  | _, _, _, _, .hcomp p p' => by
    rw [atomShifts]
    rintro _ ⟨v, hv, v', hv', rfl⟩ _ ⟨y, hy, x, hx, rfl⟩
    exact ⟨_, comp_mem_paragraphShifts_right p v hv y hy, _,
      comp_mem_paragraphShifts_right p' v' hv' x hx, hcomp_comp v' x v y⟩
  | _, _, _, _, .tensor p p' => by
    rw [atomShifts]
    rintro _ ⟨v, hv, v', hv', rfl⟩ _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, comp_mem_paragraphShifts_right p v hv x hx, _,
      comp_mem_paragraphShifts_right p' v' hv' y hy, tensorMap₂_comp _ _ _ _ _⟩

end

end BordismPresentation.Signature
