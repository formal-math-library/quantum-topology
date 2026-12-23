/-
Paragraphs of the presentation read backwards.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# Paragraphs read backwards

Each generating 2-morphism of the ribbon presentation has one in the opposite direction: its
formal inverse or its dagger.  So every paragraph can be read backwards.  When the values of its
generators are inverse to those of their opposites, so are the values of the two paragraphs.

## Main definitions

* `BordismPresentation.reverseGen`, `BordismPresentation.reversePara`.
* `BordismPresentation.GensReversible`: the generators of a paragraph have inverse opposites.

## Main results

* `BordismPresentation.dataValue_reversePara`: the values are then inverse.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation

open RibbonGen₁ RibbonGen₂ ParagraphCalculus

/-- The generating 2-morphism in the opposite direction. -/
def reverseGen : {a b : FreeMonoidalCategory PUnit.{u + 1}} →
    {f g : BinarySentence RibbonGen₁.{u} a b} → RibbonGen₂ f g → RibbonGen₂ g f
  | _, _, _, _, .alpha => .alphaInv
  | _, _, _, _, .alphaInv => .alpha
  | _, _, _, _, .lam => .lamInv
  | _, _, _, _, .lamInv => .lam
  | _, _, _, _, .rho => .rhoInv
  | _, _, _, _, .rhoInv => .rho
  | _, _, _, _, .beta => .betaInv
  | _, _, _, _, .betaInv => .beta
  | _, _, _, _, .theta => .thetaInv
  | _, _, _, _, .thetaInv => .theta
  | _, _, _, _, .eta => .etaDagger
  | _, _, _, _, .etaDagger => .eta
  | _, _, _, _, .epsilon => .epsilonDagger
  | _, _, _, _, .epsilonDagger => .epsilon
  | _, _, _, _, .nu => .nuDagger
  | _, _, _, _, .nuDagger => .nu
  | _, _, _, _, .mu => .muDagger
  | _, _, _, _, .muDagger => .mu

mutual
/-- A paragraph read backwards. -/
def reversePara : {a b : FreeMonoidalCategory PUnit.{u + 1}} →
    {f g : BinarySentence RibbonGen₁.{u} a b} → Paragraph RibbonGen₂.{u} f g →
      Paragraph RibbonGen₂.{u} g f
  | _, _, _, _, .single x => .single (reverseAtom x)
  | _, _, _, _, .cons x p => seq (.single (reverseAtom x)) (reversePara p)

/-- An atom read backwards. -/
def reverseAtom : {a b : FreeMonoidalCategory PUnit.{u + 1}} →
    {f g : BinarySentence RibbonGen₁.{u} a b} → Paragraph.Atom RibbonGen₂.{u} f g →
      Paragraph.Atom RibbonGen₂.{u} g f
  | _, _, _, _, .word (.gen e) => .word (.gen (reverseGen e))
  | _, _, _, _, .word (.sym x) => .word (.symInv x)
  | _, _, _, _, .word (.symInv x) => .word (.sym x)
  | _, _, _, _, .hcomp p p' => .hcomp (reversePara p) (reversePara p')
  | _, _, _, _, .tensor p p' => .tensor (reversePara p) (reversePara p')
end

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

mutual
/-- The values of the generators of a paragraph are inverse to those of their opposites. -/
def GensReversible : {a b : FreeMonoidalCategory PUnit.{u + 1}} →
    {f g : BinarySentence RibbonGen₁.{u} a b} → Paragraph RibbonGen₂.{u} f g → Prop
  | _, _, _, _, .single x => AtomGensReversible x
  | _, _, _, _, .cons x p => AtomGensReversible x ∧ GensReversible p

/-- The values of the generators of an atom are inverse to those of their opposites. -/
def AtomGensReversible : {a b : FreeMonoidalCategory PUnit.{u + 1}} →
    {f g : BinarySentence RibbonGen₁.{u} a b} → Paragraph.Atom RibbonGen₂.{u} f g → Prop
  | _, _, _, _, .word (.gen e) => dataHom₂ D e ≫ dataHom₂ D (reverseGen e) = 𝟙 _ ∧
      dataHom₂ D (reverseGen e) ≫ dataHom₂ D e = 𝟙 _
  | _, _, _, _, .word (.sym _) => True
  | _, _, _, _, .word (.symInv _) => True
  | _, _, _, _, .hcomp p p' => GensReversible p ∧ GensReversible p'
  | _, _, _, _, .tensor p p' => GensReversible p ∧ GensReversible p'
end

mutual
/-- A paragraph and the paragraph read backwards have inverse values. -/
theorem dataValue_reversePara : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (p : Paragraph RibbonGen₂.{u} f g),
    GensReversible D p →
      dataValue D p ≫ dataValue D (reversePara p) = 𝟙 _ ∧
        dataValue D (reversePara p) ≫ dataValue D p = 𝟙 _
  | _, _, _, _, .single x, h => dataValue_reverseAtom x h
  | _, _, f, g, .cons x p, h => by
    obtain ⟨h₁, h₂⟩ := dataValue_reverseAtom x h.1
    obtain ⟨k₁, k₂⟩ := dataValue_reversePara p h.2
    have e : dataValue D (reversePara (Paragraph.cons x p)) =
        dataValue D (.single (reverseAtom x)) ≫ dataValue D (reversePara p) :=
      evalParagraph_seq _ _ _ _ _ _ _ _
    have e' : dataValue D (Paragraph.cons x p) =
        dataValue D p ≫ dataValue D (.single x) := rfl
    rw [e, e']
    constructor
    · rw [Category.assoc, reassoc_of% h₁, k₁]
    · rw [Category.assoc, reassoc_of% k₂, h₂]

/-- An atom and the atom read backwards have inverse values. -/
theorem dataValue_reverseAtom : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (x : Paragraph.Atom RibbonGen₂.{u} f g),
    AtomGensReversible D x →
      dataValue D (.single x) ≫ dataValue D (.single (reverseAtom x)) = 𝟙 _ ∧
        dataValue D (.single (reverseAtom x)) ≫ dataValue D (.single x) = 𝟙 _
  | _, _, _, _, .word (.gen _), h => h
  | _, _, _, _, .word (.sym _), _ => ⟨Iso.hom_inv_id _, Iso.inv_hom_id _⟩
  | _, _, _, _, .word (.symInv _), _ => ⟨Iso.inv_hom_id _, Iso.hom_inv_id _⟩
  | _, _, _, _, .hcomp p p', h => by
    obtain ⟨h₁, h₂⟩ := dataValue_reversePara p h.1
    obtain ⟨k₁, k₂⟩ := dataValue_reversePara p' h.2
    constructor
    · change (_ ▷ _ ≫ _ ◁ _) ≫ (_ ▷ _ ≫ _ ◁ _) = _
      rw [Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc, k₁,
        id_whiskerRight, Category.id_comp, ← Bicategory.whiskerLeft_comp, h₁, whiskerLeft_id]
      rfl
    · change (_ ▷ _ ≫ _ ◁ _) ≫ (_ ▷ _ ≫ _ ◁ _) = _
      rw [Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc, k₂,
        id_whiskerRight, Category.id_comp, ← Bicategory.whiskerLeft_comp, h₂, whiskerLeft_id]
      rfl
  | _, _, _, _, .tensor p p', h => by
    obtain ⟨h₁, h₂⟩ := dataValue_reversePara p h.1
    obtain ⟨k₁, k₂⟩ := dataValue_reversePara p' h.2
    constructor
    · change tensorMap₂ _ _ _ ≫ tensorMap₂ _ _ _ = _
      rw [← tensorMap₂_comp, h₁, k₁, tensorMap₂_id]
      rfl
    · change tensorMap₂ _ _ _ ≫ tensorMap₂ _ _ _ = _
      rw [← tensorMap₂_comp, h₂, k₂, tensorMap₂_id]
      rfl
end

/-- The generators of a concatenation have inverse opposites when those of both parts have. -/
theorem gensReversible_seq : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g k : BinarySentence RibbonGen₁.{u} a b} (q : Paragraph RibbonGen₂.{u} g k)
    (p : Paragraph RibbonGen₂.{u} f g),
    GensReversible D (seq p q) ↔ GensReversible D p ∧ GensReversible D q
  | _, _, _, _, _, .single _, _ => and_comm
  | _, _, _, _, _, .cons x q, p => by
    change AtomGensReversible D x ∧ GensReversible D (seq p q) ↔
      GensReversible D p ∧ AtomGensReversible D x ∧ GensReversible D q
    rw [gensReversible_seq q p]
    exact and_left_comm

/-- The value of a paragraph read backwards is inverse to a given value of the paragraph. -/
theorem dataValue_reversePara_eq {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} {p : Paragraph RibbonGen₂.{u} f g}
    (hp : GensReversible D p) {e : N.evalSentence (fun _ => D.obj) (dataHom D) f ≅
      N.evalSentence (fun _ => D.obj) (dataHom D) g} (he : dataValue D p = e.hom) :
    dataValue D (reversePara p) = e.inv := by
  rw [← cancel_epi e.hom, Iso.hom_inv_id, ← he, (dataValue_reversePara D p hp).1]

/-- The opposite of the opposite generator is the generator. -/
theorem reverseGen_reverseGen {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (e : RibbonGen₂ f g) :
    reverseGen (reverseGen e) = e := by
  cases e <;> rfl

mutual
/-- A paragraph read backwards has generators with inverse opposites when the paragraph has. -/
theorem gensReversible_reversePara : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (p : Paragraph RibbonGen₂.{u} f g),
    GensReversible D p → GensReversible D (reversePara p)
  | _, _, _, _, .single x, h => gensReversible_reverseAtom x h
  | _, _, _, _, .cons x p, h =>
    (gensReversible_seq D (reversePara p) (.single (reverseAtom x))).2
      ⟨gensReversible_reverseAtom x h.1, gensReversible_reversePara p h.2⟩

/-- An atom read backwards has generators with inverse opposites when the atom has. -/
theorem gensReversible_reverseAtom : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (x : Paragraph.Atom RibbonGen₂.{u} f g),
    AtomGensReversible D x → AtomGensReversible D (reverseAtom x)
  | _, _, _, _, .word (.gen e), h =>
    ⟨by rw [reverseGen_reverseGen]; exact h.2, by rw [reverseGen_reverseGen]; exact h.1⟩
  | _, _, _, _, .word (.sym _), _ => trivial
  | _, _, _, _, .word (.symInv _), _ => trivial
  | _, _, _, _, .hcomp p p', h =>
    ⟨gensReversible_reversePara p h.1, gensReversible_reversePara p' h.2⟩
  | _, _, _, _, .tensor p p', h =>
    ⟨gensReversible_reversePara p h.1, gensReversible_reversePara p' h.2⟩
end

end BordismPresentation
