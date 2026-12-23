/-
Paragraphs without generators correspond to pastings of coherence cells.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.Lift
import Canon.CategoryTheory.Bicategory.Monoidal.Paragraph
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Pasting

/-!
# Coherence paragraphs and pastings of coherence cells

The translation of a paragraph in which no generating 2-morphism occurs is pasted from coherence
cells alone; and, when the translations of words and sentences are bijective, every pasting of
coherence cells between translated sentences is the class of the translation of such a paragraph.

## Main definitions

* `Canon.Bridge.noGenerators`: the empty class of generators.
* `Canon.Bridge.weaken`: a paragraph without generators read among all generators.

## Main results

* `Canon.Bridge.isPastingOf_toParagraph`, `Canon.Bridge.exists_isCoherence`.
-/

universe u u'

open CategoryTheory Bicategory

noncomputable section

namespace Canon.Bridge

open Canon.SymmetricMonoidalPresentation

/-- The empty class of generators. -/
abbrev noGenerators (P' : Canon.SymmetricMonoidalPresentation.{u'}) : GeneratorClass P' :=
  fun _ _ _ _ _ => False

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}

/-- The generating 2-morphisms of a computad without any. -/
abbrev NoGen {a b : FreeMonoidalCategory G₀} (_ _ : BinarySentence G₁ a b) : Type u := PEmpty

mutual
/-- A paragraph without generators read among all generators. -/
def weaken : {a b : FreeMonoidalCategory G₀} → {f g : BinarySentence G₁ a b} →
    Paragraph (@NoGen G₀ G₁) f g → Paragraph G₂ f g
  | _, _, _, _, .single x => .single (weakenAtom x)
  | _, _, _, _, .cons x p => .cons (weakenAtom x) (weaken p)

/-- An atom without generators read among all generators. -/
def weakenAtom : {a b : FreeMonoidalCategory G₀} → {f g : BinarySentence G₁ a b} →
    Paragraph.Atom (@NoGen G₀ G₁) f g → Paragraph.Atom G₂ f g
  | _, _, _, _, .word (.gen e) => e.elim
  | _, _, _, _, .word (.sym x) => .word (.sym x)
  | _, _, _, _, .word (.symInv x) => .word (.symInv x)
  | _, _, _, _, .hcomp p p' => .hcomp (weaken p) (weaken p')
  | _, _, _, _, .tensor p p' => .tensor (weaken p) (weaken p')
end

mutual
/-- A paragraph read from one without generators is a coherence paragraph. -/
theorem isCoherence_weaken : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph (@NoGen G₀ G₁) f g), (weaken (G₂ := G₂) p).IsCoherence
  | _, _, _, _, .single x => isCoherence_weakenAtom x
  | _, _, _, _, .cons x p => ⟨isCoherence_weakenAtom x, isCoherence_weaken p⟩

/-- An atom read from one without generators is a coherence atom. -/
theorem isCoherence_weakenAtom : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : Paragraph.Atom (@NoGen G₀ G₁) f g),
    (Paragraph.single (weakenAtom (G₂ := G₂) x)).IsCoherence
  | _, _, _, _, .word (.gen e) => e.elim
  | _, _, _, _, .word (.sym _) => trivial
  | _, _, _, _, .word (.symInv _) => trivial
  | _, _, _, _, .hcomp p p' => ⟨isCoherence_weaken p, isCoherence_weaken p'⟩
  | _, _, _, _, .tensor p p' => ⟨isCoherence_weaken p, isCoherence_weaken p'⟩
end

variable {P' : Canon.SymmetricMonoidalPresentation.{u'}} (o₀ : G₀ → P'.Obj)
  (h₁ : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    Canon.SymmetricMonoidalComputad.Sentence P'.Hom
      (toWord o₀ a)
      (toWord o₀ b))
  (h₂ : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    P'.toSymmetricMonoidalComputad.Paragraph
      (toSentence o₀ h₁ f)
      (toSentence o₀ h₁ g))

mutual
/-- The translation of a coherence paragraph is a pasting of coherence cells, of any class. -/
theorem isPastingOf_toParagraph (c : GeneratorClass P') :
    ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g),
    p.IsCoherence → Free.IsPastingOf c
      (Free.cellMk (a := ⟨_⟩) (b := ⟨_⟩) (toParagraph o₀ h₁ h₂ p))
  | _, _, _, _, .single x, hp => isPastingOf_toAtom c x hp
  | _, _, _, _, .cons x p, hp =>
    .comp (isPastingOf_toParagraph c p hp.2) (isPastingOf_toAtom c x hp.1)

/-- The translation of a coherence atom is a pasting of coherence cells. -/
theorem isPastingOf_toAtom (c : GeneratorClass P') :
    ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
      (x : Paragraph.Atom G₂ f g), (Paragraph.single x).IsCoherence → Free.IsPastingOf c
      (Free.cellMk (a := ⟨_⟩) (b := ⟨_⟩) (toAtom o₀ h₁ h₂ x))
  | _, _, _, _, .word (.gen _), hx => hx.elim
  | _, _, _, _, .word (.sym _), _ => .coh _
  | _, _, _, _, .word (.symInv _), _ => .cohInv _
  | _, _, _, _, .hcomp p p', hx =>
    .comp ((isPastingOf_toParagraph c p' hx.2).whiskerRight _)
      ((isPastingOf_toParagraph c p hx.1).whiskerLeft _)
  | _, _, _, _, .tensor p p', hx =>
    (isPastingOf_toParagraph c p hx.1).tensor (isPastingOf_toParagraph c p' hx.2)
end

/-- The translation read among the coherence cells alone. -/
abbrev noGenTranslation {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (e : NoGen f g) : (restrict (noGenerators P')).toSymmetricMonoidalComputad.Paragraph
      (toSentence o₀ h₁ f)
      (toSentence o₀ h₁ g) :=
  e.elim

mutual
/-- Translating before or after reading among all generators gives one value. -/
theorem eval₂_toParagraph_weaken {M : Type*} [Bicategory M] [SymmetricMonoidalBicategory M]
    (I : P'.Model M) : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
      (p : Paragraph (@NoGen G₀ G₁) f g),
    I.toInterpretation.eval₂ (toParagraph o₀ h₁ h₂ (weaken p)) =
      I.toInterpretation.eval₂ (includeParagraph
        (toParagraph (G' := (restrict (noGenerators P')).toSymmetricMonoidalComputad) o₀ h₁
          (noGenTranslation o₀ h₁) p))
  | _, _, _, _, .single x => eval₂_toAtom_weaken I x
  | _, _, _, _, .cons x p =>
    congrArg₂ (fun s t => s ≫ t) (eval₂_toParagraph_weaken I p) (eval₂_toAtom_weaken I x)

/-- Translating an atom before or after reading among all generators gives one value. -/
theorem eval₂_toAtom_weaken {M : Type*} [Bicategory M] [SymmetricMonoidalBicategory M]
    (I : P'.Model M) : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
      (x : Paragraph.Atom (@NoGen G₀ G₁) f g),
    I.toInterpretation.eval₂ (toAtom o₀ h₁ h₂ (weakenAtom x)) =
      I.toInterpretation.eval₂ (includeParagraph
        (toAtom (G' := (restrict (noGenerators P')).toSymmetricMonoidalComputad) o₀ h₁
          (noGenTranslation o₀ h₁) x))
  | _, _, _, _, .word (.gen e) => e.elim
  | _, _, _, _, .word (.sym x) => by
    cases x with
    | unit y => cases y <;> rfl
    | counit y => cases y <;> rfl
    | _ => rfl
  | _, _, _, _, .word (.symInv x) => by
    cases x with
    | unit y => cases y <;> rfl
    | counit y => cases y <;> rfl
    | _ => rfl
  | _, _, _, _, .hcomp p p' =>
    congrArg₂ (fun s t => s ▷ _ ≫ _ ◁ t) (eval₂_toParagraph_weaken I p')
      (eval₂_toParagraph_weaken I p)
  | _, _, _, _, .tensor p p' =>
    congrArg₂ (fun s t => SymmetricMonoidalBicategoryData.tensorHom₂ s t)
      (eval₂_toParagraph_weaken I p) (eval₂_toParagraph_weaken I p')
end

variable {o₀ h₁} in
/-- A pasting of coherence cells between translated sentences is the class of the translation of
a coherence paragraph. -/
theorem exists_isCoherence
    (hW : Function.Bijective (toWord o₀))
    (hS : ∀ a b : FreeMonoidalCategory G₀, Function.Bijective fun f : BinarySentence G₁ a b =>
      toSentence o₀ h₁ f)
    {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    {η : @Quiver.Hom ((⟨toWord o₀ a⟩ : Free P') ⟶ ⟨toWord o₀ b⟩) _
      (toSentence o₀ h₁ f)
      (toSentence o₀ h₁ g)}
    (hη : Free.IsPastingOf (noGenerators P') η) :
    ∃ p : Paragraph G₂ f g, p.IsCoherence ∧ η = Free.cellMk (toParagraph o₀ h₁ h₂ p) := by
  obtain ⟨θ, rfl⟩ := hη.exists_paragraph
  obtain ⟨p, hp⟩ := exists_toParagraph (P' := restrict (noGenerators P')) (o₀ := o₀) (h₁ := h₁)
    (h₂ := noGenTranslation o₀ h₁) hW hS (fun e => e.2.elim) θ
  refine ⟨weaken p, isCoherence_weaken p, Free.cell_eq fun M _ _ I => ?_⟩
  refine Eq.trans ?_ (eval₂_toParagraph_weaken o₀ h₁ h₂ I p).symm
  exact (Free.eval₂_includeParagraph I θ).trans
    ((Free.eval_eq (Quotient.exact hp) (Free.restrictModel I)).trans
      (Free.eval₂_includeParagraph I _).symm)

end Canon.Bridge
