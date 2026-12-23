/-
Models of a bundled presentation from models of an unbundled one, and images of translations.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.Coherence
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.FreeModel

/-!
# Matching models

A model of an unbundled presentation in which the translated relations of a bundled one hold
matches a model of the latter. The images of a translation are closed under equality of classes
and composition, and contain the pastings of coherence cells.

## Main results

* `Canon.Bridge.exists_matches`: the matching model.
* `Canon.Bridge.isImage_of_isPastingOf`: pastings of coherence cells are images.
-/

universe u u' w v t

open CategoryTheory Bicategory

noncomputable section

namespace Canon.Bridge

open Canon.SymmetricMonoidalPresentation

attribute [local instance] symMon

section Model

variable {Q : Bicategory.SymmetricMonoidalPresentation.{u}}
  {P : Canon.SymmetricMonoidalPresentation.{u'}} (o₀ : Q.gen₀ → P.Obj)
  (h₁ : ∀ {a b : FreeMonoidalCategory Q.gen₀}, Q.gen₁ a b →
    Canon.SymmetricMonoidalComputad.Sentence P.Hom (toWord o₀ a) (toWord o₀ b))
  (h₂ : ∀ {a b : FreeMonoidalCategory Q.gen₀} {f g : BinarySentence Q.gen₁ a b}, Q.gen₂ f g →
    P.toSymmetricMonoidalComputad.Paragraph (toSentence o₀ h₁ f) (toSentence o₀ h₁ g))

/-- A model of `P` in which the translated relations of `Q` hold matches a model of `Q`. -/
theorem exists_matches {N : SymMonBicat.{w, v, t}} (J : P.Model N.carrier)
    (hrel : ∀ {a b : FreeMonoidalCategory Q.gen₀} {f g : BinarySentence Q.gen₁ a b}
      (r s : Paragraph Q.gen₂ f g), Q.rel r s →
        J.toInterpretation.eval₂ (toParagraph o₀ h₁ h₂ r) =
          J.toInterpretation.eval₂ (toParagraph o₀ h₁ h₂ s)) :
    ∃ φ : Q.Model N, Matches o₀ h₁ h₂ φ J := by
  let o : Q.gen₀ → N.carrier := fun x => J.obj (o₀ x)
  have ho : ∀ x, o x = J.toInterpretation.obj (o₀ x) := fun _ => rfl
  have hw := toWord_eval o₀ J.toInterpretation o ho
  let m : ∀ {a b : FreeMonoidalCategory Q.gen₀}, Q.gen₁ a b →
      (N.evalWord o a ⟶ N.evalWord o b) :=
    fun {a b} f => cast (congrArg₂ (fun x y => x ⟶ y) (hw a) (hw b)).symm (J.evalHom (h₁ f))
  have hm : ∀ {a b : FreeMonoidalCategory Q.gen₀} (f : Q.gen₁ a b),
      HEq (m f) (J.evalHom (h₁ f)) := fun _ => cast_heq _ _
  have hz : ∀ {a b : FreeMonoidalCategory Q.gen₀} {f g : BinarySentence Q.gen₁ a b}
      (e : Q.gen₂ f g), ∃ z : N.normHom o m f ⟶ N.normHom o m g,
        HEq z (J.toInterpretation.eval₂ (h₂ e)) := fun {a b f g} e =>
    exists_heq_hom₂ (hw a) (hw b) (toSentence_eval o₀ h₁ J.toInterpretation o ho m hm f)
      (toSentence_eval o₀ h₁ J.toInterpretation o ho m hm g) _
  let n : ∀ {a b : FreeMonoidalCategory Q.gen₀} (f : BinarySentence Q.gen₁ a b),
      N.evalSentence o m f ≅ N.normHom o m f :=
    fun f => N.normIso o (fun _ => 𝟙 _) (fun _ => Iso.refl _) m f
  let t : ∀ {a b : FreeMonoidalCategory Q.gen₀} {f g : BinarySentence Q.gen₁ a b}, Q.gen₂ f g →
      (N.evalSentence o m f ⟶ N.evalSentence o m g) :=
    fun {a b f g} e => (n f).hom ≫ (hz e).choose ≫ (n g).inv
  have ht : ∀ {a b : FreeMonoidalCategory Q.gen₀} {f g : BinarySentence Q.gen₁ a b}
      (e : Q.gen₂ f g), HEq (N.normCell o (fun _ => 𝟙 _) (fun _ => Iso.refl _) m (t e))
        (J.toInterpretation.eval₂ (h₂ e)) := fun {a b f g} e =>
    (heq_of_eq (show _ = (hz e).choose by simp [SymMonBicat.normCell, t, n])).trans
      (hz e).choose_spec
  refine ⟨⟨o, m, t, fun r s h => N.normCell_inj o (fun _ => 𝟙 _) (fun _ => Iso.refl _) m
    (eq_of_heq ?_)⟩, ho, hm, ht⟩
  exact (toParagraph_eval o₀ h₁ h₂ J.toInterpretation o ho m hm _ _ t ht r).trans
    ((heq_of_eq (hrel r s h)).trans
      (toParagraph_eval o₀ h₁ h₂ J.toInterpretation o ho m hm _ _ t ht s).symm)

end Model

section Images

variable {G₀ : Type u} {P' : Canon.SymmetricMonoidalPresentation.{u'}} {o₀ : G₀ → P'.Obj}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {h₁ : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    Canon.SymmetricMonoidalComputad.Sentence P'.Hom (toWord o₀ a) (toWord o₀ b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {h₂ : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    P'.toSymmetricMonoidalComputad.Paragraph (toSentence o₀ h₁ f) (toSentence o₀ h₁ g)}

variable {A B : Canon.SymmetricMonoidalComputad.Word P'.Obj}
  {F G H : Canon.SymmetricMonoidalComputad.Sentence P'.Hom A B}

/-- Paragraphs with the class of an image are images. -/
theorem IsImage.of_eq {η η' : P'.toSymmetricMonoidalComputad.Paragraph F G}
    (hη : IsImage o₀ h₁ h₂ η)
    (h : Free.cellMk (a := ⟨A⟩) (b := ⟨B⟩) η' = Free.cellMk (a := ⟨A⟩) (b := ⟨B⟩) η) :
    IsImage o₀ h₁ h₂ η' := by
  cases hη with
  | intro p hp => exact ⟨p, h.trans hp⟩

/-- The translation of a generator is an image. -/
theorem isImage_translate {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (e : G₂ f g) : IsImage o₀ h₁ h₂ (h₂ e) :=
  ⟨.single (.word (.gen e)), rfl⟩

variable (hW : Function.Bijective (toWord o₀))
  (hS : ∀ a b : FreeMonoidalCategory G₀, Function.Bijective fun f : BinarySentence G₁ a b =>
    toSentence o₀ h₁ f)

include hW hS

/-- A composite of images is an image. -/
theorem IsImage.comp {η : P'.toSymmetricMonoidalComputad.Paragraph F G}
    {θ : P'.toSymmetricMonoidalComputad.Paragraph G H}
    (hη : IsImage o₀ h₁ h₂ η) (hθ : IsImage o₀ h₁ h₂ θ) :
    IsImage o₀ h₁ h₂ (.comp η θ) := by
  obtain ⟨a, rfl⟩ := hW.2 A
  obtain ⟨b, rfl⟩ := hW.2 B
  obtain ⟨f, rfl⟩ := (hS a b).2 F
  obtain ⟨g, rfl⟩ := (hS a b).2 G
  obtain ⟨h, rfl⟩ := (hS a b).2 H
  obtain ⟨p, hp⟩ := hη.exists_paragraph hW hS
  obtain ⟨q, hq⟩ := hθ.exists_paragraph hW hS
  refine ⟨q.append p, Free.cell_eq fun M _ _ I => ?_⟩
  refine Eq.trans ?_ (toParagraph_append o₀ h₁ h₂ I.toInterpretation q p).symm
  exact congrArg₂ (fun x y => x ≫ y) (Free.eval_eq (Quotient.exact hp) I)
    (Free.eval_eq (Quotient.exact hq) I)

/-- A paragraph whose class is pasted from coherence cells is an image. -/
theorem isImage_of_isPastingOf {η : P'.toSymmetricMonoidalComputad.Paragraph F G}
    (h : Free.IsPastingOf (noGenerators P') (Free.cellMk (a := ⟨A⟩) (b := ⟨B⟩) η)) :
    IsImage o₀ h₁ h₂ η := by
  obtain ⟨a, rfl⟩ := hW.2 A
  obtain ⟨b, rfl⟩ := hW.2 B
  obtain ⟨f, rfl⟩ := (hS a b).2 F
  obtain ⟨g, rfl⟩ := (hS a b).2 G
  obtain ⟨p, -, hp⟩ := exists_isCoherence h₂ hW hS h
  exact ⟨p, hp⟩

end Images

end Canon.Bridge
