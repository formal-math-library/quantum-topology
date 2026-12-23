/-
Bicategories with models of one presentation that are biequivalences are equivalent.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Equivalence
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Biequivalence
import Canon.Lemmas.Bicategory.FreeSymmetric.CellPresentation
import Canon.Lemmas.BordismPresentation.Universal.Coordinates
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Translation

/-!
# Equivalences from models that are biequivalences

If models of one presentation `Q` in symmetric monoidal bicategories `M` and `N` of any sizes
satisfy the biequivalence criterion, then `M` and `N` are equivalent: the translated paragraphs
with equal values in `M` are those with equal values in `N`, and evaluation in both models of
the presentation with these relations is a biequivalence. In particular a bicategory free on `Q`
is equivalent to every bicategory with such a model.

* `BordismPresentation.Universal.exists_isEquivalence_of_isBiequivalence`: the equivalence.
* `BordismPresentation.Universal.exists_isEquivalence_of_isFree`: the case of a free bicategory.
* `BordismPresentation.Universal.exists_presentation_of_small`: every small symmetric monoidal
  bicategory has a presentation with a biequivalent evaluation.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ w v t u

open CategoryTheory Bicategory
open Canon.Bridge Canon.SymmetricMonoidalPresentation

noncomputable section

namespace BordismPresentation.Universal

attribute [local instance] symMon

variable {Q : SymmetricMonoidalPresentation.{u}}

/-- If translated interpretations match models `φ` and `ψ` and `φ` satisfies the criterion,
paragraphs with equal values in the first have equal values in the second. -/
theorem eval_eq_of_eval_eq {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}
    {φ : Q.Model M} {ψ : Q.Model N}
    {I : (translatedComputad Q).freePresentation.Model M.carrier}
    {J : (translatedComputad Q).freePresentation.Model N.carrier}
    (hI : Matches (P := (translatedComputad Q).freePresentation) id (translatedHom Q)
      (translatedCell Q) φ I)
    (hJ : Matches (P := (translatedComputad Q).freePresentation) id (translatedHom Q)
      (translatedCell Q) ψ J)
    (hφ : φ.IsBiequivalence)
    {A B : Canon.SymmetricMonoidalComputad.Word Q.gen₀}
    {G H : Canon.SymmetricMonoidalComputad.Sentence (TranslatedHom Q) A B}
    {x y : (translatedComputad Q).Paragraph G H}
    (h : I.toInterpretation.eval₂ x = I.toInterpretation.eval₂ y) :
    J.toInterpretation.eval₂ x = J.toInterpretation.eval₂ y := by
  obtain ⟨a, rfl⟩ := translatedWord_bijective.2 A
  obtain ⟨b, rfl⟩ := translatedWord_bijective.2 B
  obtain ⟨f, rfl⟩ := (translatedSentence_bijective a b).2 G
  obtain ⟨g, rfl⟩ := (translatedSentence_bijective a b).2 H
  obtain ⟨p, hp⟩ := exists_toParagraph (P' := (translatedComputad Q).freePresentation)
    translatedWord_bijective translatedSentence_bijective isImage_translatedCell (f := f) (g := g) x
  obtain ⟨q, hq⟩ := exists_toParagraph (P' := (translatedComputad Q).freePresentation)
    translatedWord_bijective translatedSentence_bijective isImage_translatedCell (f := f) (g := g) y
  have e := M.normCell_inj _ _ _ _ (eq_of_heq ((hI.paragraph p).trans
    ((heq_of_eq ((congrArg (Free.evalCell I) hp).symm.trans
      (h.trans (congrArg (Free.evalCell I) hq)))).trans (hI.paragraph q).symm)))
  have e' := (hJ.paragraph p).symm.trans ((heq_of_eq (congrArg (N.normCell ψ.obj
    (fun _ => 𝟙 _) (fun _ => Iso.refl _) ψ.hom)
      (paragraph_eq_of_forall ψ ((hφ.2.2.2 p q).1 e)))).trans (hJ.paragraph q))
  exact (congrArg (Free.evalCell J) hp).trans
    ((eq_of_heq e').trans (congrArg (Free.evalCell J) hq).symm)

/-- Evaluation in a model matching one that satisfies the criterion is a biequivalence once it
separates classes. -/
theorem isBiequivalence_of_matches {P : Canon.SymmetricMonoidalPresentation.{u}}
    {o₀ : Q.gen₀ → P.Obj}
    {h₁ : ∀ {a b : FreeMonoidalCategory Q.gen₀}, Q.gen₁ a b →
      Canon.SymmetricMonoidalComputad.Sentence P.Hom (toWord o₀ a) (toWord o₀ b)}
    {h₂ : ∀ {a b : FreeMonoidalCategory Q.gen₀} {f g : BinarySentence Q.gen₁ a b}, Q.gen₂ f g →
      P.toSymmetricMonoidalComputad.Paragraph (toSentence o₀ h₁ f) (toSentence o₀ h₁ g)}
    (hW : Function.Bijective (toWord o₀))
    (hS : ∀ a b : FreeMonoidalCategory Q.gen₀,
      Function.Bijective fun f : BinarySentence Q.gen₁ a b => toSentence o₀ h₁ f)
    {N : SymMonBicat.{w, v, t}} {φ : Q.Model N} {J : P.Model N.carrier}
    (hJ : Matches o₀ h₁ h₂ φ J) (hφ : φ.IsBiequivalence)
    (hfaith : ∀ {A B : Canon.SymmetricMonoidalComputad.Word P.Obj}
      {G H : Canon.SymmetricMonoidalComputad.Sentence P.Hom A B}
      (x y : P.toSymmetricMonoidalComputad.Paragraph G H),
      J.toInterpretation.eval₂ x = J.toInterpretation.eval₂ y →
        Free.cellMk (a := ⟨A⟩) (b := ⟨B⟩) x = Free.cellMk (a := ⟨A⟩) (b := ⟨B⟩) y) :
    Canon.IsBiequivalence (Free.evalPseudofunctor J) where
  essSurj c := by
    obtain ⟨a, ⟨e⟩⟩ := hφ.1 c
    refine ⟨⟨toWord o₀ a⟩, ?_⟩
    show Canon.AreEquivalentObjects (J.evalObj (toWord o₀ a)) c
    rw [← toWord_eval o₀ J.toInterpretation φ.obj hJ.obj a]
    exact ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  isEquivalence_mapFunctor X Y := by
    obtain ⟨A⟩ := X
    obtain ⟨B⟩ := Y
    obtain ⟨a, rfl⟩ := hW.2 A
    obtain ⟨b, rfl⟩ := hW.2 B
    have ha := toWord_eval o₀ J.toInterpretation φ.obj hJ.obj a
    have hb := toWord_eval o₀ J.toInterpretation φ.obj hJ.obj b
    refine
      { faithful := ⟨fun {G H x y} e => ?_⟩
        full := ⟨fun {G H} z => ?_⟩
        essSurj := ⟨fun g => ?_⟩ }
    · induction x using Quotient.inductionOn with | _ x => ?_
      induction y using Quotient.inductionOn with | _ y => ?_
      exact hfaith x y e
    · obtain ⟨f, rfl⟩ := (hS a b).2 G
      obtain ⟨g, rfl⟩ := (hS a b).2 H
      obtain ⟨z', hz⟩ := exists_heq_hom₂ ha hb (hJ.sentence f) (hJ.sentence g) z
      let n := fun s : BinarySentence Q.gen₁ a b =>
        N.normIso φ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) φ.hom s
      obtain ⟨p, hp⟩ := hφ.2.2.1 f g ((n f).hom ≫ z' ≫ (n g).inv)
      refine ⟨Free.cellMk (a := ⟨_⟩) (b := ⟨_⟩) (toParagraph o₀ h₁ h₂ p),
        eq_of_heq ((hJ.paragraph p).symm.trans (HEq.trans (heq_of_eq ?_) hz))⟩
      simp only [SymMonBicat.normCell, show φ.paragraph p = _ from hp]
      simp [n]
    · obtain ⟨g', hg⟩ : ∃ g' : φ.word a ⟶ φ.word b, HEq g' g :=
        ⟨cast (congrArg₂ (fun x y => x ⟶ y) ha hb).symm g, cast_heq _ _⟩
      obtain ⟨f, ⟨e⟩⟩ := hφ.2.1 a b g'
      obtain ⟨e'⟩ := nonempty_iso_of_heq ha hb (hJ.sentence f) hg
        ((N.normIso φ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) φ.hom f).symm ≪≫ e)
      exact ⟨toSentence o₀ h₁ f, ⟨e'⟩⟩

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}

/-- Symmetric monoidal bicategories of any sizes with models of one presentation that satisfy
the biequivalence criterion are equivalent. -/
theorem exists_isEquivalence_of_isBiequivalence {φ : Q.Model M} {ψ : Q.Model N}
    (hφ : φ.IsBiequivalence) (hψ : ψ.IsBiequivalence) :
    ∃ H : SymmetricMonoidalHomomorphism M N, H.IsEquivalence := by
  obtain ⟨I, hI⟩ := exists_translatedModel φ
  obtain ⟨J, hJ⟩ := exists_translatedModel ψ
  let P : Canon.SymmetricMonoidalPresentation.{u} :=
    { toSymmetricMonoidalComputad := translatedComputad Q
      Rel := fun x y => I.toInterpretation.eval₂ x = I.toInterpretation.eval₂ y }
  let I' : P.Model M.carrier := ⟨I.toInterpretation, fun h => h⟩
  let J' : P.Model N.carrier := ⟨J.toInterpretation, fun h => eval_eq_of_eval_eq hI hJ hφ h⟩
  exact Hom.exists_isEquivalence_of_models I' J'
    (isBiequivalence_of_matches (h₂ := translatedCell Q) translatedWord_bijective
      translatedSentence_bijective ⟨hI.obj, hI.hom, hI.hom₂⟩ hφ
      fun x y e => Free.cellMk_eq_of_rel (P := P) (a := ⟨_⟩) (b := ⟨_⟩) e)
    (isBiequivalence_of_matches (h₂ := translatedCell Q) translatedWord_bijective
      translatedSentence_bijective ⟨hJ.obj, hJ.hom, hJ.hom₂⟩ hψ
      fun x y e => Free.cellMk_eq_of_rel (P := P) (a := ⟨_⟩) (b := ⟨_⟩)
        (eval_eq_of_eval_eq hJ hI hψ e))

/-- A bicategory with a model of a presentation that satisfies the biequivalence criterion has an
unbundled presentation with a model whose evaluation is a biequivalence. -/
theorem exists_presentation_of_isBiequivalence {φ : Q.Model M} (hφ : φ.IsBiequivalence) :
    ∃ (P : Canon.SymmetricMonoidalPresentation.{u}) (I : P.Model M.carrier),
      Canon.IsBiequivalence (Free.evalPseudofunctor I) := by
  obtain ⟨I, hI⟩ := exists_translatedModel φ
  exact ⟨_, _, isBiequivalence_of_matches
    (P := { toSymmetricMonoidalComputad := translatedComputad Q
            Rel := fun x y => I.toInterpretation.eval₂ x = I.toInterpretation.eval₂ y })
    (h₂ := translatedCell Q) (J := ⟨I.toInterpretation, fun h => h⟩) translatedWord_bijective
    translatedSentence_bijective ⟨hI.obj, hI.hom, hI.hom₂⟩ hφ
    fun x y e => Free.cellMk_eq_of_rel (a := ⟨_⟩) (b := ⟨_⟩) e⟩

/-- A small symmetric monoidal bicategory has an unbundled presentation with a model whose
evaluation is a biequivalence: that by all its cells. -/
theorem exists_presentation_of_small (M : SymMonBicat.{u, u, u}) :
    ∃ (P : Canon.SymmetricMonoidalPresentation.{u}) (I : P.Model M.carrier),
      Canon.IsBiequivalence (Free.evalPseudofunctor I) :=
  exists_presentation_of_isBiequivalence (φ := M.fullModel id)
    ⟨fun c => ⟨.of c, ⟨Bicategory.Equivalence.id c⟩⟩, fun _ _ h => ⟨.word (.gen h), ⟨Iso.refl _⟩⟩,
      fun _ _ θ => ⟨.single (.word (.gen θ)), rfl⟩,
      fun p q => M.cellModel_paragraph_eq_iff _ _ _ p q⟩

/-- A bicategory free on a presentation is equivalent to every symmetric monoidal bicategory, of
any size, with a model of the presentation that satisfies the biequivalence criterion. -/
theorem exists_isEquivalence_of_isFree {F : SymMonBicat.{u, u, u}} (hF : Q.IsFree F)
    {φ : Q.Model N} (hφ : φ.IsBiequivalence) :
    ∃ H : SymmetricMonoidalHomomorphism F N, H.IsEquivalence := by
  obtain ⟨κ, hobj, hhom, hfull, hrel⟩ := hF.exists_model
  refine exists_isEquivalence_of_isBiequivalence (φ := κ) ⟨fun c => ?_, hhom, hfull, hrel⟩ hφ
  obtain ⟨a, rfl⟩ := hobj.2 c
  exact ⟨a, ⟨Bicategory.Equivalence.id _⟩⟩

end BordismPresentation.Universal
