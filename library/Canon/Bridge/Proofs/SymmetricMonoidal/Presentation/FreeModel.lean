/-
Models of an unbundled presentation in a free symmetric monoidal bicategory.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.Lift
import Canon.Bridge.Proofs.SymmetricMonoidal.Structure
import Canon.Lemmas.Bicategory.FreeSymmetric.FreeModel
import Canon.Other.Proofs.Category.Biequivalence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FreeEvaluation

/-!
# The free bicategory on a presentation as a presented bicategory

Let a translation of generators send the binary words and sentences of a presentation `Q`
bijectively to those of an unbundled presentation `P`, the classes of whose generating 2-morphisms
are those of translated paragraphs. If `F` is free on `Q` and evaluation in a model of `P` matching
some model of `Q` is faithful, then evaluation in the model of `P` in `F` that matches the free
model is a biequivalence.

## Main definitions

* `Canon.Bridge.Matches`: the values of a model of `P` are the normalised values of one of `Q`.

## Main results

* `Canon.Bridge.isBiequivalence_of_isFree`: evaluation in the matching model is a biequivalence.
-/

universe u u' w v t

open CategoryTheory Bicategory

noncomputable section

namespace Canon.Bridge

open Canon.SymmetricMonoidalPresentation

variable {Q : Bicategory.SymmetricMonoidalPresentation.{u}}
  {P : Canon.SymmetricMonoidalPresentation.{u'}} (o₀ : Q.gen₀ → P.Obj)
  (h₁ : ∀ {a b : FreeMonoidalCategory Q.gen₀}, Q.gen₁ a b →
    Canon.SymmetricMonoidalComputad.Sentence P.Hom (toWord o₀ a) (toWord o₀ b))
  (h₂ : ∀ {a b : FreeMonoidalCategory Q.gen₀} {f g : BinarySentence Q.gen₁ a b}, Q.gen₂ f g →
    P.toSymmetricMonoidalComputad.Paragraph (toSentence o₀ h₁ f) (toSentence o₀ h₁ g))

attribute [local instance] symMon

/-- The model `I` of `P` has the normalised values of the model `φ` of `Q`. -/
structure Matches {N : SymMonBicat.{w, v, t}} (φ : Q.Model N) (I : P.Model N.carrier) : Prop where
  /-- The objects agree. -/
  obj : ∀ x, φ.obj x = I.obj (o₀ x)
  /-- The 1-morphisms agree. -/
  hom : ∀ {a b : FreeMonoidalCategory Q.gen₀} (f : Q.gen₁ a b),
    HEq (φ.hom f) (I.evalHom (h₁ f))
  /-- The 2-morphisms agree after normalisation. -/
  hom₂ : ∀ {a b : FreeMonoidalCategory Q.gen₀} {f g : BinarySentence Q.gen₁ a b} (e : Q.gen₂ f g),
    HEq (N.normCell φ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) φ.hom (φ.hom₂ e))
      (I.toInterpretation.eval₂ (h₂ e))

/-- A 2-cell between 1-cells given up to equality of their ends. -/
theorem exists_heq_hom₂ {B : Type t} [Bicategory.{w, v} B] {a a' b b' : B} (ha : a = a')
    (hb : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g') (z : f' ⟶ g') :
    ∃ z' : f ⟶ g, HEq z' z := by
  subst ha hb
  cases hf
  cases hg
  exact ⟨z, HEq.rfl⟩

/-- An isomorphism of 1-cells given up to equality of their ends. -/
theorem nonempty_iso_of_heq {B : Type t} [Bicategory.{w, v} B] {a a' b b' : B} (ha : a = a')
    (hb : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g') (e : f ≅ g) :
    Nonempty (f' ≅ g') := by
  subst ha hb
  cases hf
  cases hg
  exact ⟨e⟩

variable {o₀ h₁ h₂}

section Values

variable {N : SymMonBicat.{w, v, t}} {φ : Q.Model N} {I : P.Model N.carrier}
  (hM : Matches o₀ h₁ h₂ φ I)

include hM in
/-- Matching models give translated paragraphs the normalised values. -/
theorem Matches.paragraph {a b : FreeMonoidalCategory Q.gen₀} {f g : BinarySentence Q.gen₁ a b}
    (p : Paragraph Q.gen₂ f g) :
    HEq (N.normCell φ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) φ.hom (φ.paragraph p))
      (I.toInterpretation.eval₂ (toParagraph o₀ h₁ h₂ p)) :=
  toParagraph_eval o₀ h₁ h₂ I.toInterpretation φ.obj hM.obj φ.hom hM.hom (fun _ => 𝟙 _)
    (fun _ => Iso.refl _) φ.hom₂ hM.hom₂ p

include hM in
/-- Matching models give translated sentences the normalised values. -/
theorem Matches.sentence {a b : FreeMonoidalCategory Q.gen₀} (f : BinarySentence Q.gen₁ a b) :
    HEq (N.normHom φ.obj φ.hom f) (I.evalHom (toSentence o₀ h₁ f)) :=
  toSentence_eval o₀ h₁ I.toInterpretation φ.obj hM.obj φ.hom hM.hom f

end Values

variable (hW : Function.Bijective (toWord o₀))
  (hS : ∀ a b : FreeMonoidalCategory Q.gen₀, Function.Bijective
    fun f : BinarySentence Q.gen₁ a b => toSentence o₀ h₁ f)
  (hgen : ∀ {A B : Canon.SymmetricMonoidalComputad.Word P.Obj}
    {G H : Canon.SymmetricMonoidalComputad.Sentence P.Hom A B} (η : P.Hom₂ G H),
    IsImage o₀ h₁ h₂ (Canon.SymmetricMonoidalComputad.Paragraph.of η))

include hW hS hgen in
/-- If `F` is free on `Q` and a model of `P` with faithful evaluation matches a model of `Q`,
evaluation in the model of `P` that matches the free model of `F` is a biequivalence. -/
theorem isBiequivalence_of_isFree {F : SymMonBicat.{u, u, u}} {κ : Q.Model F}
    (hobj : Function.Bijective κ.word)
    (hess : ∀ (a b : FreeMonoidalCategory Q.gen₀) (g : κ.word a ⟶ κ.word b),
      ∃ f : BinarySentence Q.gen₁ a b, Nonempty (κ.sentence f ≅ g))
    (hfull : ∀ {a b : FreeMonoidalCategory Q.gen₀} (f g : BinarySentence Q.gen₁ a b),
      Function.Surjective fun p : Paragraph Q.gen₂ f g => κ.paragraph p)
    (hrel : ∀ {a b : FreeMonoidalCategory Q.gen₀} {f g : BinarySentence Q.gen₁ a b}
      (p q : Paragraph Q.gen₂ f g), κ.paragraph p = κ.paragraph q →
        ∀ (N : SymMonBicat.{u, u, u}) (φ : Q.Model N), φ.paragraph p = φ.paragraph q)
    {I : P.Model F.carrier} (hI : Matches o₀ h₁ h₂ κ I)
    {B : SymMonBicat.{u, u, u}} {φ : Q.Model B} {J : P.Model B.carrier}
    (hJ : Matches o₀ h₁ h₂ φ J) (hJe : IsBiequivalence (Free.evalPseudofunctor J)) :
    IsBiequivalence (Free.evalPseudofunctor I) where
  essSurj c := by
    obtain ⟨a, rfl⟩ := hobj.2 c
    refine ⟨⟨toWord o₀ a⟩, ?_⟩
    show AreEquivalentObjects (I.evalObj (toWord o₀ a)) (F.evalWord κ.obj a)
    rw [toWord_eval o₀ I.toInterpretation κ.obj hI.obj a]
    exact ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  isEquivalence_mapFunctor X Y := by
    obtain ⟨A⟩ := X
    obtain ⟨B'⟩ := Y
    obtain ⟨a, rfl⟩ := hW.2 A
    obtain ⟨b, rfl⟩ := hW.2 B'
    have ha := toWord_eval o₀ I.toInterpretation κ.obj hI.obj a
    have hb := toWord_eval o₀ I.toInterpretation κ.obj hI.obj b
    refine
      { faithful := ⟨fun {G H x y} e => ?_⟩
        full := ⟨fun {G H} z => ?_⟩
        essSurj := ⟨fun g => ?_⟩ }
    · obtain ⟨f, rfl⟩ := (hS a b).2 G
      obtain ⟨g, rfl⟩ := (hS a b).2 H
      induction x using Quotient.inductionOn with | _ x => ?_
      induction y using Quotient.inductionOn with | _ y => ?_
      obtain ⟨p, hp⟩ := exists_toParagraph hW hS hgen (f := f) (g := g) x
      obtain ⟨q, hq⟩ := exists_toParagraph hW hS hgen (f := f) (g := g) y
      change Free.cellMk (a := ⟨_⟩) (b := ⟨_⟩) x = Free.cellMk (a := ⟨_⟩) (b := ⟨_⟩) y
      have e' : I.toInterpretation.eval₂ (toParagraph o₀ h₁ h₂ p) =
          I.toInterpretation.eval₂ (toParagraph o₀ h₁ h₂ q) :=
        (congrArg (Free.evalCell I) hp).symm.trans (e.trans (congrArg (Free.evalCell I) hq))
      rw [hp, hq]
      have hκ := F.normCell_inj _ _ _ _ (eq_of_heq ((hI.paragraph p).trans
        ((heq_of_eq e').trans (hI.paragraph q).symm)))
      have hφ := (hJ.paragraph p).symm.trans ((heq_of_eq (congrArg (B.normCell φ.obj
        (fun _ => 𝟙 _) (fun _ => Iso.refl _) φ.hom) (hrel p q hκ B φ))).trans (hJ.paragraph q))
      have := hJe.isEquivalence_mapFunctor ⟨toWord o₀ a⟩ ⟨toWord o₀ b⟩
      exact ((Free.evalPseudofunctor J).mapFunctor ⟨toWord o₀ a⟩ ⟨toWord o₀ b⟩).map_injective
        (eq_of_heq hφ)
    · obtain ⟨f, rfl⟩ := (hS a b).2 G
      obtain ⟨g, rfl⟩ := (hS a b).2 H
      obtain ⟨z', hz⟩ := exists_heq_hom₂ ha hb (hI.sentence f) (hI.sentence g) z
      let n := fun s : BinarySentence Q.gen₁ a b =>
        F.normIso κ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) κ.hom s
      obtain ⟨p, hp⟩ := hfull f g ((n f).hom ≫ z' ≫ (n g).inv)
      refine ⟨Free.cellMk (a := ⟨_⟩) (b := ⟨_⟩) (toParagraph o₀ h₁ h₂ p),
        eq_of_heq ((hI.paragraph p).symm.trans (HEq.trans (heq_of_eq ?_) hz))⟩
      simp only [SymMonBicat.normCell, show κ.paragraph p = _ from hp]
      simp [n]
    · obtain ⟨g', hg⟩ : ∃ g' : κ.word a ⟶ κ.word b, HEq g' g :=
        ⟨cast (congrArg₂ (fun x y => x ⟶ y) ha hb).symm g, cast_heq _ _⟩
      obtain ⟨f, ⟨e⟩⟩ := hess a b g'
      obtain ⟨e'⟩ := nonempty_iso_of_heq ha hb (hI.sentence f) hg
        ((F.normIso κ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) κ.hom f).symm ≪≫ e)
      exact ⟨toSentence o₀ h₁ f, ⟨e'⟩⟩

end Canon.Bridge
