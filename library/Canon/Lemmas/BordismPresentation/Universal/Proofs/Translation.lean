/-
The computad of binary words and sentences of a presentation, with the models it takes over.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.FreeModel
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.Models
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Relations

/-!
# Translation of a presentation without relations

A presentation `Q` by binary words, sentences and paragraphs has the computad
`BordismPresentation.Universal.translatedComputad Q` with the same generators, whose words and
sentences correspond bijectively to those of `Q`.

* `BordismPresentation.Universal.translatedWord_bijective`,
  `translatedSentence_bijective`, `isImage_translatedCell`: the translation is bijective on words
  and sentences and reaches every generating 2-morphism.
* `BordismPresentation.Universal.exists_translatedModel`: a model of `Q` in a bicategory of any
  size gives a matching interpretation of the computad.
-/

universe w v t u

open CategoryTheory Bicategory
open Canon.Bridge

noncomputable section

namespace BordismPresentation.Universal

attribute [local instance] symMon

variable (Q : SymmetricMonoidalPresentation.{u})

/-- The generating 1-morphisms of `Q`, between its words read as words of a computad. -/
inductive TranslatedHom : Canon.SymmetricMonoidalComputad.Word Q.gen₀ →
    Canon.SymmetricMonoidalComputad.Word Q.gen₀ → Type u
  /-- The translation of a generator. -/
  | mk {a b : FreeMonoidalCategory Q.gen₀} (x : Q.gen₁ a b) :
      TranslatedHom (toWord id a) (toWord id b)

/-- The sentence of a generating 1-morphism of `Q`. -/
abbrev translatedHom {a b : FreeMonoidalCategory Q.gen₀} (x : Q.gen₁ a b) :
    Canon.SymmetricMonoidalComputad.Sentence (TranslatedHom Q) (toWord id a) (toWord id b) :=
  .of (.mk x)

/-- The generating 2-morphisms of `Q`, between its sentences read as sentences of a computad. -/
inductive TranslatedHom₂ : ∀ {A B : Canon.SymmetricMonoidalComputad.Word Q.gen₀},
    Canon.SymmetricMonoidalComputad.Sentence (TranslatedHom Q) A B →
      Canon.SymmetricMonoidalComputad.Sentence (TranslatedHom Q) A B → Type u
  /-- The translation of a generator. -/
  | mk {a b : FreeMonoidalCategory Q.gen₀} {f g : BinarySentence Q.gen₁ a b}
      (x : Q.gen₂ f g) :
      TranslatedHom₂ (toSentence id (translatedHom Q) f) (toSentence id (translatedHom Q) g)

/-- The computad with the generators of `Q`. -/
abbrev translatedComputad : Canon.SymmetricMonoidalComputad.{u} where
  Obj := Q.gen₀
  Hom := TranslatedHom Q
  Hom₂ := TranslatedHom₂ Q

/-- The paragraph of a generating 2-morphism of `Q`. -/
abbrev translatedCell {a b : FreeMonoidalCategory Q.gen₀} {f g : BinarySentence Q.gen₁ a b}
    (x : Q.gen₂ f g) :
    (translatedComputad Q).Paragraph (toSentence id (translatedHom Q) f)
      (toSentence id (translatedHom Q) g) :=
  .of (.mk x)

variable {Q}

/-- The words of `Q` are those of its computad. -/
theorem translatedWord_bijective :
    Function.Bijective (toWord (id : Q.gen₀ → (translatedComputad Q).Obj)) :=
  toWord_bijective (G' := translatedComputad Q) (k₀ := id) (fun _ => rfl) fun _ => rfl

/-- A generator read back as a binary sentence. -/
private def readBack : ∀ {A B : Canon.SymmetricMonoidalComputad.Word Q.gen₀},
    TranslatedHom Q A B →
      BinarySentence Q.gen₁ (ofWord (G' := translatedComputad Q) id A)
        (ofWord (G' := translatedComputad Q) id B)
  | _, _, .mk (a := a) (b := b) x =>
    cast (congrArg₂ (BinarySentence Q.gen₁)
        (ofWord_toWord (G' := translatedComputad Q) (o₀ := id) (k₀ := id) (fun _ => rfl) a).symm
        (ofWord_toWord (G' := translatedComputad Q) (o₀ := id) (k₀ := id) (fun _ => rfl) b).symm)
      (.word (.gen x))

/-- Equal binary sentences have equal translations. -/
private theorem toSentence_heq {a b a' b' : FreeMonoidalCategory Q.gen₀} (ha : a = a')
    (hb : b = b') {f : BinarySentence Q.gen₁ a b} {f' : BinarySentence Q.gen₁ a' b'}
    (hf : HEq f f') :
    HEq (toSentence id (translatedHom Q) f) (toSentence id (translatedHom Q) f') := by
  subst ha hb
  cases hf
  rfl

/-- The sentences of `Q` are those of its computad. -/
theorem translatedSentence_bijective (a b : FreeMonoidalCategory Q.gen₀) :
    Function.Bijective fun f : BinarySentence Q.gen₁ a b =>
      toSentence id (translatedHom Q) f := by
  refine toSentence_bijective (G' := translatedComputad Q) (o₀ := id) (k₀ := id)
    (k₁ := readBack) (h₁ := translatedHom Q) (fun _ => rfl)
    (fun _ => rfl) (fun f => ?_) (fun {A B} f => ?_) a b
  · exact cast_heq _ _
  · cases f with
    | mk x =>
      exact (toSentence_heq (ofWord_toWord (fun _ => rfl) _) (ofWord_toWord (fun _ => rfl) _)
        (cast_heq _ _)).trans HEq.rfl

/-- Every generating 2-morphism of the computad is the translation of one of `Q`. -/
theorem isImage_translatedCell {A B : Canon.SymmetricMonoidalComputad.Word Q.gen₀}
    {G H : Canon.SymmetricMonoidalComputad.Sentence (TranslatedHom Q) A B}
    (η : TranslatedHom₂ Q G H) :
    IsImage (P' := (translatedComputad Q).freePresentation) id (translatedHom Q)
      (translatedCell Q) (.of η) := by
  cases η with
  | mk x => exact isImage_translate (P' := (translatedComputad Q).freePresentation) x

variable {N : SymMonBicat.{w, v, t}}

/-- The value of a word of `Q` is that of the word read in the computad. -/
private theorem word_eval (o : Q.gen₀ → N.carrier) : ∀ a : FreeMonoidalCategory Q.gen₀,
    N.evalWord o a = (toWord id a : Canon.SymmetricMonoidalComputad.Word Q.gen₀).eval o
  | .of _ => rfl
  | .unit => rfl
  | .tensor a b => congrArg₂ N.monoidal.tensorObj (word_eval o a) (word_eval o b)

/-- A model of `Q` matches an interpretation of its computad. -/
theorem exists_translatedModel (φ : Q.Model N) :
    ∃ J : (translatedComputad Q).freePresentation.Model N.carrier,
      Matches (P := (translatedComputad Q).freePresentation) id (translatedHom Q)
        (translatedCell Q) φ J := by
  let m : ∀ {A B : Canon.SymmetricMonoidalComputad.Word Q.gen₀}, TranslatedHom Q A B →
      (A.eval φ.obj ⟶ B.eval φ.obj) := fun {A B} h => match h with
    | .mk (a := a) (b := b) x =>
      cast (congrArg₂ (fun p q => p ⟶ q) (word_eval φ.obj a) (word_eval φ.obj b)) (φ.hom x)
  have hm : ∀ {a b : FreeMonoidalCategory Q.gen₀} (f : Q.gen₁ a b),
      HEq (φ.hom f) (m (TranslatedHom.mk f)) := fun _ => (cast_heq _ _).symm
  let K : (Canon.SymmetricMonoidalComputad.mk Q.gen₀ (TranslatedHom Q)
      (fun _ _ => PEmpty)).Interpretation N.carrier :=
    ⟨φ.obj, m, fun e => e.elim⟩
  have hs : ∀ {a b : FreeMonoidalCategory Q.gen₀} (f : BinarySentence Q.gen₁ a b),
      HEq (N.normHom φ.obj φ.hom f) (K.evalHom (toSentence id (translatedHom Q) f)) :=
    fun f => toSentence_eval (G' := Canon.SymmetricMonoidalComputad.mk Q.gen₀ (TranslatedHom Q)
      (fun _ _ => PEmpty)) id (translatedHom Q) K φ.obj (fun _ => rfl) φ.hom hm f
  have hz : ∀ {a b : FreeMonoidalCategory Q.gen₀} {f g : BinarySentence Q.gen₁ a b}
      (x : Q.gen₂ f g), ∃ z : K.evalHom (toSentence id (translatedHom Q) f) ⟶
          K.evalHom (toSentence id (translatedHom Q) g),
        HEq z (N.normCell φ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) φ.hom (φ.hom₂ x)) :=
    fun {a b f g} x => exists_heq_hom₂ (word_eval φ.obj a).symm (word_eval φ.obj b).symm
      (hs f).symm (hs g).symm _
  refine ⟨⟨⟨φ.obj, m, fun {A B G H} η => match η with | .mk x => (hz x).choose⟩,
    fun h => h.elim⟩, fun _ => rfl, hm, fun x => (hz x).choose_spec.symm⟩

end BordismPresentation.Universal
