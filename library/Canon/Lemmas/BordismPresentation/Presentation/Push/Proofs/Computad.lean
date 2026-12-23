/-
Modular data as interpretations of the generators read with strict layers in view.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.Models
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# The generators as an unbundled computad

The coherence theory by strict layers is stated for unbundled computads.  The generators of the
anomaly-free modular presentation form one, `Push.generatorComputad`, and data `D` of a modular
object interpret it.  The value of a translated paragraph is the normalised value of the paragraph.

## Main definitions

* `Push.GeneratorHom`, `Push.generatorComputad`: the computad, with `Push.toGenerator`.
* `Push.interpretation`: its interpretation by data of a modular object.

## Main results

* `Push.eval₂_translate`: the value of a translated paragraph.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalComputad (Word Sentence)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- The word of one letter. -/
abbrev circle : Word PUnit.{u + 1} :=
  .of PUnit.unit

/-- The four generating 1-morphisms between words. -/
inductive GeneratorHom : Word PUnit.{u + 1} → Word PUnit.{u + 1} → Type u
  /-- The pants. -/
  | pants : GeneratorHom (.tensor circle circle) circle
  /-- The copants. -/
  | copants : GeneratorHom circle (.tensor circle circle)
  /-- The cup. -/
  | cup : GeneratorHom .unit circle
  /-- The cap. -/
  | cap : GeneratorHom circle .unit

/-- A generating 1-morphism read as a sentence. -/
def toGenerator : {a b : FreeMonoidalCategory PUnit.{u + 1}} → RibbonGen₁.{u} a b →
    Sentence GeneratorHom.{u} (Canon.Bridge.toWord (fun x => x) a)
      (Canon.Bridge.toWord (fun x => x) b)
  | _, _, .pants => .of .pants
  | _, _, .copants => .of .copants
  | _, _, .cup => .of .cup
  | _, _, .cap => .of .cap

/-- A binary sentence read as a sentence. -/
abbrev toLayered {a b : FreeMonoidalCategory PUnit.{u + 1}}
    (f : BinarySentence RibbonGen₁.{u} a b) :
    Sentence GeneratorHom.{u} (Canon.Bridge.toWord (fun x => x) a)
      (Canon.Bridge.toWord (fun x => x) b) :=
  Canon.Bridge.toSentence (fun x => x) toGenerator f

/-- The generating 2-morphisms between the sentences read from the presentation. -/
inductive GeneratorCell : {a b : Word PUnit.{u + 1}} → Sentence GeneratorHom.{u} a b →
    Sentence GeneratorHom.{u} a b → Type u
  /-- A generating 2-morphism of the presentation. -/
  | gen {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
      (e : RibbonGen₂ f g) : GeneratorCell (toLayered f) (toLayered g)

/-- The generators as an unbundled computad. -/
abbrev generatorComputad : Canon.SymmetricMonoidalComputad.{u} where
  Obj := PUnit
  Hom := GeneratorHom
  Hom₂ := GeneratorCell

/-- A generating 2-morphism read as a paragraph. -/
def toCell {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
    (e : RibbonGen₂ f g) : generatorComputad.Paragraph (toLayered f) (toLayered g) :=
  .of (.gen e)

/-- A paragraph read as a paragraph of the computad. -/
abbrev translate {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (p : Paragraph RibbonGen₂.{u} f g) :
    generatorComputad.Paragraph (toLayered f) (toLayered g) :=
  Canon.Bridge.toParagraph (G' := generatorComputad) (fun x => x) (fun e => toGenerator e)
    (fun e => toCell e) p

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The value of a generating 1-morphism. -/
@[reducible]
def generatorValue : {a b : Word PUnit.{u + 1}} → GeneratorHom a b →
    ((a.eval fun _ => D.obj) ⟶ (b.eval fun _ => D.obj))
  | _, _, .pants => D.mul
  | _, _, .copants => D.comul
  | _, _, .cup => D.unit
  | _, _, .cap => D.counit

theorem toWord_eval' (a : FreeMonoidalCategory PUnit.{u + 1}) :
    N.evalWord (fun _ => D.obj) a =
      (Canon.Bridge.toWord (fun x : PUnit.{u + 1} => x) a).eval fun _ => D.obj := by
  induction a with
  | of x => rfl
  | unit => rfl
  | tensor a b iha ihb => exact congrArg₂ N.monoidal.tensorObj iha ihb

/-- An interpretation without values of the 2-morphisms, to state the types of these. -/
def homOnly :
    ({ generatorComputad.{u} with Hom₂ := fun _ _ => PEmpty } :
      Canon.SymmetricMonoidalComputad.{u}).Interpretation
    N.carrier where
  obj _ := D.obj
  hom := generatorValue D
  hom₂ x := x.elim

theorem toLayered_eval {a b : FreeMonoidalCategory PUnit.{u + 1}}
    (f : BinarySentence RibbonGen₁.{u} a b) :
    HEq (N.normHom (fun _ => D.obj) (dataHom D) f)
      ((toLayered f).eval (fun _ => D.obj) (generatorValue D)) :=
  Canon.Bridge.toSentence_eval
    (G' := ({ generatorComputad.{u} with Hom₂ := fun _ _ => PEmpty } :
      Canon.SymmetricMonoidalComputad.{u})) (fun x => x) (fun e => toGenerator e) (homOnly D)
        (fun _ => D.obj)
    (fun _ => rfl) (dataHom D) (fun x => by cases x <;> exact HEq.rfl) f

/-- The value of a generating 2-morphism exists. -/
theorem exists_cellValue {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (e : RibbonGen₂ f g) :
    ∃ z : (toLayered f).eval (fun _ => D.obj) (generatorValue D) ⟶
        (toLayered g).eval (fun _ => D.obj) (generatorValue D),
      HEq z (N.normCell (fun _ => D.obj) (fun _ => 𝟙 _) (fun _ => Iso.refl _) (dataHom D)
        (dataHom₂ D e)) :=
  Canon.Bridge.exists_heq_hom₂ (toWord_eval' D a).symm (toWord_eval' D b).symm
    (toLayered_eval D f).symm (toLayered_eval D g).symm _

/-- The interpretation of the computad by data of a modular object. -/
@[reducible]
def interpretation : generatorComputad.{u}.Interpretation N.carrier where
  obj _ := D.obj
  hom := generatorValue D
  hom₂ := fun x => match x with
    | .gen e => (exists_cellValue D e).choose

/-- The value of a translated paragraph is the normalised value of the paragraph. -/
theorem eval₂_translate {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (p : Paragraph RibbonGen₂.{u} f g) :
    HEq (N.normCell (fun _ => D.obj) (fun _ => 𝟙 _) (fun _ => Iso.refl _) (dataHom D)
        (dataValue D p)) ((interpretation D).eval₂ (translate p)) :=
  Canon.Bridge.toParagraph_eval (G' := generatorComputad) (fun x => x) (fun e => toGenerator e)
    (fun e => toCell e) (interpretation D)
    (fun _ => D.obj) (fun _ => rfl) (dataHom D) (fun x => by cases x <;> exact HEq.rfl)
    (fun _ => 𝟙 _) (fun _ => Iso.refl _) (dataHom₂ D)
    (fun e => (exists_cellValue D e).choose_spec.symm) p

end BordismPresentation.Push
