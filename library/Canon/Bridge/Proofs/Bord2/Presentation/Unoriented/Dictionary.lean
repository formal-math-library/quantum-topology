/-
The generators of the unoriented bordism presentation read among those of elbows, cusps and twists.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Unoriented.Reduced
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.Coherence
import Canon.FurtherNotions.UnorientedPresentation

/-!
# The dictionary between the two unoriented presentations

The generators of `FurtherNotions.UnorientedBordism.presentation` are those of
`Canon.Bord2.Unoriented.computad`, but for the bracketing of the zigzag of its cusps. Hence they
are also read in a computad in which this zigzag has the bracketing that they give it.

## Main definitions

* `Canon.Bridge.UnorientedDictionary.point`, `Canon.Bridge.UnorientedDictionary.elbow`,
  `Canon.Bridge.UnorientedDictionary.cell`: the translations of the generators.
* `Canon.Bridge.UnorientedDictionary.plainComputad`, `Canon.Bridge.UnorientedDictionary.plainCell`:
  the computad with the generators of the bordism presentation, and the translation into it.

## Main results

* `Canon.Bridge.UnorientedDictionary.bijective_word`,
  `Canon.Bridge.UnorientedDictionary.bijective_sentence`: the translations are bijective.
-/

noncomputable section

open CategoryTheory Bicategory

namespace Canon.Bridge.UnorientedDictionary

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalBicategoryData
open Canon.Bord2 Canon.Bord2.Unoriented
open Bordism (BordTwoGen₁)
open Bordism.BordTwo (zigzagOne leftElbow rightElbow)
open FurtherNotions.UnorientedBordism (Generator)

/-- The point. -/
@[reducible]
def point : PUnit.{2} → Unit := fun _ => ()

/-- An elbow read as a sentence. -/
@[reducible]
def elbow : ∀ {a b : FreeMonoidalCategory PUnit.{2}}, BordTwoGen₁ a b →
    Sentence Elbow (toWord point a) (toWord point b)
  | _, _, .right => evSentence
  | _, _, .left => coevSentence

/-- An elbow read as a binary sentence. -/
def elbowBack : ∀ {a b : Word Unit}, Elbow a b →
    BinarySentence BordTwoGen₁ (ofWord (G' := computad) (fun _ => PUnit.unit) a)
      (ofWord (G' := computad) (fun _ => PUnit.unit) b)
  | _, _, .ev => leftElbow
  | _, _, .coev => rightElbow

/-- The translation of words is bijective. -/
theorem bijective_word : Function.Bijective (toWord point) :=
  toWord_bijective (G' := computad) (k₀ := fun _ => PUnit.unit) (fun _ => rfl) (fun _ => rfl)

/-- The translation of sentences is bijective. -/
theorem bijective_sentence (a b : FreeMonoidalCategory PUnit.{2}) :
    Function.Bijective fun f : BinarySentence BordTwoGen₁ a b => toSentence point elbow f :=
  toSentence_bijective (G' := computad) (k₁ := elbowBack) (fun _ => rfl) (fun _ => rfl)
    (fun f => by cases f <;> rfl) (fun f => by cases f <;> rfl) a b

/-- A binary sentence as a 1-morphism on the generators. -/
abbrev sentence {a b : FreeMonoidalCategory PUnit.{2}} (f : BinarySentence BordTwoGen₁ a b) :
    (⟨toWord point a⟩ : Gen) ⟶ ⟨toWord point b⟩ :=
  toSentence point elbow f

/-- Five composable 1-morphisms bracketed from the left at the first three are those bracketed
from the right. -/
abbrev rebracket {B : Type*} [Bicategory B] {u v w x y z : B} (f : u ⟶ v) (g : v ⟶ w) (h : w ⟶ x)
    (k : x ⟶ y) (l : y ⟶ z) : (((f ≫ g) ≫ h) ≫ k) ≫ l ≅ f ≫ g ≫ h ≫ k ≫ l :=
  α_ ((f ≫ g) ≫ h) k l ≪≫ α_ (f ≫ g) h (k ≫ l) ≪≫ α_ f g (h ≫ k ≫ l)

/-- The first zigzag of the binary sentences is the first zigzag. -/
abbrev zigzagIsoFst : sentence zigzagOne ≅ zigzagFst Unoriented.ev Unoriented.coev :=
  rebracket (SymmetricMonoidalBicategoryData.rightUnitor Unoriented.pt).hom
    (tensorHom (𝟙 Unoriented.pt) Unoriented.coev)
    (SymmetricMonoidalBicategoryData.associator Unoriented.pt Unoriented.pt Unoriented.pt).inv
    (tensorHom Unoriented.ev (𝟙 Unoriented.pt))
    (SymmetricMonoidalBicategoryData.leftUnitor Unoriented.pt).hom

/-- The cusps on the zigzag of the binary sentences. -/
def cuspOne : CellPair (sentence zigzagOne) (sentence (BinarySentence.id Bordism.BordTwo.pt)) :=
  cells.cuspFst.congr zigzagIsoFst (Iso.refl _)

/-- A generating 2-morphism read as a paragraph. -/
def cell : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b},
    Generator f g → computad.Paragraph (toSentence point elbow f) (toSentence point elbow g)
  | _, _, _, _, .birth => .of Cell.cup
  | _, _, _, _, .death => .of Cell.cap
  | _, _, _, _, .saddle => .of Cell.saddle
  | _, _, _, _, .cosaddle => .of Cell.saddle'
  | _, _, _, _, .cusp => Quotient.out cuspOne.hom
  | _, _, _, _, .cuspInv => Quotient.out cuspOne.inv
  | _, _, _, _, .symmetryR => .of Cell.coevUntwist
  | _, _, _, _, .symmetryRInv => .of Cell.coevTwist
  | _, _, _, _, .symmetryL => .of Cell.evUntwist
  | _, _, _, _, .symmetryLInv => .of Cell.evTwist

/-- The generators of the bordism presentation between translated sentences. -/
inductive PlainCell : ∀ {x y : Word Unit}, Sentence Elbow x y → Sentence Elbow x y → Type
  /-- A circle is born. -/
  | birth : PlainCell (.id .unit) (.comp coevSentence evSentence)
  /-- A circle dies. -/
  | death : PlainCell (.comp coevSentence evSentence) (.id .unit)
  /-- A saddle separates two elbows. -/
  | saddle : PlainCell (.comp evSentence coevSentence) (.id (.tensor ptWord ptWord))
  /-- A saddle joins two strands into elbows. -/
  | cosaddle : PlainCell (.id (.tensor ptWord ptWord)) (.comp evSentence coevSentence)
  /-- The zigzag is cancelled. -/
  | cusp : PlainCell (toSentence point elbow zigzagOne) (.id ptWord)
  /-- The zigzag is created. -/
  | cuspInv : PlainCell (.id ptWord) (toSentence point elbow zigzagOne)
  /-- The twist of the coevaluation is removed. -/
  | symmetryR : PlainCell (.comp coevSentence (.braiding ptWord ptWord)) coevSentence
  /-- The coevaluation is twisted. -/
  | symmetryRInv : PlainCell coevSentence (.comp coevSentence (.braiding ptWord ptWord))
  /-- The twist of the evaluation is removed. -/
  | symmetryL : PlainCell (.comp (.braiding ptWord ptWord) evSentence) evSentence
  /-- The evaluation is twisted. -/
  | symmetryLInv : PlainCell evSentence (.comp (.braiding ptWord ptWord) evSentence)

/-- The computad of the point, the elbows and the generators of the bordism presentation. -/
@[reducible]
def plainComputad : SymmetricMonoidalComputad.{0} where
  Obj := Unit
  Hom := Elbow
  Hom₂ := PlainCell

/-- A generating 2-morphism read in the computad with the same generators. -/
def plainCell : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b},
    Generator f g → plainComputad.Paragraph (toSentence point elbow f) (toSentence point elbow g)
  | _, _, _, _, .birth => .of PlainCell.birth
  | _, _, _, _, .death => .of PlainCell.death
  | _, _, _, _, .saddle => .of PlainCell.saddle
  | _, _, _, _, .cosaddle => .of PlainCell.cosaddle
  | _, _, _, _, .cusp => .of PlainCell.cusp
  | _, _, _, _, .cuspInv => .of PlainCell.cuspInv
  | _, _, _, _, .symmetryR => .of PlainCell.symmetryR
  | _, _, _, _, .symmetryRInv => .of PlainCell.symmetryRInv
  | _, _, _, _, .symmetryL => .of PlainCell.symmetryL
  | _, _, _, _, .symmetryLInv => .of PlainCell.symmetryLInv

universe w v t

variable {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  (J : computad.Interpretation M)

/-- The value of the paragraph of a 2-morphism of the generators is that of the 2-morphism. -/
theorem eval₂_out {x y : Gen} {f g : x ⟶ y} (η : f ⟶ g) :
    HEq (J.eval₂ (Quotient.out η)) (Free.evalCell (freeModel J) η) :=
  heq_of_eq (congrArg (Free.evalCell (freeModel J)) (Quotient.out_eq η))

set_option maxHeartbeats 4000000 in
-- The value of the zigzag comparison has to be unfolded.
/-- The values of the cusps on the binary sentences. -/
theorem eval₂_cell_cusp :
    J.eval₂ (cell .cusp) = (rebracket _ _ _ _ _).hom ≫ (cellsOf J).cuspFst.hom ∧
      J.eval₂ (cell .cuspInv) = (cellsOf J).cuspFst.inv ≫ (rebracket _ _ _ _ _).inv := by
  refine ⟨?_, ?_⟩
  · refine (eq_of_heq (eval₂_out J _)).trans ?_
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  · refine (eq_of_heq (eval₂_out J _)).trans ?_
    exact Category.id_comp _

end Canon.Bridge.UnorientedDictionary
