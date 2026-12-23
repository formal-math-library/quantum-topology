/-
The generators of the oriented bordism computad read among those of elbows and cusps.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Reduced.Flips
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.Coherence
import Canon.Geometry.Manifold.Bordism.OrientedPresentation

/-!
# The dictionary between the two oriented computads

The points, elbows and Morse generators of `Bordism.bordTwoOrientedComputad` are those of
`Canon.Bord2.Oriented.computad`. The zigzags differ by bracketing, and the cusp of the negative
point in the former is a cusp on the zigzag through the turned elbows, which in the latter is the
cusp of the negative point moved along coherence cells.

## Main definitions

* `Canon.Bridge.OrientedDictionary.point`, `Canon.Bridge.OrientedDictionary.elbow`,
  `Canon.Bridge.OrientedDictionary.cell`: the translations of the generators.

## Main results

* `Canon.Bridge.OrientedDictionary.bijective_word`,
  `Canon.Bridge.OrientedDictionary.bijective_sentence`: the translations are bijective.
-/

noncomputable section

open CategoryTheory Bicategory

namespace Canon.Bridge.OrientedDictionary

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalBicategoryData
open Canon.Bord2 Canon.Bord2.Oriented
open Bordism (BordTwoOrientedGen₁ BordTwoOrientedGen₂)
open Bordism.BordTwoOriented (zigzag pt cup)

/-- The point of a sign. -/
@[reducible]
def point : ULift.{1} Bool → Point
  | ⟨true⟩ => .plus
  | ⟨false⟩ => .minus

/-- The sign of a point. -/
@[reducible]
def sign : Point → ULift.{1} Bool
  | .plus => ⟨true⟩
  | .minus => ⟨false⟩

/-- An elbow read as a sentence. -/
@[reducible]
def elbow : ∀ {a b : FreeMonoidalCategory (ULift.{1} Bool)}, BordTwoOrientedGen₁ a b →
    Sentence Elbow (toWord point a) (toWord point b)
  | _, _, .ev => evSentence
  | _, _, .coev => coevSentence

/-- An elbow read as a binary sentence. -/
def elbowBack : ∀ {a b : Word Point}, Elbow a b →
    BinarySentence BordTwoOrientedGen₁ (ofWord (G' := computad) sign a) (ofWord (G' := computad) sign b)
  | _, _, .ev => Bordism.BordTwoOriented.ev
  | _, _, .coev => Bordism.BordTwoOriented.coev

/-- A sign is read back from its point. -/
theorem sign_point : Function.LeftInverse sign point
  | ⟨true⟩ => rfl
  | ⟨false⟩ => rfl

/-- A point is read back from its sign. -/
theorem point_sign : Function.RightInverse sign point
  | .plus => rfl
  | .minus => rfl

/-- The translation of words is bijective. -/
theorem bijective_word : Function.Bijective (toWord point) :=
  toWord_bijective (G' := computad) sign_point point_sign

/-- The translation of sentences is bijective. -/
theorem bijective_sentence (a b : FreeMonoidalCategory (ULift.{1} Bool)) :
    Function.Bijective fun f : BinarySentence BordTwoOrientedGen₁ a b =>
      toSentence point elbow f :=
  toSentence_bijective (G' := computad) (k₁ := elbowBack) sign_point point_sign
    (fun f => by cases f <;> rfl) (fun f => by cases f <;> rfl) a b

/-- A binary sentence as a 1-morphism on the generators of elbows and cusps. -/
abbrev sentence {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    (f : BinarySentence BordTwoOrientedGen₁ a b) :
    (⟨toWord point a⟩ : Gen) ⟶ ⟨toWord point b⟩ :=
  toSentence point elbow f

/-- Five composable 1-morphisms bracketed from the left at the first three are those bracketed
from the right. -/
abbrev rebracket {B : Type*} [Bicategory B] {u v w x y z : B} (f : u ⟶ v) (g : v ⟶ w) (h : w ⟶ x)
    (k : x ⟶ y) (l : y ⟶ z) : (((f ≫ g) ≫ h) ≫ k) ≫ l ≅ f ≫ g ≫ h ≫ k ≫ l :=
  α_ ((f ≫ g) ≫ h) k l ≪≫ α_ (f ≫ g) h (k ≫ l) ≪≫ α_ f g (h ≫ k ≫ l)

/-- The zigzag at the positive point, as a 1-morphism on the generators, is the first zigzag. -/
abbrev zigzagIsoPlus : sentence (zigzag true) ≅
    zigzagFst Oriented.ev (Oriented.coev ≫ braiding ptPlus ptMinus) :=
  rebracket (SymmetricMonoidalBicategoryData.rightUnitor ptPlus).hom
    (tensorHom (𝟙 ptPlus) (Oriented.coev ≫ braiding ptPlus ptMinus))
    (SymmetricMonoidalBicategoryData.associator ptPlus ptMinus ptPlus).inv
    (tensorHom Oriented.ev (𝟙 ptPlus)) (SymmetricMonoidalBicategoryData.leftUnitor ptPlus).hom

/-- The zigzag at the negative point, as a 1-morphism on the generators, is the first zigzag of
the turned elbows. -/
abbrev zigzagIsoMinus : sentence (zigzag false) ≅
    zigzagFst (braiding ptMinus ptPlus ≫ Oriented.ev) Oriented.coev :=
  rebracket (SymmetricMonoidalBicategoryData.rightUnitor ptMinus).hom
    (tensorHom (𝟙 ptMinus) Oriented.coev)
    (SymmetricMonoidalBicategoryData.associator ptMinus ptPlus ptMinus).inv
    (tensorHom (braiding ptMinus ptPlus ≫ Oriented.ev) (𝟙 ptMinus))
    (SymmetricMonoidalBicategoryData.leftUnitor ptMinus).hom

/-- The cusps on the zigzags of the binary sentences, on the generators of elbows and cusps. -/
def cusp : (s : Bool) → CellPair (sentence (zigzag s)) (sentence (BinarySentence.id (pt s)))
  | true => cells.cuspFst.congr zigzagIsoPlus (Iso.refl _)
  | false => cells.cuspSnd'.congr zigzagIsoMinus (Iso.refl _)

/-- A generating 2-morphism read as a paragraph. -/
def cell : ∀ {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    {f g : BinarySentence BordTwoOrientedGen₁ a b}, BordTwoOrientedGen₂ f g →
    computad.Paragraph (toSentence point elbow f) (toSentence point elbow g)
  | _, _, _, _, .birth => .of Cell.circleBirth
  | _, _, _, _, .death => .of Cell.circleDeath
  | _, _, _, _, .saddle => .of Cell.saddle
  | _, _, _, _, .cosaddle => .of Cell.saddle'
  | _, _, _, _, .cusp s => Quotient.out (cusp s).hom
  | _, _, _, _, .cuspInv s => Quotient.out (cusp s).inv

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] (D : CellData M)

/-- The value of the paragraph of a 2-morphism of the generators is that of the 2-morphism. -/
theorem eval₂_out {x y : Gen} {f g : x ⟶ y} (η : f ⟶ g) :
    HEq (D.interpretation.eval₂ (Quotient.out η))
      (Free.evalCell (freeModel D.interpretation) η) :=
  heq_of_eq (congrArg (Free.evalCell (freeModel D.interpretation)) (Quotient.out_eq η))

set_option maxHeartbeats 4000000 in
-- The values of the zigzag comparisons have to be unfolded.
/-- The values of the cusps on the binary sentences. -/
theorem eval₂_cell_cusp :
    D.interpretation.eval₂ (cell (.cusp true)) =
        (rebracket _ _ _ _ _).hom ≫ D.cuspPlus.hom ∧
      D.interpretation.eval₂ (cell (.cuspInv true)) =
        D.cuspPlus.inv ≫ (rebracket _ _ _ _ _).inv ∧
      D.interpretation.eval₂ (cell (.cusp false)) =
        (rebracket _ _ _ _ _).hom ≫ D.elbowCells.cuspSnd'.hom ∧
      D.interpretation.eval₂ (cell (.cuspInv false)) =
        D.elbowCells.cuspSnd'.inv ≫ (rebracket _ _ _ _ _).inv := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (eq_of_heq (eval₂_out D _)).trans ?_
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  · refine (eq_of_heq (eval₂_out D _)).trans ?_
    exact Category.id_comp _
  · refine (eq_of_heq (eval₂_out D _)).trans ?_
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  · refine (eq_of_heq (eval₂_out D _)).trans ?_
    exact Category.id_comp _

end Canon.Bridge.OrientedDictionary
