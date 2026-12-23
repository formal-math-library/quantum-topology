/-
The presentation of a fully dual pair with chosen adjoints of the evaluation.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Swallowtail
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModel
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Relations
import Canon.Other.Proofs.TQFT.Extended.Presentation.Oriented

/-!
# The free symmetric monoidal bicategory on a coherent fully dual pair

The data are a coherent dual pair on two objects together with a left adjoint and a right adjoint
of its evaluation.  As adjoints are unique up to one isomorphism, no equation between the two
adjunctions and the cusps is imposed, and the Serre automorphism and its inverse are composites.

## Main definitions

* `CobordismLow.FreeFramed.presentation`: the presentation.
* `CobordismLow.FullyDualData`: the values of the generators with the relations between them.
* `CobordismLow.FullyDualData.toModel`, `CobordismLow.FullyDualData.ofModel`: such data are the
  models of the presentation.
-/

universe w v u

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData

/-- A coherent dual pair together with adjoints on both sides of its evaluation.  The
coevaluation is kept with the first object first, as the two adjoints are. -/
structure FullyDualData (M : Type u) [Bicategory.{w, v} M]
    [SymmetricMonoidalBicategoryData M] where
  /-- The object. -/
  plus : M
  /-- Its dual. -/
  minus : M
  /-- The evaluation. -/
  ev : tensorObj plus minus ⟶ unit
  /-- The coevaluation, the object first. -/
  coev : unit ⟶ tensorObj plus minus
  /-- The right adjoint of the evaluation. -/
  evRight : unit ⟶ tensorObj plus minus
  /-- The left adjoint of the evaluation. -/
  evLeft : unit ⟶ tensorObj plus minus
  /-- The cusp of the object. -/
  cuspPlus : zigzagFst ev (coev ≫ braiding plus minus) ≅ 𝟙 plus
  /-- The cusp of the dual. -/
  cuspMinus : zigzagSnd ev (coev ≫ braiding plus minus) ≅ 𝟙 minus
  /-- The evaluation is left adjoint to `evRight`. -/
  adjRight : ev ⊣ evRight
  /-- `evLeft` is left adjoint to the evaluation. -/
  adjLeft : evLeft ⊣ ev
  /-- The swallowtail on the coevaluation. -/
  swallowtail :
    swallowtailCell ev (coev ≫ braiding plus minus) cuspPlus.inv cuspMinus.hom = 𝟙 _

namespace FreeFramed

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2.Oriented (Point plusWord minusWord)

/-- The generating 1-morphisms: the evaluation, the coevaluation and the two adjoints of the
evaluation. -/
inductive Elbow : Word Point → Word Point → Type
  /-- The evaluation. -/
  | ev : Elbow (.tensor plusWord minusWord) .unit
  /-- The coevaluation, the positive point first. -/
  | coev : Elbow .unit (.tensor plusWord minusWord)
  /-- The right adjoint of the evaluation. -/
  | evRight : Elbow .unit (.tensor plusWord minusWord)
  /-- The left adjoint of the evaluation. -/
  | evLeft : Elbow .unit (.tensor plusWord minusWord)

/-- The evaluation, as a sentence. -/
abbrev evSentence : Sentence Elbow (.tensor plusWord minusWord) .unit := .of .ev

/-- The coevaluation with the negative point first, as a sentence. -/
abbrev coevTurned : Sentence Elbow .unit (.tensor minusWord plusWord) :=
  .comp (.of .coev) (.braiding plusWord minusWord)

/-- The zigzag of the positive point, as a sentence. -/
abbrev zigzagPlus : Sentence Elbow plusWord plusWord :=
  .comp (.rightUnitor plusWord) (.comp (.tensor (.id plusWord) coevTurned)
    (.comp (.assocInv plusWord minusWord plusWord)
      (.comp (.tensor evSentence (.id plusWord)) (.leftUnitor plusWord))))

/-- The zigzag of the negative point, as a sentence. -/
abbrev zigzagMinus : Sentence Elbow minusWord minusWord :=
  .comp (.leftUnitorInv minusWord) (.comp (.tensor coevTurned (.id minusWord))
    (.comp (.assoc minusWord plusWord minusWord)
      (.comp (.tensor (.id minusWord) evSentence) (.rightUnitorInv minusWord))))

/-- The generating 2-morphisms: the cusps, their inverses, and the units and counits of the two
adjunctions. -/
inductive Cell : ∀ {x y : Word Point}, Sentence Elbow x y → Sentence Elbow x y → Type
  /-- A cusp cancels a zigzag of the positive point. -/
  | cuspPlusDeath : Cell zigzagPlus (.id plusWord)
  /-- A cusp creates a zigzag of the positive point. -/
  | cuspPlusBirth : Cell (.id plusWord) zigzagPlus
  /-- A cusp cancels a zigzag of the negative point. -/
  | cuspMinusDeath : Cell zigzagMinus (.id minusWord)
  /-- A cusp creates a zigzag of the negative point. -/
  | cuspMinusBirth : Cell (.id minusWord) zigzagMinus
  /-- The unit of the adjunction with the right adjoint. -/
  | rightUnit : Cell (.id (.tensor plusWord minusWord)) (.comp evSentence (.of .evRight))
  /-- The counit of the adjunction with the right adjoint. -/
  | rightCounit : Cell (.comp (.of .evRight) evSentence) (.id .unit)
  /-- The unit of the adjunction with the left adjoint. -/
  | leftUnit : Cell (.id .unit) (.comp (.of .evLeft) evSentence)
  /-- The counit of the adjunction with the left adjoint. -/
  | leftCounit : Cell (.comp evSentence (.of .evLeft)) (.id (.tensor plusWord minusWord))

/-- The generators of a fully dual pair. -/
def computad : SymmetricMonoidalComputad.{0} where
  Obj := Point
  Hom := Elbow
  Hom₂ := Cell

/-- The bicategory on the generators alone. -/
abbrev Gen : Type := computad.freePresentation.Free

/-- The positive point. -/
abbrev ptPlus : Gen := ⟨plusWord⟩

/-- The negative point. -/
abbrev ptMinus : Gen := ⟨minusWord⟩

/-- The evaluation. -/
abbrev ev : tensorObj ptPlus ptMinus ⟶ (unit : Gen) :=
  ofHom (P := computad.freePresentation) Elbow.ev

/-- The coevaluation. -/
abbrev coev : (unit : Gen) ⟶ tensorObj ptPlus ptMinus :=
  ofHom (P := computad.freePresentation) Elbow.coev

/-- The right adjoint of the evaluation. -/
abbrev evRight : (unit : Gen) ⟶ tensorObj ptPlus ptMinus :=
  ofHom (P := computad.freePresentation) Elbow.evRight

/-- The left adjoint of the evaluation. -/
abbrev evLeft : (unit : Gen) ⟶ tensorObj ptPlus ptMinus :=
  ofHom (P := computad.freePresentation) Elbow.evLeft

/-- A generator as a 2-morphism. -/
abbrev gen {x y : Gen} {f g : x ⟶ y} (η : Cell f g) : f ⟶ g :=
  ofHom₂ (P := computad.freePresentation) η

/-- The generating relations: inverse cusps, one swallowtail and the four triangle equations. -/
inductive Relation : ∀ {x y : Gen} {f g : x ⟶ y}, (f ⟶ g) → (f ⟶ g) → Prop
  /-- A zigzag of the positive point cancelled, then created. -/
  | cuspPlus : Relation
      ((gen .cuspPlusDeath : zigzagFst ev (coev ≫ braiding ptPlus ptMinus) ⟶ 𝟙 ptPlus) ≫
        gen .cuspPlusBirth) (𝟙 _)
  /-- A zigzag of the positive point created, then cancelled. -/
  | cuspPlus' : Relation
      ((gen .cuspPlusBirth : 𝟙 ptPlus ⟶ zigzagFst ev (coev ≫ braiding ptPlus ptMinus)) ≫
        gen .cuspPlusDeath) (𝟙 _)
  /-- A zigzag of the negative point cancelled, then created. -/
  | cuspMinus : Relation
      ((gen .cuspMinusDeath : zigzagSnd ev (coev ≫ braiding ptPlus ptMinus) ⟶ 𝟙 ptMinus) ≫
        gen .cuspMinusBirth) (𝟙 _)
  /-- A zigzag of the negative point created, then cancelled. -/
  | cuspMinus' : Relation
      ((gen .cuspMinusBirth : 𝟙 ptMinus ⟶ zigzagSnd ev (coev ≫ braiding ptPlus ptMinus)) ≫
        gen .cuspMinusDeath) (𝟙 _)
  /-- The swallowtail on the coevaluation. -/
  | swallowtail : Relation
      (swallowtailCell ev (coev ≫ braiding ptPlus ptMinus) (gen .cuspPlusBirth)
        (gen .cuspMinusDeath)) (𝟙 _)
  /-- The first triangle of the adjunction with the right adjoint. -/
  | rightFst : Relation
      (leftZigzag (f := ev) (g := evRight) (gen .rightUnit) (gen .rightCounit))
      ((λ_ ev).hom ≫ (ρ_ ev).inv)
  /-- The second triangle of the adjunction with the right adjoint. -/
  | rightSnd : Relation
      (rightZigzag (f := ev) (g := evRight) (gen .rightUnit) (gen .rightCounit))
      ((ρ_ evRight).hom ≫ (λ_ evRight).inv)
  /-- The first triangle of the adjunction with the left adjoint. -/
  | leftFst : Relation
      (leftZigzag (f := evLeft) (g := ev) (gen .leftUnit) (gen .leftCounit))
      ((λ_ evLeft).hom ≫ (ρ_ evLeft).inv)
  /-- The second triangle of the adjunction with the left adjoint. -/
  | leftSnd : Relation
      (rightZigzag (f := evLeft) (g := ev) (gen .leftUnit) (gen .leftCounit))
      ((ρ_ ev).hom ≫ (λ_ ev).inv)

/-- The presentation of a fully dual pair. -/
def presentation : SymmetricMonoidalPresentation.{0} :=
  computad.presentation fun η θ ↦ Relation η θ

end FreeFramed

namespace FullyDualData

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
open Canon.Bord2.Oriented (Point plusWord minusWord)

section Data

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  (D : FullyDualData M)

/-- The values of the points. -/
@[reducible]
def obj : Point → M
  | .plus => D.plus
  | .minus => D.minus

/-- The values of the four generating 1-morphisms. -/
@[reducible]
def hom : ∀ {a b : Word Point}, FreeFramed.Elbow a b → (a.eval D.obj ⟶ b.eval D.obj)
  | _, _, .ev => D.ev
  | _, _, .coev => D.coev
  | _, _, .evRight => D.evRight
  | _, _, .evLeft => D.evLeft

/-- Fully dual data as an interpretation of the generators. -/
@[reducible]
def interpretation : FreeFramed.computad.Interpretation M where
  obj := D.obj
  hom := D.hom
  hom₂ η := match η with
    | .cuspPlusDeath => D.cuspPlus.hom
    | .cuspPlusBirth => D.cuspPlus.inv
    | .cuspMinusDeath => D.cuspMinus.hom
    | .cuspMinusBirth => D.cuspMinus.inv
    | .rightUnit => D.adjRight.unit
    | .rightCounit => D.adjRight.counit
    | .leftUnit => D.adjLeft.unit
    | .leftCounit => D.adjLeft.counit

end Data

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- An interpretation of the generators, as a model of the presentation without relations. -/
abbrev freeModel (I : FreeFramed.computad.Interpretation M) :
    FreeFramed.computad.freePresentation.Model M :=
  ⟨I, fun h => h.elim⟩

set_option maxHeartbeats 4000000 in
-- The values of the relations are long pastings that have to be unfolded.
/-- In fully dual data every relation holds. -/
theorem relation_eval (D : FullyDualData M) {x y : FreeFramed.Gen} {f g : x ⟶ y} {η θ : f ⟶ g}
    (h : FreeFramed.Relation η θ) :
    Free.evalCell (freeModel D.interpretation) η = Free.evalCell (freeModel D.interpretation) θ :=
  by
  cases h
  · apply D.cuspPlus.hom_inv_id
  · apply D.cuspPlus.inv_hom_id
  · apply D.cuspMinus.hom_inv_id
  · apply D.cuspMinus.inv_hom_id
  · apply D.swallowtail
  · apply D.adjRight.left_triangle
  · apply D.adjRight.right_triangle
  · apply D.adjLeft.left_triangle
  · apply D.adjLeft.right_triangle

/-- Fully dual data as a model of the presentation. -/
def toModel (D : FullyDualData M) : FreeFramed.presentation.Model M where
  toInterpretation := D.interpretation
  rel h := D.relation_eval h

/-- A relation holds in every model. -/
theorem eval_relation (I : FreeFramed.presentation.Model M) {x y : FreeFramed.Gen} {f g : x ⟶ y}
    {η θ : f ⟶ g} (h : FreeFramed.Relation η θ) :
    Free.evalCell (freeModel I.toInterpretation) η =
      Free.evalCell (freeModel I.toInterpretation) θ := by
  obtain ⟨η, rfl⟩ := Quotient.exists_rep η
  obtain ⟨θ, rfl⟩ := Quotient.exists_rep θ
  exact I.rel h

set_option maxHeartbeats 4000000 in
-- The values of the relations are long pastings that have to be unfolded.
/-- The values of the generators in a model form fully dual data. -/
def ofModel (I : FreeFramed.presentation.Model M) : FullyDualData M where
  plus := I.obj Point.plus
  minus := I.obj Point.minus
  ev := I.hom FreeFramed.Elbow.ev
  coev := I.hom FreeFramed.Elbow.coev
  evRight := I.hom FreeFramed.Elbow.evRight
  evLeft := I.hom FreeFramed.Elbow.evLeft
  cuspPlus :=
    { hom := I.hom₂ FreeFramed.Cell.cuspPlusDeath
      inv := I.hom₂ FreeFramed.Cell.cuspPlusBirth
      hom_inv_id := by apply eval_relation I .cuspPlus
      inv_hom_id := by apply eval_relation I .cuspPlus' }
  cuspMinus :=
    { hom := I.hom₂ FreeFramed.Cell.cuspMinusDeath
      inv := I.hom₂ FreeFramed.Cell.cuspMinusBirth
      hom_inv_id := by apply eval_relation I .cuspMinus
      inv_hom_id := by apply eval_relation I .cuspMinus' }
  adjRight :=
    { unit := I.hom₂ FreeFramed.Cell.rightUnit
      counit := I.hom₂ FreeFramed.Cell.rightCounit
      left_triangle := by apply eval_relation I .rightFst
      right_triangle := by apply eval_relation I .rightSnd }
  adjLeft :=
    { unit := I.hom₂ FreeFramed.Cell.leftUnit
      counit := I.hom₂ FreeFramed.Cell.leftCounit
      left_triangle := by apply eval_relation I .leftFst
      right_triangle := by apply eval_relation I .leftSnd }
  swallowtail := by apply eval_relation I .swallowtail

end FullyDualData

namespace FreeFramed

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation

/-- The fully dual data of the presented bicategory. -/
abbrev universalData : FullyDualData presentation.Free :=
  FullyDualData.ofModel (Free.universalModel (P := presentation))

/-- The cells of the universal model are the generating 2-morphisms. -/
theorem universalModel_hom₂ {a b : Word Canon.Bord2.Oriented.Point} {p q : Sentence Elbow a b}
    (η : Cell p q) :
    HEq ((Free.universalModel (P := presentation)).hom₂ η)
      (Free.ofHom₂ (P := presentation) (a := ⟨a⟩) (b := ⟨b⟩) η) := by
  cases η <;>
    exact heq_of_eq (Free.cell_eq fun M _ _ I => by
      dsimp [SymmetricMonoidalPresentation.fromNormalise,
        SymmetricMonoidalPresentation.toNormalise, SymmetricMonoidalPresentation.normalise,
        Interpretation.eval₂, Interpretation.evalHom]
      simp [HomFunctor.tensorHom₂_id]
      rfl)

end FreeFramed

end CobordismLow
