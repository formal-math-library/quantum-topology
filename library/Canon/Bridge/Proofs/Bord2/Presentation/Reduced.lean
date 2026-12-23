import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedCells
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FromGenerators

/-!
# The oriented generators with one cusp flip at each point

The oriented computad with the 2D Morse relations on the first elbows, the four swallowtails, the
reversed cusp flip at each of the two points and the cusp inversions. These are the relations that
hold by hypothesis in a model of the oriented presentation of `Bordism.bordTwoOrientedComputad`;
the two remaining cusp flips follow from them.

## Main definitions

* `Canon.Bord2.Oriented.CellData.IsReduced`: the equations on the values of the generators.
* `Canon.Bord2.Oriented.reducedPresentation`: the oriented computad with these relations.
* `Canon.Bord2.Oriented.CellData.toReducedModel`: reduced cell data as a model.
* `Canon.Bord2.Oriented.reducedData`: the generators in the bicategory of the reduced presentation.

## Main results

* `Canon.Bord2.Oriented.isReduced_reducedData`: the generators satisfy the equations there.
-/

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

universe w v u

section Data

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]

/-- The equations of coherent cell data with, of the cusp flips on three strands to one, only the
one from the fold on the right to the fold on the left at each point. -/
structure CellData.IsReduced (D : CellData M) : Prop where
  /-- A cup and a saddle cancel on the coevaluation. -/
  cupSaddle : D.elbowCells.cupSaddle = 𝟙 D.coev
  /-- A cup and a saddle cancel on the evaluation. -/
  cupSaddleEv : D.elbowCells.cupSaddleEv = 𝟙 D.ev
  /-- A saddle and a cap cancel on the coevaluation. -/
  saddleCap : D.elbowCells.saddleCap = 𝟙 D.coev
  /-- A saddle and a cap cancel on the evaluation. -/
  saddleCapEv : D.elbowCells.saddleCapEv = 𝟙 D.ev
  /-- The swallowtail on the coevaluation. -/
  swallowtail : D.elbowCells.swallowtail = 𝟙 _
  /-- The swallowtail on the coevaluation, permuted. -/
  swallowtailRev : D.elbowCells.swallowtailRev = 𝟙 _
  /-- The swallowtail on the evaluation. -/
  swallowtailEv : D.elbowCells.swallowtailEv = 𝟙 D.ev
  /-- The swallowtail on the evaluation, permuted. -/
  swallowtailEvRev : D.elbowCells.swallowtailEvRev = 𝟙 D.ev
  /-- The reversed cusp flip at the positive point. -/
  cuspFlipPlusRev : D.elbowCells.flipCuspSaddleRev = D.elbowCells.flipSaddleCuspRev
  /-- The reversed cusp flip at the negative point. -/
  cuspFlipMinusRev : D.turnedCells.flipCuspSaddleRev = D.turnedCells.flipSaddleCuspRev
  /-- The cusps of the positive point are inverse. -/
  cuspPlus_hom_inv : D.cuspPlus.hom ≫ D.cuspPlus.inv = 𝟙 _
  /-- The cusps of the positive point are inverse. -/
  cuspPlus_inv_hom : D.cuspPlus.inv ≫ D.cuspPlus.hom = 𝟙 _
  /-- The cusps of the negative point are inverse. -/
  cuspMinus_hom_inv : D.cuspMinus.hom ≫ D.cuspMinus.inv = 𝟙 _
  /-- The cusps of the negative point are inverse. -/
  cuspMinus_inv_hom : D.cuspMinus.inv ≫ D.cuspMinus.hom = 𝟙 _

end Data

/-- The relations of the oriented presentation other than the Morse relations on turned elbows
and six of the eight cusp flips. -/
inductive ReducedRelation : ∀ {x y : Gen} {f g : x ⟶ y}, (f ⟶ g) → (f ⟶ g) → Prop
  /-- A cup and a saddle cancel on the coevaluation. -/
  | cupSaddle : ReducedRelation cells.cupSaddle (𝟙 coev)
  /-- A cup and a saddle cancel on the evaluation. -/
  | cupSaddleEv : ReducedRelation cells.cupSaddleEv (𝟙 ev)
  /-- A saddle and a cap cancel on the coevaluation. -/
  | saddleCap : ReducedRelation cells.saddleCap (𝟙 coev)
  /-- A saddle and a cap cancel on the evaluation. -/
  | saddleCapEv : ReducedRelation cells.saddleCapEv (𝟙 ev)
  /-- The swallowtail on the coevaluation. -/
  | swallowtail : ReducedRelation cells.swallowtail (𝟙 (coev ≫ braiding ptPlus ptMinus))
  /-- The swallowtail on the coevaluation, permuted. -/
  | swallowtailRev : ReducedRelation cells.swallowtailRev (𝟙 (coev ≫ braiding ptPlus ptMinus))
  /-- The swallowtail on the evaluation. -/
  | swallowtailEv : ReducedRelation cells.swallowtailEv (𝟙 ev)
  /-- The swallowtail on the evaluation, permuted. -/
  | swallowtailEvRev : ReducedRelation cells.swallowtailEvRev (𝟙 ev)
  /-- The reversed cusp flip at the positive point. -/
  | flipRev : ReducedRelation cells.flipCuspSaddleRev cells.flipSaddleCuspRev
  /-- The reversed cusp flip at the negative point. -/
  | flipTurnedRev : ReducedRelation cells.turn.flipCuspSaddleRev cells.turn.flipSaddleCuspRev
  /-- A zigzag of the positive point cancelled, then created. -/
  | cuspInversionPlus :
      ReducedRelation (cells.cuspFst.hom ≫ cells.cuspFst.inv)
        (𝟙 (zigzagFst ev (coev ≫ braiding ptPlus ptMinus)))
  /-- A zigzag of the positive point created, then cancelled. -/
  | cuspInversionPlus' : ReducedRelation (cells.cuspFst.inv ≫ cells.cuspFst.hom) (𝟙 (𝟙 ptPlus))
  /-- A zigzag of the negative point cancelled, then created. -/
  | cuspInversionMinus :
      ReducedRelation (cells.cuspSnd.hom ≫ cells.cuspSnd.inv)
        (𝟙 (zigzagSnd ev (coev ≫ braiding ptPlus ptMinus)))
  /-- A zigzag of the negative point created, then cancelled. -/
  | cuspInversionMinus' : ReducedRelation (cells.cuspSnd.inv ≫ cells.cuspSnd.hom) (𝟙 (𝟙 ptMinus))

/-- The oriented computad with the reduced relations. -/
def reducedPresentation : SymmetricMonoidalPresentation.{0} :=
  computad.presentation fun η θ ↦ ReducedRelation η θ

/-- Related 2-morphisms of the generators are equal in the reduced presentation. -/
theorem reduced_eq {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g} (h : ReducedRelation η θ) :
    toPresented (R := fun η θ => ReducedRelation η θ) η = toPresented θ :=
  toPresented_eq h

section Model

universe w₁ v₁ u₁

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] [SymmetricMonoidalBicategory M]

set_option maxHeartbeats 4000000 in
-- The values of the relations are long pastings that have to be unfolded.
/-- In reduced cell data every reduced relation holds. -/
theorem CellData.reducedRelation_eval {D : CellData M} (hD : D.IsReduced) {x y : Gen}
    {f g : x ⟶ y} {η θ : f ⟶ g} (h : ReducedRelation η θ) :
    evalCell (freeModel D.interpretation) η = evalCell (freeModel D.interpretation) θ := by
  cases h
  · apply hD.cupSaddle
  · apply hD.cupSaddleEv
  · apply hD.saddleCap
  · apply hD.saddleCapEv
  · apply hD.swallowtail
  · apply hD.swallowtailRev
  · apply hD.swallowtailEv
  · apply hD.swallowtailEvRev
  · apply hD.cuspFlipPlusRev
  · apply hD.cuspFlipMinusRev
  · apply hD.cuspPlus_hom_inv
  · apply hD.cuspPlus_inv_hom
  · apply hD.cuspMinus_hom_inv
  · apply hD.cuspMinus_inv_hom

/-- Reduced cell data as a model of the reduced presentation. -/
def CellData.toReducedModel (D : CellData M) (hD : D.IsReduced) : reducedPresentation.Model M where
  toInterpretation := D.interpretation
  rel h := CellData.reducedRelation_eval hD h

/-- The value of a 2-morphism of the generators in reduced cell data is that of its class. -/
theorem CellData.evalCell_toPresented {D : CellData M} (hD : D.IsReduced) {x y : Gen}
    {f g : x ⟶ y} (η : f ⟶ g) :
    HEq (evalCell (D.toReducedModel hD) (toPresented (R := fun η θ => ReducedRelation η θ) η))
      (evalCell (freeModel D.interpretation) η) := by
  induction η using Quotient.inductionOn
  rfl

/-- The values of the generators in a model of the reduced presentation. -/
abbrev CellData.ofReducedModel (I : reducedPresentation.Model M) : CellData M where
  plus := I.obj Point.plus
  minus := I.obj Point.minus
  ev := I.hom Elbow.ev
  coev := I.hom Elbow.coev
  saddle := ⟨I.hom₂ Cell.saddle, I.hom₂ Cell.saddle'⟩
  cup := I.hom₂ Cell.circleBirth
  cap := I.hom₂ Cell.circleDeath
  cuspPlus := ⟨I.hom₂ Cell.cuspPlusDeath, I.hom₂ Cell.cuspPlusBirth⟩
  cuspMinus := ⟨I.hom₂ Cell.cuspMinusDeath, I.hom₂ Cell.cuspMinusBirth⟩

/-- A reduced relation holds in every model. -/
theorem eval_reducedRelation (I : reducedPresentation.Model M) {x y : Gen} {f g : x ⟶ y}
    {η θ : f ⟶ g} (h : ReducedRelation η θ) :
    evalCell (freeModel I.toInterpretation) η = evalCell (freeModel I.toInterpretation) θ := by
  obtain ⟨η, rfl⟩ := Quotient.exists_rep η
  obtain ⟨θ, rfl⟩ := Quotient.exists_rep θ
  exact I.rel h

set_option maxHeartbeats 4000000 in
-- The values of the relations are long pastings that have to be unfolded.
/-- The values of the generators in a model of the reduced presentation are reduced. -/
theorem CellData.isReduced_ofModel (I : reducedPresentation.Model M) :
    (CellData.ofReducedModel I).IsReduced where
  cupSaddle := by apply eval_reducedRelation I .cupSaddle
  cupSaddleEv := by apply eval_reducedRelation I .cupSaddleEv
  saddleCap := by apply eval_reducedRelation I .saddleCap
  saddleCapEv := by apply eval_reducedRelation I .saddleCapEv
  swallowtail := by apply eval_reducedRelation I .swallowtail
  swallowtailRev := by apply eval_reducedRelation I .swallowtailRev
  swallowtailEv := by apply eval_reducedRelation I .swallowtailEv
  swallowtailEvRev := by apply eval_reducedRelation I .swallowtailEvRev
  cuspFlipPlusRev := by apply eval_reducedRelation I .flipRev
  cuspFlipMinusRev := by apply eval_reducedRelation I .flipTurnedRev
  cuspPlus_hom_inv := by apply eval_reducedRelation I .cuspInversionPlus
  cuspPlus_inv_hom := by apply eval_reducedRelation I .cuspInversionPlus'
  cuspMinus_hom_inv := by apply eval_reducedRelation I .cuspInversionMinus
  cuspMinus_inv_hom := by apply eval_reducedRelation I .cuspInversionMinus'

end Model

/-- The generators as cell data in the bicategory of the reduced presentation. -/
abbrev reducedData : CellData reducedPresentation.Free where
  plus := ⟨plusWord⟩
  minus := ⟨minusWord⟩
  ev := Free.ofHom (P := reducedPresentation) Elbow.ev
  coev := Free.ofHom (P := reducedPresentation) Elbow.coev
  saddle := ⟨Free.ofHom₂ (P := reducedPresentation) Cell.saddle,
    Free.ofHom₂ (P := reducedPresentation) Cell.saddle'⟩
  cup := Free.ofHom₂ (P := reducedPresentation) Cell.circleBirth
  cap := Free.ofHom₂ (P := reducedPresentation) Cell.circleDeath
  cuspPlus := ⟨Free.ofHom₂ (P := reducedPresentation) Cell.cuspPlusDeath,
    Free.ofHom₂ (P := reducedPresentation) Cell.cuspPlusBirth⟩
  cuspMinus := ⟨Free.ofHom₂ (P := reducedPresentation) Cell.cuspMinusDeath,
    Free.ofHom₂ (P := reducedPresentation) Cell.cuspMinusBirth⟩

/-- The generators satisfy the reduced relations in the reduced presentation. -/
theorem isReduced_reducedData : reducedData.IsReduced where
  cupSaddle := reduced_eq .cupSaddle
  cupSaddleEv := reduced_eq .cupSaddleEv
  saddleCap := reduced_eq .saddleCap
  saddleCapEv := reduced_eq .saddleCapEv
  swallowtail := reduced_eq .swallowtail
  swallowtailRev := reduced_eq .swallowtailRev
  swallowtailEv := reduced_eq .swallowtailEv
  swallowtailEvRev := reduced_eq .swallowtailEvRev
  cuspFlipPlusRev := reduced_eq .flipRev
  cuspFlipMinusRev := reduced_eq .flipTurnedRev
  cuspPlus_hom_inv := reduced_eq .cuspInversionPlus
  cuspPlus_inv_hom := reduced_eq .cuspInversionPlus'
  cuspMinus_hom_inv := reduced_eq .cuspInversionMinus
  cuspMinus_inv_hom := reduced_eq .cuspInversionMinus'

end Canon.Bord2.Oriented
