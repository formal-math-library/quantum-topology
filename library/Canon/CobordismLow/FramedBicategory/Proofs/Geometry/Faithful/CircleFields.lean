import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Moves
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.CircleValues
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Evaluation

/-!
# The circle operations of fully dual data in a model by framed bordisms

For fully dual data in a presented bicategory with a model by framed bordisms, read along
isomorphisms of the values of the circles with composites of bordisms over the oriented elbows,
the values of the operations on the circles of the data are those which
`FramedFrobenius.OverCircle` asks for `FullyDualData.frobeniusOfTurns`.

## Main results

* `CobordismLow.FullyDualData.underlies_mul`, `underlies_one`, `underlies_counit`,
  `underlies_pair`: the fields.
-/

open CategoryTheory Bicategory MonoidalCategory
open Canon Canon.Bord2 Canon.SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategoryData
open scoped MonObj ComonObj
open Functor.OplaxMonoidal (δ)

noncomputable section

namespace CobordismLow.FullyDualData

attribute [local instance] FramedModel.orientedCircleMonObj FramedModel.orientedCircleComonObj

variable {Pr : SymmetricMonoidalPresentation} [SymmetricMonoidalBicategory FramedPoints]
  (I : Pr.Model FramedPoints) (D : FullyDualData Pr.Free)
  {σ : ℤ → ((unit : FramedPoints) ⟶ I.evalObj (tensorObj D.plus D.minus).word)}
  {v : I.evalObj (tensorObj D.plus D.minus).word ⟶ (unit : FramedPoints)}
  (a : ∀ n, I.evalHom (D.evLeft ≫ D.circlePowers.pow (n, 0)) ≅ σ n)
  (κ : I.evalHom D.ev ≅ v)

/-- The values of the circles as composites of elbows. -/
def valueIso (q : ℤ) :
    (endEval I).obj (D.circlePowers.circle D.adjLeft q) ≅
      (σ q ≫ v : (unit : FramedPoints) ⟶ unit) :=
  circleValue I D.circlePowers D.adjLeft a κ q

variable (hσ : ∀ n, FramedBordism.Underlies (σ n) (Oriented.pointCellData (1 : ℤˣ)).coev)
  (hv : FramedBordism.Underlies v (Oriented.pointCellData (1 : ℤˣ)).ev)

include hσ hv in
/-- The disc lies over the unit. -/
theorem underlies_one :
    FramedTwoCell.Underlies (Functor.LaxMonoidal.ε (endEval I) ≫
      (endEval I).map (D.circlePowers.one D.adjLeft) ≫ (D.valueIso I a κ 0).hom)
      η[FramedModel.orientedCircle] := by
  have h := underlies_evalCell_one I D.circlePowers D.adjLeft a κ hσ hv
  rw [← Category.id_comp (evalCell I _ ≫ _)] at h
  exact h

include hσ hv in
/-- The disc on the other side lies over the counit. -/
theorem underlies_counit :
    FramedTwoCell.Underlies ((D.valueIso I a κ 2).inv ≫
      (endEval I).map (D.circlePowers.counit D.adjLeft D.adjRight D.circlePowersRight) ≫
        Functor.OplaxMonoidal.η (endEval I))
      ε[FramedModel.orientedCircle] := by
  have h := underlies_evalCell_counit I D.circlePowers D.adjLeft a κ hσ hv D.adjRight
    D.circlePowersRight
  rw [← Category.comp_id (evalCell I _)] at h
  exact h

variable (P : ∀ n : ℤ, ∃ t' : pairPoints (1 : ℤˣ) ⟶ pairPoints (1 : ℤˣ),
  FramedBordism.Underlies (I.evalHom (D.circlePowers.pow (n, 0))) t' ∧
    Nonempty (t' ≅ 𝟙 (pairPoints (1 : ℤˣ))))

include hσ hv P in
/-- The product lies over the product. -/
theorem underlies_mul {p q s : ℤ} (h : p + q = s) :
    FramedTwoCell.Underlies (MonoidalCategoryStruct.tensorHom
        (C := ((unit : FramedPoints) ⟶ unit)) (D.valueIso I a κ p).inv
      (D.valueIso I a κ q).inv ≫
      Functor.LaxMonoidal.μ (endEval I) (D.circlePowers.circle D.adjLeft p)
        (D.circlePowers.circle D.adjLeft q) ≫
      (endEval I).map (D.circlePowers.mul D.adjLeft h) ≫ (D.valueIso I a κ s).hom)
      μ[FramedModel.orientedCircle] := by
  have key := underlies_evalCell_mul I D.circlePowers D.adjLeft a κ hσ hv P h
  rw [← Category.id_comp (evalCell I _ ≫ _)] at key
  exact key

include hσ hv P in
/-- A pair lies over the coproduct of the unit. -/
theorem underlies_pair {p q : ℤ} (h : p + q = 2) :
    FramedTwoCell.Underlies (Functor.LaxMonoidal.ε (endEval I) ≫
      (endEval I).map (D.circlePowers.pair D.adjLeft D.adjRight D.circlePowersRight h) ≫
        δ (endEval I) (D.circlePowers.circle D.adjLeft p) (D.circlePowers.circle D.adjLeft q) ≫
          MonoidalCategoryStruct.tensorHom (C := ((unit : FramedPoints) ⟶ unit))
            (D.valueIso I a κ p).hom
            (D.valueIso I a κ q).hom)
      (η[FramedModel.orientedCircle] ≫ Δ[FramedModel.orientedCircle]) := by
  have key := underlies_evalCell_pair I D.circlePowers D.adjLeft a κ hσ hv P D.adjRight
    D.circlePowersRight h
  rw [← Category.id_comp (evalCell I _ ≫ _),
    ← Category.id_comp (Bicategory.whiskerRight
      (circleValue I D.circlePowers D.adjLeft a κ p).hom _ ≫
      _)] at key
  exact key

end CobordismLow.FullyDualData
