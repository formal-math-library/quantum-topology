import Canon.DefectTQFT.Orbifold.CrossingCategory
import Canon.Lemmas.DefectTQFT.Orbifold.TwoPointDatum

/-!
# A special orbifold datum that is not simple

* `DefectTQFT.RelationModel.pointDatum_not_isSimple`: in the datum of two points the indicator of
  a point acts alike from the left and through both sheets and is no scalar.
-/

noncomputable section

namespace DefectTQFT.RelationModel

open CategoryTheory MonoidalCategory MonObj ComonObj

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- The indicator of the point `0` as an endomorphism. -/
def atZero : twoAlg ⟶ twoAlg := rel fun i : Fin 2 => if i = 0 then {0} else 0

/-- The datum of two points is not simple. -/
theorem pointDatum_not_isSimple : ¬ pointDatum.IsSimple := by
  intro h
  have hh : μ[twoAlg] ≫ atZero = twoAlg ◁ atZero ≫ μ[twoAlg] ∧
      μ[twoAlg] ≫ atZero = atZero ▷ twoAlg ≫ μ[twoAlg] := by
    constructor
    all_goals simp only [mul_twoAlg, mulRel, atZero]
    all_goals apply eq_of_isRel
    all_goals repeat' (first
      | exact isRel_rel _
      | apply IsRel.comp
      | apply IsRel.whiskerLeft
      | apply IsRel.whiskerRight)
    all_goals decide +kernel
  obtain ⟨c, e⟩ := h.2 atZero hh.1 hh.2 fun i => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp only [actRightBy, actLeftBy, SpecialOrbifoldDatum.actAt, Matrix.cons_val_zero,
      Matrix.cons_val_one, SpecialOrbifoldDatum.actFst, SpecialOrbifoldDatum.actSnd, actFactorFst,
      actFactorSnd, pointDatum, pointBimodule, leftRel, rightRel, atZero]
    all_goals apply eq_of_isRel
    all_goals repeat' (first
      | exact isRel_rel _
      | exact isRel_id _
      | exact isRel_rightUnitor_inv _
      | exact isRel_leftUnitor_inv _
      | apply IsRel.comp
      | apply IsRel.whiskerLeft
      | apply IsRel.whiskerRight)
    all_goals decide +kernel
  have e₀ := congrFun (congrFun e (0 : Fin 2)) (0 : Fin 2)
  have e₁ := congrFun (congrFun e (1 : Fin 2)) (1 : Fin 2)
  simp [atZero, rel, pointDatum] at e₀ e₁
  exact one_ne_zero (α := ℂ) (e₀.trans e₁.symm)

end DefectTQFT.RelationModel

end
