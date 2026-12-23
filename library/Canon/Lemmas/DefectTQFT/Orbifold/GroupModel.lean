import Canon.CategoryTheory.Monoidal.BimoduleStructure
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.DefectTQFT.Orbifold.RelationModel
import Mathlib.Analysis.Real.Sqrt

/-!
# The data of the group of order two

In the category of finite matrices the algebra `A` is that of the functions on `ℤ/2`, the line `T`
has the basis of pairs `(a, b)` with `a + b` acting from the left and `a`, `b` through the two
sheets on the right, `α` reassociates `a + (b + c)`, `ψ` is `1` and `φ ^ 2` is `1 / 2`.
-/

noncomputable section

namespace DefectTQFT.RelationModel

open CategoryTheory MonoidalCategory MonObj ComonObj

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- The functions on `ℤ/2`. -/
abbrev twoAlg : HMat := obj (Fin 2)

/-- The span of the pairs in `ℤ/2`. -/
abbrev twoLine : HMat := obj (Fin 2 × Fin 2)

/-- The functions on `ℤ/2` as a Frobenius algebra with the sum as counit. -/
instance twoFrobenius : FrobeniusObj twoAlg := by
  refine
    { one := oneRel (Fin 2)
      mul := mulRel (Fin 2)
      one_mul := ?_
      mul_one := ?_
      mul_assoc := ?_
      counit := counitRel (Fin 2)
      comul := comulRel (Fin 2)
      counit_comul := ?_
      comul_counit := ?_
      comul_assoc := ?_
      mul_comul := ?_
      mul_comul' := ?_ }
  all_goals simp only [oneRel, mulRel, counitRel, comulRel]
  all_goals apply eq_of_isRel
  all_goals repeat' (first
    | exact isRel_rel _
    | exact isRel_id _
    | exact isRel_associator_hom _ _ _
    | exact isRel_associator_inv _ _ _
    | exact isRel_leftUnitor_hom _
    | exact isRel_leftUnitor_inv _
    | exact isRel_rightUnitor_hom _
    | exact isRel_rightUnitor_inv _
    | exact isRel_braiding_hom _ _
    | exact isRel_braiding_inv _ _
    | exact isRel_coevaluation _
    | exact isRel_evaluation _
    | exact isRel_twist _
    | apply IsRel.comp
    | apply IsRel.whiskerLeft
    | apply IsRel.whiskerRight
    | apply IsRel.tensor)
  all_goals decide +kernel

theorem one_twoAlg : η[twoAlg] = oneRel (Fin 2) := rfl

theorem mul_twoAlg : μ[twoAlg] = mulRel (Fin 2) := rfl

theorem comul_twoAlg : Δ[twoAlg] = comulRel (Fin 2) := rfl

/-- `ℤ/2 ⊕ ℤ/2` over `ℤ/2` from the left by the sum and from the right by the two entries. -/
def twoBimodule : BimoduleStructure twoAlg (twoAlg ⊗ twoAlg) twoLine := by
  refine
    { actLeft := leftRel fun e => e.1 + e.2
      actRight := rightRel Prod.fst Prod.snd
      one_actLeft := ?_
      mul_actLeft := ?_
      actRight_one := ?_
      actRight_mul := ?_
      actLeft_actRight := ?_ }
  all_goals simp only [leftRel, rightRel, MonObj.tensorObj.one_def, MonObj.tensorObj.mul_def,
    one_twoAlg, mul_twoAlg, oneRel, mulRel, tensorμ]
  all_goals apply eq_of_isRel
  all_goals repeat' (first
    | exact isRel_rel _
    | exact isRel_id _
    | exact isRel_associator_hom _ _ _
    | exact isRel_associator_inv _ _ _
    | exact isRel_leftUnitor_hom _
    | exact isRel_leftUnitor_inv _
    | exact isRel_rightUnitor_hom _
    | exact isRel_rightUnitor_inv _
    | exact isRel_braiding_hom _ _
    | exact isRel_braiding_inv _ _
    | exact isRel_coevaluation _
    | exact isRel_evaluation _
    | exact isRel_twist _
    | apply IsRel.comp
    | apply IsRel.whiskerLeft
    | apply IsRel.whiskerRight
    | apply IsRel.tensor)
  all_goals decide +kernel

/-- `α` sends `(a, c + d), (c, d)` to `(a + c, d), (a, c)`. -/
def twoAlpha : twoLine ⊗ twoLine ⟶ twoLine ⊗ twoLine :=
  rel fun p : (Fin 2 × Fin 2) × Fin 2 × Fin 2 =>
    if p.1.2 = p.2.1 + p.2.2 then {((p.1.1 + p.2.1, p.2.2), (p.1.1, p.2.1))} else 0

/-- The inverse of `α` between the two products over the functions. -/
def twoAlphaBar : twoLine ⊗ twoLine ⟶ twoLine ⊗ twoLine :=
  rel fun p : (Fin 2 × Fin 2) × Fin 2 × Fin 2 =>
    if p.1.1 = p.2.1 + p.2.2 then {((p.2.1, p.2.2 + p.1.2), (p.2.2, p.1.2))} else 0

/-- The volume weight `1 / √2`. -/
def twoPhi : ℂˣ :=
  Units.mk0 ((Real.sqrt 2 : ℂ))⁻¹ (inv_ne_zero (by simp))

theorem twoPhi_zpow : ((twoPhi ^ (-2 : ℤ) : ℂˣ) : ℂ) = 2 := by
  simp [twoPhi, zpow_neg, ← Complex.ofReal_pow]

/-- The counit is the matrix of the map to the point. -/
theorem isRel_counit : IsRel ε[twoAlg] fun _ => {PUnit.unit} := rfl

end DefectTQFT.RelationModel

end
