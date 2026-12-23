import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismGeneral.DimensionThree.Statements

/-!
# The framed cobordism hypothesis in dimension three: proof

The theorem for every dimension, at three.

## Main results

* `CobordismGeneral.cobordism_hypothesis_framed_dimension_three_proved`: the theorem.
-/

open CategoryTheory HigherCat HigherBord

noncomputable section

namespace CobordismGeneral

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The framed cobordism hypothesis in dimension three.**

Route: `HigherBord.cobordism_hypothesis_framed_proved` at `n = 3`, so one step of Lurie's
induction over dimensions one and two.  In it his Theorem 3.4.7 (Igusa) is
`FramedFunctions.exists_deformation_isCompletedData`, 3.4.11 `Slices.isLocal_regularMap`, 3.4.12
and 3.4.13 `Generation.exists_attached_cubeCap`, 3.4.14
`Values.classesOver_unitClasses_eq_univ_pairOldMap`, 3.4.15, 3.4.20 and 3.4.21
`Values.classesOver_pairOldMap_eq_univ_exchange`, 3.4.17
`Assembly.isPairAttached_pairOldMap`, 3.4.19
`Values.extendsOver_pair_boundary`, steps (2) to (9) of his deduction of 2.4.6
`Assembly.isWeakEquivalence_base`, with theories in dimension two as pairs
(`Assembly.isCornerPairsForm_zero`), 2.4.8
`DualPart.exists_equivalence_fullyDualizableCore_of_hasDuals`, and 2.4.9, that the
functors form an ∞-groupoid, `isEssentiallyConstant_symmMonoidalFun_pBordFrGamma`.
Departures: those of the theorem in every dimension; in particular the bordisms are framed
throughout, and neither 3.1.8 nor the reduction to unoriented bordisms is used. -/
theorem cobordism_hypothesis_framed_dimension_three_proved
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (hC : IsSymmetricMonoidalComplete C) :
    (IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 3 3) C) ∧
      ∃ φ : (symmMonoidalFun (PBordFrGamma 3 3) C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
        φ ≫ (fullyDualizableCore C hC).ι = PBordFrGamma.evalPoint 3 C ∧ IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 3 3) C) ∧
        IsWeakEquivalence (PBordFrGamma.evalPoint 3 C)) :=
  ⟨(cobordism_hypothesis_framed_proved 3 C hC).1 (Nat.le_add_left 1 2),
    (cobordism_hypothesis_framed_proved 3 C hC).2⟩

end CobordismGeneral
