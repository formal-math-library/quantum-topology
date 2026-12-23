import Canon.CobordismLow.DimensionTwo.Statements
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.Instances
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapInputs

/-!
# The framed cobordism hypothesis in dimension two: proof

The bordisms are replaced by labelled bordisms with a framed function as last time, these are
generated from the bordisms without critical points by a cap and two families of cancelling pairs,
and maps out of the former are families of objects over a circle of directions.

## Main results

* `CobordismLow.cobordism_hypothesis_framed_dimension_two_proved`: the theorem.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

noncomputable section

namespace CobordismLow

open DimensionTwo

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The framed cobordism hypothesis in dimension two.**

Route: Lurie's filtration of framed functions by index, at n = 2, with his general machinery
replaced.  His comparison of bordisms carrying framed functions with all bordisms (3.4.7, which
rests on Igusa) is `DimensionTwo.Framed.isLocal_framedSub_forgetLabels`, an h-principle for
labelled families instead of his obstruction theory of 3.5.  His description of the functions
without critical points as bordisms of one dimension less (3.4.11) is
`Slices.isWeakEquivalence_precomp_curveMap`: they are curves coloured in the circle of directions.
His free generation by the disk (3.4.12, 3.4.13) is `Sites.exists_attached_cornerCap`; that by
handles and cancellations (3.4.17) is `Sites.isPairAttached_birthZeroOneOld` and
`Sites.isPairAttached_birthOneTwoOld`, the Morse lemma being the contractible forms of extrema
`Sites.isContractible_extremumPart` and the local forms of births
`Sites.isWeakEquivalence_pairReading_valueDirection` and
`Sites.isWeakEquivalence_pairReading_valueSigns`.  His unique extension over a step when the unit
is that of an adjunction (3.4.19) is `Local.extendsOver_pairLong` with
`DimensionTwo.Generation.isWeakEquivalence_evalAt_framedSub_of_pairs`.  That the disk must go to a
nondegenerate morphism (3.4.14) is `Local.mk_mem_classesOver_birthZeroOne`; his proof of necessity
(2.3.8) uses a second counit from the exchanged roles, here one triangle identity and the scalars
of bent identities suffice (`CategoryTheory.Bicategory.exists_adjunction_of_right_triangle`).
That the last step is automatic (3.4.15, 3.4.20 by the exchange principle 3.4.21) is
`Local.mk_mem_classesOver_birthOneTwo` with
`DimensionTwo.DualPart.ExchangeData.exists_unit_eq`.  Steps (2) to (4) of his deduction of 2.4.6
from 3.1.8, the two hemispheres with the hypothesis in one dimension less, are the cover of the
circle of directions by two arcs (`Slices.isWeakEquivalence_restrictFields`), with curves coloured
by each (`Slices.isWeakEquivalence_precomp_fieldPointAt`) and, on the upper one, the good pairings
of dimension one (`DimensionOne.exists_equivalence_goodPairings`, through
`Slices.isWeakEquivalence_precomp_capEnds` and `Slices.exists_isWeakEquivalence_capUpperPairing`);
steps (5) to (9), that a cap with an adjoint is determined by one object, are
`Slices.isWeakEquivalence_cornerPairs`, with `Local.isWeakEquivalence_capClasses_cornerLeft`.
Departures: his equivariant generators become, as the surfaces are framed, one cap and families of
pairs over the directions and over four signs; the inductive formulation 3.1.8, the reduction to
unoriented bordisms (3.2) and the unfolding of higher categories (3.3) are not used, maps out of
diagrams on the indices of twofold complete Segal spaces with symmetric monoidal
structure are used directly; the labels carry two values of a covector besides the frame; targets
without duals are reduced to their fully dualizable part by
`DimensionTwo.DualPart.exists_equivalence_fullyDualizableCore` (2.4.8); that the functors form an
∞-groupoid, assertion (a), is
`isEssentiallyConstant_symmMonoidalFun_pBordFrGamma`, from the equivalence for all
powers (2.4.9) and not from the duals of bordisms. -/
theorem cobordism_hypothesis_framed_dimension_two_proved
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C) :
    (IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 2 2) C) ∧
      ∃ φ : (symmMonoidalFun (PBordFrGamma 2 2) C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
        φ ≫ (fullyDualizableCore C hC).ι = PBordFrGamma.evalPoint 2 C ∧ IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 2 2) C) ∧
        IsWeakEquivalence (PBordFrGamma.evalPoint 2 C)) :=
  cobordism_hypothesis_framed_dimension_two_of_values
    (show Slices.directionSimplices _⦋0⦌ from ContinuousMap.const _ Slices.straight)
    (fun _ hC hD ↦ Slices.isWeakEquivalence_cornerPairs hC hD _) C hC

end CobordismLow
