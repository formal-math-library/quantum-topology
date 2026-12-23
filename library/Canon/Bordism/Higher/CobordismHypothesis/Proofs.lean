import Canon.Bordism.Higher.CobordismHypothesis.Statements
import Canon.CobordismGeneral.Assembly.Proofs.Induction
import Canon.CobordismGeneral.Assembly.Proofs.Step

/-!
# The cobordism hypothesis for framed bordisms: proof

The bordisms are replaced by labelled bordisms with a framed function as last time.  These are
generated from those without critical points by a cap and families of cancelling pairs, so field
theories are determined by an object, by induction on the dimension.

## Main results

* `HigherBord.cobordism_hypothesis_framed_proved`: the theorem.
-/

open CategoryTheory HigherCat CobordismGeneral

noncomputable section

namespace HigherBord

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The cobordism hypothesis for framed bordisms.**

Route: Lurie's induction on the dimension by his filtration of framed functions by index, with his
general machinery replaced.  His comparison of bordisms carrying framed functions with all
bordisms (3.4.7, which rests on Igusa) is
`FramedFunctions.exists_deformation_isCompletedData`, a deformation of labelled families instead
of his obstruction theory of 3.5, through
`FramedFunctions.isWeakEquivalence_evalPoint_of_framedSub`.  His description of the functions
without critical points as bordisms of one dimension less (3.4.11) is
`Slices.isLocal_regularMap`, by slices along the last time.  His free generation by the disk
(3.4.12, 3.4.13) is `Generation.exists_attached_cubeCap`; that by handles and cancellations
(3.4.17) is `Assembly.isPairAttached_pairOldMap`, the Morse lemma being
`Generation.isWeakEquivalence_morseReading_slotPart` and the local form of births
`Generation.exists_isStarStraightening`.  His unique extension over a step when the unit is that
of an adjunction (3.4.19) is `Values.extendsOver_pair_boundary`, used in the step
`Assembly.evalPoint_and_isCornerPairsForm`.  That the disk must go to a
nondegenerate morphism (3.4.14) is `Values.classesOver_unitClasses_eq_univ_pairOldMap`: a
configuration and its mirror force the unit
(`Values.mk_mem_classesOver_unitClasses_of_mirrored`), by
`Values.isUnitConfiguration_of_mirrored` where he compares two counits (2.3.8).  That the later
steps are automatic (3.4.15, 3.4.20 by the exchange principle 3.4.21) is
`Values.classesOver_pairOldMap_eq_univ_exchange`, with
`Exchange.WordSystem.exists_unit_eq_of_twistedBends` for the principle.  Steps (2) to (9) of his
deduction of 2.4.6 from 3.1.8, the two hemispheres with the hypothesis in lower dimensions and the
universal caps, are `Assembly.isWeakEquivalence_base`: the halves are
`Values.isWeakEquivalence_halfTilt_app`, their overlap
`Values.isWeakEquivalence_precomp_overlapTilt`, and a cap determined by one object
`Values.isWeakEquivalence_cubeCapPairs_of_movedCap`.  What is carried through the induction is
`Assembly.IsCornerPairsForm`, in dimension two `Assembly.isCornerPairsForm_zero`.
Departures: his equivariant generators become, as the bordisms are framed, one cap and families of
pairs over spaces of framings; the inductive formulation 3.1.8, the reduction to unoriented
bordisms (3.2) and the unfolding of higher categories (3.3) are not used, maps out of diagrams on
the indices of complete Segal spaces with symmetric monoidal structure are used directly; his
appeals to 2.4.18 in lower dimensions, in steps (2) and (4), are replaced by gluing theories over
open sets of last times (`Values.isWeakEquivalence_precomp_overlapTilt_of`), so that the framed
hypothesis suffices there; framed functions are labelled by the values of covectors on the frame,
one more label completing the data; dimensions one and two are
`CobordismLow.cobordism_hypothesis_framed_general_form_one_proved` and
`CobordismLow.cobordism_hypothesis_framed_dimension_two_proved`, the second part in dimension zero
is `DimensionZero.isWeakEquivalence_evalPoint`; targets without duals are reduced to their fully
dualizable part by `DualPart.exists_equivalence_fullyDualizableCore_of_hasDuals` (2.4.8); that the
functors form an ∞-groupoid is
`CobordismLow.isEssentiallyConstant_symmMonoidalFun_pBordFrGamma`, from the equivalence for all
powers (2.4.9) and not from the duals of bordisms.  The tangle hypothesis, from which Ayala and
Francis deduce the theorem under a conjecture (their Theorem 5.1), is not used. -/
theorem cobordism_hypothesis_framed_proved (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C) :
    (1 ≤ n →
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) C) ∧
        ∃ φ : (symmMonoidalFun (PBordFrGamma n n) C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
          φ ≫ (fullyDualizableCore C hC).ι = PBordFrGamma.evalPoint n C ∧
            IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) C) ∧
      IsWeakEquivalence (PBordFrGamma.evalPoint n C)) :=
  Assembly.cobordism_hypothesis_framed_of_step Assembly.IsCornerPairsForm
    Assembly.isCornerPairsForm_zero
    (fun _ hframed hprev _ hC hd ↦ Assembly.evalPoint_and_isCornerPairsForm hC hd hframed hprev)
    n C hC

end HigherBord
