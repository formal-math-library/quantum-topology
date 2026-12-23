import Canon.CobordismLow.DimensionOne.Statements
import Canon.CobordismLow.DimensionOne.Proofs.Assembly
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Generation
import Canon.CobordismLow.DimensionOne.Proofs.Cells.PairingUniversal
import Canon.CobordismLow.DimensionOne.Proofs.Circles.Local
import Canon.CobordismLow.DimensionOne.Proofs.Open.Equivalence
import Canon.CobordismLow.DimensionOne.Proofs.Open.ToListsPoint
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Equivalence
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.GoodLists
import Canon.CobordismLow.Powers.Proofs.Framed

/-!
# The framed cobordism hypothesis in dimension one: proof

The continuous bordisms are replaced by those without compact pieces, these by the nerves of the
groupoids of families of lists of crossings, and the lists are generated, over the pairings whose
arrow is universal, by two points and a cap.

## Main results

* `CobordismLow.cobordism_hypothesis_framed_dimension_one_proved`: the theorem.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace CobordismLow

open DimensionOne

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The framed cobordism hypothesis in dimension one.**

Route: not Harpaz's, which passes through quasi-unital categories, ∞-operads, unstraightening and
monoidal envelopes; his three main steps have counterparts here.  His lemma on nondegenerate
functors out of the evaluation category, which bridges his 0-to-1 theorem, is
`DimensionOne.exists_equivalence_goodPairings`, with nondegeneracy the universality of
`DimensionOne.IsUniversalArrow`; that a map out of the bordisms restricts to such a pairing is
`DimensionOne.isGoodPairing_precomp_baseToList`, by the two snakes.  His theorem on removing
circles is `DimensionOne.isLocal_openBordι`, by inserting cuts, with
`DimensionOne.isContractible_nerve_validCuts` for the contractibility that he quotes from Kaledin
and `DimensionOne.isWeakEquivalence_fieldNonLevelPart` for pieces at one time, which he does not
meet.
His Last Step, that a nondegenerate pairing extends uniquely to all bordisms, with the final lemma
under it, is `DimensionOne.isWeakEquivalence_toListBord_app` (bordisms without compact pieces are
lists of crossings) with `DimensionOne.Cells.exists_restrict_goodPairings` (the lists are reached by
horns and by cells over pairings universal by
`DimensionOne.Cells.isUniversalPairing_of_isGoodData`).  His quasi-unital step and its corollary,
unstraightening, the envelope and free algebra lemmas, the lemma on algebra objects in self
equivalences and the 0-dimensional case are not needed: maps out of diagrams on Segal's category
are used directly.  Departures: the bordisms are framed, not oriented, and the target need not have
duals, so the value at the point lies in the dualizable part.  That the functors form an ∞-groupoid
is `isEssentiallyConstant_symmMonoidalFun_pBordFrGamma`, from the equivalence for all powers. -/
theorem cobordism_hypothesis_framed_dimension_one_proved
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (hC : IsSymmetricMonoidalComplete C) :
    IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 1 1) C) ∧
      (∀ Z : (symmMonoidalFun (PBordFrGamma 1 1) C).Obj,
        IsDualizable hC.1 ((PBordFrGamma.evalPoint 1 C).app (op ⦋0⦌) Z)) ∧
      ∃ φ : (symmMonoidalFun (PBordFrGamma 1 1) C).core ⟶ (dualizableCore hC : SSet.{0}),
        φ ≫ (dualizableCore hC).ι = PBordFrGamma.evalPoint 1 C ∧ IsWeakEquivalence φ := by
  have key : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)
      (hC : IsSymmetricMonoidalComplete C),
      (∀ Z : (symmMonoidalFun (PBordFrGamma 1 1) C).Obj,
        IsDualizable hC.1 ((PBordFrGamma.evalPoint 1 C).app (op ⦋0⦌) Z)) ∧
      ∃ φ : (symmMonoidalFun (PBordFrGamma 1 1) C).core ⟶ (dualizableCore hC : SSet.{0}),
        φ ≫ (dualizableCore hC).ι = PBordFrGamma.evalPoint 1 C ∧ IsWeakEquivalence φ :=
    fun C hC => by
      obtain ⟨r, hr, hrw⟩ := Cells.exists_restrict_goodPairings hC
        (Cells.isUniversalPairing_of_isGoodData hC) (isGoodPairing_precomp_baseToList hC)
      obtain ⟨ev, hev, hevw⟩ := exists_equivalence_goodPairings hC
      exact exists_equivalence_dualizableCore hC isLocal_openBordι toListBord
        isWeakEquivalence_toListBord_app baseToList π₀_mk_baseToList_positive (goodPairings hC)
        r hr hrw ev hev hevw
  exact ⟨isEssentiallyConstant_symmMonoidalFun_pBordFrGamma 1
    (fun C hC => DualLink.dualizableCore_eq_fullyDualizableCore hC ▸ (key C hC).2) C hC,
    (key C hC).1, (key C hC).2⟩

end CobordismLow
