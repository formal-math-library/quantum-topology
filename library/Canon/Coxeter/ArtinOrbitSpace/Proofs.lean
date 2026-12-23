import Canon.Coxeter.ArtinOrbitSpace.Statements
import Canon.Lemmas.Coxeter.Deligne.Exhaustion
import Canon.Lemmas.HomotopyGroup.Basic

/-!
# Deligne's theorem

* `CoxeterMatrix.isEilenbergMacLane_orbitSpace_of_finite_proved`: for a finite Coxeter group the
  orbit space of the complement of the complexified arrangement is aspherical, with the Artin
  group as fundamental group.
-/

open Topology

namespace CoxeterMatrix

/-- **Deligne's theorem**: the orbit space of a finite Coxeter group is a `K(π, 1)` for its
Artin group.

Route: the source quotes the theorem from Deligne. As in his proof, a covering with group `A` is
built from the translates of the open star of a chamber
(`CoxeterMatrix.isQuotientCoveringMap_coverProj`). The action on the complement is free
(`CoxeterMatrix.eq_one_of_pairAct_eq`), and of the source's Theorem 3.8 only this is needed, that
the form is not degenerate (`CoxeterMatrix.toDualCoords_injective`). Departure: the contractibility
of the covering is replaced by the vanishing of homotopy on compact sets
(`CoxeterMatrix.isCompactlyNull_coverSpace`), by induction on the length of positive elements. In
place of his galleries stand the positive monoid (`CoxeterMatrix.garsideLift_injective`) and its
greedy normal form (`CoxeterMatrix.eq_of_mul_positiveLift_eq`); neither his building nor the theorem
on nerves of coverings is used. The covering then gives all homotopy groups
(`IsQuotientCoveringMap.fundamentalGroupEquiv`, `IsCoveringMap.subsingleton_homotopyGroup_base`), so
Brieskorn's theorem on the fundamental group is not used, nor is that of Chevalley, Shephard and
Todd on the quotient of the whole space. -/
theorem isEilenbergMacLane_orbitSpace_of_finite_proved {B : Type*} [Finite B]
    (M : CoxeterMatrix B) [Finite M.Group] :
    M.titsRepresentation.ActsFreelyProperlyDiscontinuouslyOn
        M.complexArrangementComplement ∧
      IsEilenbergMacLaneOneB M.BraidGroup
        (M.titsRepresentation.DiagonalOrbitSpace M.complexArrangementComplement) := by
  classical
  have := Fintype.ofFinite B
  have hnull := M.isCompactlyNull_coverSpace
  have hp := M.isQuotientCoveringMap_coverProj
  refine ⟨⟨fun w v hv => ?_, fun v hv w hw => ?_, fun K _ _ => Set.toFinite _⟩, ?_⟩
  · have hact := M.pairAct_mem_arrangementComplementDual w
      ((M.mem_complexArrangementComplement_iff v).1 hv)
    simp only [pairAct, ← dualCoordsEquiv_titsRepresentation] at hact
    exact (M.mem_complexArrangementComplement_iff
      (M.titsRepresentation w v.1, M.titsRepresentation w v.2)).2 hact
  · refine M.eq_one_of_pairAct_eq ((M.mem_complexArrangementComplement_iff v).1 hv) (w := w) ?_
    simp only [pairAct, ← dualCoordsEquiv_titsRepresentation]
    exact Prod.ext (congrArg (fun q => M.dualCoordsEquiv q.1) hw)
      (congrArg (fun q => M.dualCoordsEquiv q.2) hw)
  · have := hnull.pathConnectedSpace
    have := hnull.simplyConnectedSpace
    refine ⟨hp.surjective.pathConnectedSpace hp.continuous, fun x => ?_⟩
    obtain ⟨e, rfl⟩ := hp.surjective x
    refine ⟨⟨(hp.fundamentalGroupEquiv ⟨e, rfl⟩).trans (MulEquiv.inv' M.BraidGroup).symm⟩,
      fun n hn => ?_⟩
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    have : NeZero n := ⟨by omega⟩
    exact hp.isCoveringMap.subsingleton_homotopyGroup_base e (hnull.subsingleton_homotopyGroup e)

end CoxeterMatrix
