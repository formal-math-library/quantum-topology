/-
The points of structural bijections as canonical tight morphisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.RelabelSlab
import Canon.Bridge.Proofs.Bord2.Geometry.TensorSquare
import Canon.Lemmas.Bordism.Oriented.TightSum
import Canon.Lemmas.Bordism.Oriented.TensorCompanions

/-!
# Coherence of the identifications of points

The identifications `tightUnion` of the points of a disjoint union with the disjoint union of the
manifolds of points carry the structural bijections of signed points to the canonical
diffeomorphisms of disjoint unions.

## Main definitions

* `Bridge.Bord2.tightUnit`: the empty manifold as the manifold of no points.

## Main results

* `Bridge.Bord2.tightUnion_assoc`, `Bridge.Bord2.tightUnion_leftUnit`,
  `Bridge.Bord2.tightUnion_rightUnit`, `Bridge.Bord2.tightUnion_comm`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon SignedSubmanifold BordismB Oriented Oriented.CobBicat BordismPoints

instance isEmpty_points_empty :
    IsEmpty (BordismPoints.empty (ε := ℤˣ)).toSubmanifold.Space :=
  ⟨fun x => (BordismPoints.empty (ε := ℤˣ)).toSubmanifold.incl_mem x⟩

/-- The empty manifold and the manifold of no points. -/
def tightUnit : Tight (emptyObj 0) (CobBicat.of (orientedPoints BordismPoints.empty)) :=
  ⟨{ toEquiv := Equiv.equivOfIsEmpty (ClosedOrientedManifold.empty 0).carrier
        (BordismPoints.empty (ε := ℤˣ)).toSubmanifold.Space
     contMDiff_toFun := fun x => isEmptyElim x
     contMDiff_invFun := fun x => isEmptyElim x }, fun x => isEmptyElim x⟩

variable (a b c : BordismPoints ℤˣ)

/-- The identifications of points commute with rebracketing. -/
theorem tightUnion_assoc :
    (((tightUnion a b).sum (Tight.refl _)).trans (tightUnion (a.disjUnion b) c)).trans
        (repTight (DiffeoRep.associator a b c)) =
      ((Tight.sumAssoc _ _ _).trans ((Tight.refl _).sum (tightUnion b c))).trans
        (tightUnion a (b.disjUnion c)) := by
  refine ClosedOrientedManifold.OrientedDiffeo.ext fun p => ?_
  refine (a.disjUnion (b.disjUnion c)).toSubmanifold.incl_injective
    ((incl_repDiffeo _ _).trans ?_)
  rcases p with (x | x) | x
  · refine (congrArg pointTags.assocMap ((incl_pointsUnion_inl _).trans
      (congrArg _ (incl_pointsUnion_inl x)))).trans ?_
    refine Eq.trans ?_ (incl_pointsUnion_inl x).symm
    simp [Tagging.assocMap, Tagging.desc_left]
  · refine (congrArg pointTags.assocMap ((incl_pointsUnion_inl _).trans
      (congrArg _ (incl_pointsUnion_inr x)))).trans ?_
    refine Eq.trans ?_ ((incl_pointsUnion_inr _).trans
      (congrArg _ (incl_pointsUnion_inl x))).symm
    simp [Tagging.assocMap, Tagging.desc_left, Tagging.desc_right]
  · refine (congrArg pointTags.assocMap (incl_pointsUnion_inr x)).trans ?_
    refine Eq.trans ?_ ((incl_pointsUnion_inr _).trans
      (congrArg _ (incl_pointsUnion_inr x))).symm
    simp [Tagging.assocMap, Tagging.desc_right]

/-- The identifications of points commute with dropping no points on the left. -/
theorem tightUnion_leftUnit :
    ((tightUnit.sum (Tight.refl _)).trans (tightUnion BordismPoints.empty a)).trans
        (repTight (DiffeoRep.leftUnitor a)) = Tight.emptySum _ := by
  refine ClosedOrientedManifold.OrientedDiffeo.ext fun p => ?_
  refine a.toSubmanifold.incl_injective ((incl_repDiffeo _ _).trans ?_)
  rcases p with x | x
  · exact isEmptyElim x
  · exact (congrArg _ (incl_pointsUnion_inr x)).trans (pointTags.desc_right _ _ _)

/-- The identifications of points commute with dropping no points on the right. -/
theorem tightUnion_rightUnit :
    (((Tight.refl _).sum tightUnit).trans (tightUnion a BordismPoints.empty)).trans
        (repTight (DiffeoRep.rightUnitor a)) = Tight.sumEmpty _ := by
  refine ClosedOrientedManifold.OrientedDiffeo.ext fun p => ?_
  refine a.toSubmanifold.incl_injective ((incl_repDiffeo _ _).trans ?_)
  rcases p with x | x
  · exact (congrArg _ (incl_pointsUnion_inl x)).trans (pointTags.desc_left _ _ _)
  · exact isEmptyElim x

/-- The identifications of points commute with the exchange of the summands. -/
theorem tightUnion_comm :
    (tightUnion a b).trans (repTight (DiffeoRep.braiding a b)) =
      (Tight.sumComm _ _).trans (tightUnion b a) := by
  refine ClosedOrientedManifold.OrientedDiffeo.ext fun p => ?_
  refine (b.disjUnion a).toSubmanifold.incl_injective ((incl_repDiffeo _ _).trans ?_)
  rcases p with x | x
  · exact (congrArg _ (incl_pointsUnion_inl x)).trans
      ((pointTags.desc_left _ _ _).trans (incl_pointsUnion_inr x).symm)
  · exact (congrArg _ (incl_pointsUnion_inr x)).trans
      ((pointTags.desc_right _ _ _).trans (incl_pointsUnion_inl x).symm)

end Bridge.Bord2
