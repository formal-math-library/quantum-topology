/-
The points of structural bijections as canonical tight morphisms of unoriented manifolds.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedRelabel
import Canon.Bordism.Unoriented.Monoidal

/-!
# Coherence of the identifications of points, without orientations

The identifications of the points of a disjoint union with the disjoint union of the manifolds of
points carry the structural bijections of points with signs of any kind to the canonical
diffeomorphisms of disjoint unions.

## Main definitions

* `Bridge.Bord2.Unsigned.tightUnit`: the empty manifold as the manifold of no points.

## Main results

* `Bridge.Bord2.Unsigned.tightUnion_assoc`, `Bridge.Bord2.Unsigned.tightUnion_leftUnit`,
  `Bridge.Bord2.Unsigned.tightUnion_rightUnit`, `Bridge.Bord2.Unsigned.tightUnion_comm`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2.Unsigned

open Canon SignedSubmanifold Unoriented Unoriented.BordismB Unoriented.CobBicat BordismPoints

variable {ε : Type} [InvolutiveNeg ε]

instance isEmpty_points_empty :
    IsEmpty (BordismPoints.empty (ε := ε)).toSubmanifold.Space :=
  ⟨fun x => (BordismPoints.empty (ε := ε)).toSubmanifold.incl_mem x⟩

/-- The empty manifold and the manifold of no points. -/
def tightUnit : Tight (ClosedManifold.empty 0 : CobBicat 0)
    (unorientedPoints (BordismPoints.empty (ε := ε))) where
  toEquiv := Equiv.equivOfIsEmpty (ClosedManifold.empty 0).carrier
    (BordismPoints.empty (ε := ε)).toSubmanifold.Space
  contMDiff_toFun := fun x => isEmptyElim x
  contMDiff_invFun := fun x => isEmptyElim x

variable (a b c : BordismPoints ε)

/-- The identifications of points commute with rebracketing. -/
theorem tightUnion_assoc :
    (((unorientedTightUnion a b).sum (Tight.refl _)).trans
          (unorientedTightUnion (a.disjUnion b) c)).trans
        (unorientedRepTight (DiffeoRep.associator a b c)) =
      ((ClosedManifold.sumAssoc _ _ _).trans ((Tight.refl _).sum (unorientedTightUnion b c))).trans
        (unorientedTightUnion a (b.disjUnion c)) := by
  refine Diffeomorph.ext fun p => ?_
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
    ((tightUnit.sum (Tight.refl _)).trans (unorientedTightUnion BordismPoints.empty a)).trans
        (unorientedRepTight (DiffeoRep.leftUnitor a)) = ClosedManifold.emptySum _ := by
  refine Diffeomorph.ext fun p => ?_
  refine a.toSubmanifold.incl_injective ((incl_repDiffeo _ _).trans ?_)
  rcases p with x | x
  · exact isEmptyElim x
  · exact (congrArg _ (incl_pointsUnion_inr x)).trans (pointTags.desc_right _ _ _)

/-- The identifications of points commute with dropping no points on the right. -/
theorem tightUnion_rightUnit :
    (((Tight.refl _).sum tightUnit).trans (unorientedTightUnion a BordismPoints.empty)).trans
        (unorientedRepTight (DiffeoRep.rightUnitor a)) = ClosedManifold.sumEmpty _ := by
  refine Diffeomorph.ext fun p => ?_
  refine a.toSubmanifold.incl_injective ((incl_repDiffeo _ _).trans ?_)
  rcases p with x | x
  · exact (congrArg _ (incl_pointsUnion_inl x)).trans (pointTags.desc_left _ _ _)
  · exact isEmptyElim x

/-- The identifications of points commute with the exchange of the summands. -/
theorem tightUnion_comm :
    (unorientedTightUnion a b).trans (unorientedRepTight (DiffeoRep.braiding a b)) =
      (ClosedManifold.sumComm _ _).trans (unorientedTightUnion b a) := by
  refine Diffeomorph.ext fun p => ?_
  refine (b.disjUnion a).toSubmanifold.incl_injective ((incl_repDiffeo _ _).trans ?_)
  rcases p with x | x
  · exact (congrArg _ (incl_pointsUnion_inl x)).trans
      ((pointTags.desc_left _ _ _).trans (incl_pointsUnion_inr x).symm)
  · exact (congrArg _ (incl_pointsUnion_inr x)).trans
      ((pointTags.desc_right _ _ _).trans (incl_pointsUnion_inl x).symm)

end Bridge.Bord2.Unsigned
