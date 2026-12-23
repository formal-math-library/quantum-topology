/-
The comparison of tensor products on structure 1-morphisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.OrientedComparison

/-!
# Tight morphisms of the comparison of tensor products

The tight morphisms of the comparison of the two disjoint unions satisfy the equations of a
symmetric monoidal homomorphism, and its squares at structure 1-morphisms are canonical.

## Main results

* `Bridge.Bord2.isCanonical_chiNat`.
* `Bridge.Bord2.orientedComparison_assoc`, `Bridge.Bord2.orientedComparison_left`,
  `Bridge.Bord2.orientedComparison_right`, `Bridge.Bord2.orientedComparison_braid`.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace Bridge.Bord2

open Canon Canon.Bridge BordismB Oriented Oriented.CobBicat BordismPoints MooreBordism
open SymmetricMonoidalBicategoryData

variable (a b c : BordismPoints ℤˣ)

/-- The square of the comparison at structure 1-morphisms is canonical. -/
theorem isCanonical_chiNat {a a' b b' : BordismPoints ℤˣ} (f : a ⟶ a') (g : b ⟶ b')
    [IsStructural f] [IsStructural g] :
    (tensorCompanions 0).toCompanions.IsCanonical (orientedComparison.chiNat f g).hom := by
  let := structuralMarking f
  let := structuralMarking g
  let μ := structuralMarking (tensorHom f g)
  let mχ : (companions 0).Marked (companion (tightUnion a b)) :=
    (companions 0).markedCompanion (tightUnion a b)
  let mχ' : (companions 0).Marked (companion (tightUnion a' b')) :=
    (companions 0).markedCompanion (tightUnion a' b')
  have : IsDiffeoCell mχ.iso.hom := isDiffeoCell_id (companion (tightUnion a b))
  have : IsDiffeoCell mχ'.iso.hom := isDiffeoCell_id (companion (tightUnion a' b'))
  let mf : (companions 0).Marked (homSum (slabHom f) (slabHom g)) :=
    @TensorCompanions.markedTensor _ _ (tensorCompanions 0) _ _ _ _ (slabHom f) (slabHom g)
      (markedSlab f) (markedSlab g)
  have : IsDiffeoCell mf.iso.hom := isDiffeoCell_iso_sum (slabHom f) (slabHom g)
  exact @isCanonical_of_isDiffeoCell _ _ _ _
    (@Companions.markedComp _ _ (companions 0) _ _ _ (homSum (slabHom f) (slabHom g))
      (companion (tightUnion a' b')) mf mχ')
    (@Companions.markedComp _ _ (companions 0) _ _ _ (companion (tightUnion a b))
      (slabHom (tensorHom f g)) mχ (@markedSlab _ _ (tensorHom f g) μ))
    (@isDiffeoCell_iso_comp _ _ _ _ _ mf mχ' ‹_› ‹_›)
    (@isDiffeoCell_iso_comp _ _ _ _ _ mχ (@markedSlab _ _ (tensorHom f g) μ) ‹_›
      (@isDiffeoCell_markedSlab _ _ _ μ)) _
    (isDiffeoCell_cell _ _ (squareDiffeo (isCellMap_slabUnion f g)))

/-- The equation of tight morphisms for the associators. -/
theorem orientedComparison_assoc :
    (Tight.sumAssoc _ _ _).trans (((Tight.refl _).sum (tightUnion b c)).trans
        (tightUnion a (b.disjUnion c))) =
      ((tightUnion a b).sum (Tight.refl _)).trans ((tightUnion (a.disjUnion b) c).trans
        (imageTight orientedSlabFunctor (tensorCompanions 0) (associator a b c).hom :)) := by
  rw [imageTight_eq_endTight (associator a b c).hom]
  exact (tightUnion_assoc a b c).symm

/-- The equation of tight morphisms for the left unitors. -/
theorem orientedComparison_left :
    (tightUnit.sum (Tight.refl _)).trans ((tightUnion BordismPoints.empty a).trans
        (imageTight orientedSlabFunctor (tensorCompanions 0) (leftUnitor a).hom :)) =
      Tight.emptySum (CobBicat.of (orientedPoints a)) := by
  rw [imageTight_eq_endTight (leftUnitor a).hom]
  exact tightUnion_leftUnit a

/-- The equation of tight morphisms for the right unitors. -/
theorem orientedComparison_right :
    imageTight orientedSlabFunctor (tensorCompanions 0) (rightUnitor a).hom =
      Tight.trans
        (Tight.sumEmpty (CobBicat.of (orientedPoints a))).symm
        (((Tight.refl _).sum tightUnit).trans (tightUnion a BordismPoints.empty)) := by
  rw [imageTight_eq_endTight (rightUnitor a).hom]
  exact ClosedOrientedManifold.OrientedDiffeo.ext fun y =>
    (a.disjUnion BordismPoints.empty).toSubmanifold.incl_injective
      ((incl_repDiffeo _ y).trans (incl_pointsUnion_inl y).symm)

/-- The equation of tight morphisms for the braidings. -/
theorem orientedComparison_braid :
    (tightUnion a b).trans
        (imageTight orientedSlabFunctor (tensorCompanions 0) (braiding a b) :) =
      (Tight.sumComm _ _).trans (tightUnion b a) := by
  rw [imageTight_eq_endTight (braiding a b)]
  exact tightUnion_comm a b

end Bridge.Bord2
