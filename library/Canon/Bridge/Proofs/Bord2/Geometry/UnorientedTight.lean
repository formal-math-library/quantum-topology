/-
The unoriented comparison of tensor products on structure 1-morphisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedComparison

/-!
# Tight morphisms of the unoriented comparison of tensor products

The tight morphisms of the comparison of disjoint unions of points, for signs of any kind, with
disjoint unions of unoriented manifolds satisfy the equations of a symmetric monoidal
homomorphism, and its squares at structure 1-morphisms are canonical.

## Main results

* `Bridge.Bord2.Unsigned.isCanonical_chiNat`.
* `Bridge.Bord2.Unsigned.comparison_assoc`, `comparison_left`, `comparison_right`,
  `comparison_braid`.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace Bridge.Bord2.Unsigned

open Canon Canon.Bridge Unoriented Unoriented.BordismB Unoriented.BordismB.TwoBordism
  Unoriented.CobBicat BordismPoints MooreBordism
open SymmetricMonoidalBicategoryData

variable {ε : Type} [InvolutiveNeg ε]

variable (a b c : BordismPoints ε)

/-- The square of the comparison at structure 1-morphisms is canonical. -/
theorem isCanonical_chiNat {a a' b b' : BordismPoints ε} (f : a ⟶ a') (g : b ⟶ b')
    [IsStructural f] [IsStructural g] :
    (tensorCompanions 0).toCompanions.IsCanonical (comparison.chiNat f g).hom := by
  let := structuralMarking f
  let := structuralMarking g
  let μ := structuralMarking (tensorHom f g)
  let mχ : (companions 0).Marked (companion (unorientedTightUnion a b)) :=
    (companions 0).markedCompanion (unorientedTightUnion a b)
  let mχ' : (companions 0).Marked (companion (unorientedTightUnion a' b')) :=
    (companions 0).markedCompanion (unorientedTightUnion a' b')
  have : IsDiffeoCell mχ.iso.hom := isDiffeoCell_id (companion (unorientedTightUnion a b))
  have : IsDiffeoCell mχ'.iso.hom := isDiffeoCell_id (companion (unorientedTightUnion a' b'))
  let mf : (companions 0).Marked (homSum (unorientedSlabHom f) (unorientedSlabHom g)) :=
    @TensorCompanions.markedTensor _ _ (tensorCompanions 0) _ _ _ _ (unorientedSlabHom f)
      (unorientedSlabHom g)
      (markedSlab f) (markedSlab g)
  have : IsDiffeoCell mf.iso.hom := isDiffeoCell_iso_sum (unorientedSlabHom f) (unorientedSlabHom g)
  exact @isCanonical_of_isDiffeoCell _ _ _ _
    (@Companions.markedComp _ _ (companions 0) _ _ _
      (homSum (unorientedSlabHom f) (unorientedSlabHom g))
      (companion (unorientedTightUnion a' b')) mf mχ')
    (@Companions.markedComp _ _ (companions 0) _ _ _ (companion (unorientedTightUnion a b))
      (unorientedSlabHom (tensorHom f g)) mχ (@markedSlab _ _ _ _ (tensorHom f g) μ))
    (@isDiffeoCell_iso_comp _ _ _ _ _ mf mχ' ‹_› ‹_›)
    (@isDiffeoCell_iso_comp _ _ _ _ _ mχ (@markedSlab _ _ _ _ (tensorHom f g) μ) ‹_›
      (@isDiffeoCell_markedSlab _ _ _ _ _ μ)) _
    (isDiffeoCell_cell _ _ (squareDiffeo (isCellMap_unorientedSlabUnion f g)))

/-- The equation of tight morphisms for the associators. -/
theorem comparison_assoc :
    (ClosedManifold.sumAssoc _ _ _).trans (((Tight.refl _).sum (unorientedTightUnion b c)).trans
        (unorientedTightUnion a (b.disjUnion c))) =
      ((unorientedTightUnion a b).sum (Tight.refl _)).trans
        ((unorientedTightUnion (a.disjUnion b) c).trans
        (imageTight unorientedSlabFunctor (tensorCompanions 0) (associator a b c).hom :)) := by
  rw [imageTight_eq_endTight (associator a b c).hom]
  exact (tightUnion_assoc a b c).symm

/-- The equation of tight morphisms for the left unitors. -/
theorem comparison_left :
    (tightUnit.sum (Tight.refl _)).trans ((unorientedTightUnion BordismPoints.empty a).trans
        (imageTight unorientedSlabFunctor (tensorCompanions 0) (leftUnitor a).hom :)) =
      ClosedManifold.emptySum (unorientedPoints a) := by
  rw [imageTight_eq_endTight (leftUnitor a).hom]
  exact tightUnion_leftUnit a

/-- The equation of tight morphisms for the right unitors. -/
theorem comparison_right :
    imageTight unorientedSlabFunctor (tensorCompanions 0) (rightUnitor a).hom =
      Diffeomorph.trans
        (ClosedManifold.sumEmpty (unorientedPoints a)).symm
        (((Tight.refl _).sum tightUnit).trans (unorientedTightUnion a BordismPoints.empty)) := by
  rw [imageTight_eq_endTight (rightUnitor a).hom]
  exact Diffeomorph.ext fun y =>
    (a.disjUnion BordismPoints.empty).toSubmanifold.incl_injective
      ((incl_repDiffeo _ y).trans (incl_pointsUnion_inl y).symm)

/-- The equation of tight morphisms for the braidings. -/
theorem comparison_braid :
    (unorientedTightUnion a b).trans
        (imageTight unorientedSlabFunctor (tensorCompanions 0) (braiding a b) :) =
      (ClosedManifold.sumComm _ _).trans (unorientedTightUnion b a) := by
  rw [imageTight_eq_endTight (braiding a b)]
  exact tightUnion_comm a b

end Bridge.Bord2.Unsigned
