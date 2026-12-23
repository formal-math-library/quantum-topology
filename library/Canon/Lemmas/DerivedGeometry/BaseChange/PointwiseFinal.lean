import Canon.Lemmas.DerivedGeometry.BaseChange.Extensions
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SliceFinal

/-!
# Pointwise extensions from base change over slices

A right adjoint of pullback along a map of prestacks is computed pointwise once, over slices of
the target under its dg points, pullback sends its counits to final objects: the converse of base
change along left fibrations.  This is how base change for a map of stacks follows from base
change along the affines between the points of its target (Ben-Zvi, Francis and Nadler, proof of
Proposition 3.10).

## Main definitions and results

* `DerivedGeometry.Prestack.HasPointwisePushforward`: every section has a pointwise extension.
* `DerivedGeometry.Prestack.exists_isPointwiseFinal_of_isStronglyFinal_mapSquare`: the criterion.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.MarkedPair InfinityCat.LocalComma

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  (hM : IsCoCartesianFibration (moduleFamilyProj k))
  (hq : IsCoCartesianFibration (moduleOneProj k)) [Quasicategory (DGAlgebra k)]
  {X Y : Prestack k} (f : X ⟶ Y)

/-- Pushforward along `f` is pointwise: every section along it has a pointwise final
extension. -/
abbrev HasPointwisePushforward : Prop :=
  ∀ d : (sectionsOver (moduleOneProj k) (dgPointsMap f ≫ dgPoints.algebra Y)) _⦋0⦌,
    ∃ t : (restrictionComma (moduleOneProj k) (dgPoints.algebra Y) (dgPointsMap f) d) _⦋0⦌,
      IsPointwiseFinal ((toComma (moduleOneProj k) (dgPoints.algebra Y) (dgPointsMap f) d).app _ t)

include hM hq in
/-- **Pointwise extensions from base change over slices.**  If every dg point of `Y` is the image
of a strongly initial one of a slice over which the images of the counits are final, then every
section along `f` has a pointwise final extension. -/
theorem exists_isPointwiseFinal_of_isStronglyFinal_mapSquare
    {v : (dgPoints Y : SSet.{u + 1}) ⟶ DGAlgebra k} (hv : dgPoints.algebra Y = v)
    {hX : Quasicategory (QCoh X : SSet.{u + 1})} {hY : Quasicategory (QCoh Y : SSet.{u + 1})}
    {G : (⟨_, hX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) G)
    (h : ∀ p : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, ∃ (U W : Prestack k) (g : U ⟶ Y) (a : W ⟶ X)
      (f' : W ⟶ U) (hQ : underlyingPullback f ≫ underlyingPullback a =
        underlyingPullback g ≫ underlyingPullback f') (x : (dgPoints U : SSet.{u + 1}) _⦋0⦌),
      IsPullback (dgPointsMap a) (dgPointsMap f') (dgPointsMap f) (dgPointsMap g) ∧
        leftFibrations (dgPointsMap g) ∧ (dgPointsMap g).app _ x = p ∧ IsStronglyInitial x ∧
          ∀ d, IsStronglyFinal ((overObjects.mapSquare (underlyingPullback g)
            (underlyingPullback a) hQ rfl).app _ (adj.counitObject d)))
    (d : (sectionsOver (moduleOneProj k) (dgPointsMap f ≫ v)) _⦋0⦌) :
    ∃ u : (restrictionComma (moduleOneProj k) v (dgPointsMap f) d) _⦋0⦌,
      IsPointwiseFinal ((toComma (moduleOneProj k) v (dgPointsMap f) d).app _ u) := by
  have := isIso_sectionsAlong hM (algebra_eq_dgPointsMap_comp f hv)
  obtain ⟨d₀, rfl⟩ := ((ConcreteCategory.bijective_of_isIso
    ((sectionsAlong hM X (algebra_eq_dgPointsMap_comp f hv)).app (op ⦋0⦌))).2 d)
  refine ⟨(extensionsMap hM f hv _).app _ (adj.counitObject d₀),
    isPointwiseFinal_toComma_of_restrictions hq fun p => ?_⟩
  obtain ⟨U, W, g, a, f', hQ, x, hsq, hg, hgx, hx, hfin⟩ := h p
  refine ⟨_, _, dgPointsMap g, dgPointsMap f', dgPointsMap a, hsq, x, hg, hgx, hx, ?_⟩
  have key : ∀ {d'} (e : _ = d'),
      IsStronglyFinal ((restrictionBaseMap hsq.w (moduleOneProj k) v
        (d := (sectionsAlong hM X (algebra_eq_dgPointsMap_comp f hv)).app _ d₀) (d' := d') e).app _
          ((extensionsMap hM f hv _).app _ (adj.counitObject d₀))) →
      IsStronglyFinal ((restrictionBaseMap hsq.w (moduleOneProj k) v
        (d := (sectionsAlong hM X (algebra_eq_dgPointsMap_comp f hv)).app _ d₀) rfl).app _
          ((extensionsMap hM f hv _).app _ (adj.counitObject d₀))) := by
    rintro _ rfl h'
    exact h'
  exact key _ ((isStronglyFinal_mapSquare_iff hM hv hsq.w hQ _).1 (hfin d₀))

end DerivedGeometry.Prestack
