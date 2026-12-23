import Canon.Lemmas.DerivedGeometry.BaseChange.FibreProductExtensions
import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback

/-!
# Base change of pushforward along left fibrations

Any map `g : Y' ⟶ Y` is a section of a trivial fibration followed by a left fibration, its path
replacement.  So for a left fibration `p : X ⟶ Y` with pointwise pushforward, pushforward commutes
with pullback along `g` in every cartesian square of dg points over `g`.

## Main results

* `DerivedGeometry.Prestack.isStronglyFinal_mapSquare_of_leftFibration`: base change along any map.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.MarkedPair InfinityCat.LocalComma

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (hM : IsCoCartesianFibration (moduleFamilyProj k))
  (hq : IsCoCartesianFibration (moduleOneProj k)) [Quasicategory (DGAlgebra k)]
  {X Y X' Y' : Prestack k} (p : X ⟶ Y) (hp : SSet.leftFibrations (Hom.points p))

include hM hq hp in
/-- **Base change of a left fibration along any map**: pullback sends the counits of a pointwise
pushforward to final objects. -/
theorem isStronglyFinal_mapSquare_of_leftFibration (hP : HasPointwisePushforward p)
    {hX : Quasicategory (QCoh X : SSet.{u + 1})} {hY : Quasicategory (QCoh Y : SSet.{u + 1})}
    {G : (⟨_, hX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback p)) G)
    (g : Y' ⟶ Y) {a : X' ⟶ X} {p' : X' ⟶ Y'}
    (hsq : IsPullback (dgPointsMap a) (dgPointsMap p') (dgPointsMap p) (dgPointsMap g))
    (hQ : underlyingPullback p ≫ underlyingPullback a =
      underlyingPullback g ≫ underlyingPullback p')
    (d : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
    IsStronglyFinal ((overObjects.mapSquare (underlyingPullback g) (underlyingPullback a)
      hQ rfl).app _ (adj.counitObject d)) := by
  have := quasicategory_dgPoints Y
  have := quasicategory_dgPoints (pathReplacement g)
  have hW := strictPullback.isPullback_dgPointsMap (pathReplacement.proj g) p hp
  have hg : dgPointsMap (pathReplacement.incl g) ≫ dgPointsMap (pathReplacement.proj g) =
      dgPointsMap g := by rw [← dgPointsMap_comp, pathReplacement.incl_proj]
  let j := hW.lift (dgPointsMap p' ≫ dgPointsMap (pathReplacement.incl g)) (dgPointsMap a)
    (by rw [Category.assoc, hg, hsq.w])
  have hj₂ : j ≫ dgPointsMap (strictPullback.snd (pathReplacement.proj g) p hp) = dgPointsMap a :=
    hW.lift_snd _ _ _
  have hj : IsPullback j (dgPointsMap p')
      (dgPointsMap (strictPullback.fst (pathReplacement.proj g) p hp))
      (dgPointsMap (pathReplacement.incl g)) := by
    refine IsPullback.of_right ?_ (hW.lift_fst _ _ _) hW.flip
    rw [hj₂, hg]
    exact hsq
  refine (isStronglyFinal_mapSquare_iff hM (rfl : dgPoints.algebra Y = _) hsq.w hQ _).2 ?_
  exact isStronglyFinal_restrictionBaseMap_factor hq (pathReplacement.leftFibrations_dgPoints g)
    hW.flip (strictPullback.leftFibrations_dgPointsMap_fst (pathReplacement.proj g) p hp)
    (pathReplacement.trivialFibrations_dgPointsMap_snd g)
    (pathReplacement.dgPointsMap_incl_snd g)
    (by rw [dgPointsMap_algebra, dgPointsMap_algebra, dgPointsMap_algebra])
    hj hg hj₂ hsq.w _ (isPointwiseFinal_counitObject hM p rfl hq hP adj d)

end DerivedGeometry.Prestack
