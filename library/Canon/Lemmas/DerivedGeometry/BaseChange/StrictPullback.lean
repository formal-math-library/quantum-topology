import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge

/-!
# Strict pullbacks of prestacks along left fibrations

The strict pullback of a left fibration of points is again a prestack, and its dg points are the
pullback of dg points.  Pulling a left fibration back to the slice under a point shows that it is
affine on dg points as soon as it is affine on points, when dg algebras model animated algebras.

## Main definitions and results

* `DerivedGeometry.Prestack.strictPullback`, with `strictPullback.fst` and `strictPullback.snd`.
* `DerivedGeometry.Prestack.strictPullback.isPullback_dgPointsMap`: its dg points.
* `DerivedGeometry.Prestack.isAffineMorphism_dgPointsMap`: affineness on dg points.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {U Y Z : Prestack k} (f : U ⟶ Z) (g : Y ⟶ Z)
  (hg : SSet.leftFibrations (Hom.points g))

/-- The strict pullback of a left fibration of points. -/
def strictPullback : Prestack k :=
  ⟨Over.mk (Limits.pullback.fst (Hom.points f) (Hom.points g) ≫ U.proj),
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
        (IsPullback.of_hasPullback (Hom.points f) (Hom.points g)).flip hg) U.2⟩

/-- The projection of the strict pullback to the first factor. -/
def strictPullback.fst : strictPullback f g hg ⟶ U :=
  ObjectProperty.homMk (Over.homMk (Limits.pullback.fst (Hom.points f) (Hom.points g)) rfl)

/-- The projection of the strict pullback to the second factor. -/
def strictPullback.snd : strictPullback f g hg ⟶ Y :=
  ObjectProperty.homMk (Over.homMk (Limits.pullback.snd (Hom.points f) (Hom.points g)) (by
    change Limits.pullback.snd _ _ ≫ Y.proj = Limits.pullback.fst _ _ ≫ U.proj
    rw [← Hom.points_proj f, ← Hom.points_proj g, ← Category.assoc, ← pullback.condition,
      Category.assoc]))

/-- The square of the strict pullback commutes. -/
theorem strictPullback.condition :
    strictPullback.fst f g hg ≫ f = strictPullback.snd f g hg ≫ g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext pullback.condition)

/-- The strict pullback on points. -/
theorem strictPullback.isPullback_points :
    IsPullback (Hom.points (strictPullback.fst f g hg)) (Hom.points (strictPullback.snd f g hg))
      (Hom.points f) (Hom.points g) :=
  IsPullback.of_hasPullback _ _

/-- The strict pullback on dg points. -/
theorem strictPullback.isPullback_dgPointsMap :
    IsPullback (dgPointsMap (strictPullback.fst f g hg))
      (dgPointsMap (strictPullback.snd f g hg)) (dgPointsMap f) (dgPointsMap g) :=
  isPullback_dgPointsMap_of_points (strictPullback.isPullback_points f g hg)
    (strictPullback.condition f g hg)

/-- The projection to the first factor is a left fibration on dg points. -/
theorem strictPullback.leftFibrations_dgPointsMap_fst :
    SSet.leftFibrations (dgPointsMap (strictPullback.fst f g hg)) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
    (strictPullback.isPullback_dgPointsMap f g hg).flip (leftFibrations_dgPointsMap g hg)

include hg in
/-- **A left fibration of points which is affine is affine on dg points.** -/
theorem isAffineMorphism_dgPointsMap [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    (ha : IsAffineMorphism (Hom.points g)) : IsAffineMorphism (dgPointsMap g) := by
  have := pointSlice.quasicategory_base Z
  have := quasicategory_dgPoints Z
  refine isAffineMorphism_iff_forall_underObjects.2 fun y => ?_
  let s := pointSlice.toBase Z y.1.1
  rw [← pointSlice.dgPointsMap_identityDGPoint Z y,
    ← exists_isStronglyInitial_pullback_iff (pointSlice.leftFibrations_dgPointsMap Z y.1.1)
      (pointSlice.isStronglyInitial_identityDGPoint Z y hT)]
  exact (exists_isStronglyInitial_iff_of_iso
    (strictPullback.isPullback_dgPointsMap s g hg).isoPullback).1
      ((exists_isStronglyInitial_iff_of_isEquivalence
        (isEquivalence_dgPoints_fst hT (strictPullback s g hg))).2
        (ha.exists_isStronglyInitial_pullback (pointSlice.leftFibrations_points Z y.1.1)
          (HomInitial.isStronglyInitial_identity y.1.1)))

end DerivedGeometry.Prestack
