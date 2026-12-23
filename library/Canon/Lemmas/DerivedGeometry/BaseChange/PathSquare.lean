import Canon.Lemmas.DerivedGeometry.IntegralTransform.FibreProductSquares
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst

/-!
# The strict square of a path replacement

The fibre product of two maps is the strict pullback of the path replacement of the second along
the first, on points and on dg points, and the path replacement projects to the target by a left
fibration.  The inclusion of constant paths and the end of the paths give inverse equivalences of
quasi-coherent sheaves, and the transformation of pullbacks of the fibre product is that of the
path replacement followed by pullback.

## Main results

* `DerivedGeometry.Prestack.isPullback_points_toPathReplacement`,
  `DerivedGeometry.Prestack.isPullback_dgPoints_toPathReplacement`.
* `DerivedGeometry.Prestack.leftFibrations_dgPointsAlgebra`,
  `DerivedGeometry.Prestack.leftFibrations_dgPointsMap`,
  `DerivedGeometry.Prestack.pathReplacement.leftFibrations_points`.
* `DerivedGeometry.Prestack.pathReplacement.isEquivalence_underlyingPullback_snd`,
  `DerivedGeometry.Prestack.pathReplacement.isEquivalence_underlyingPullback_incl`.
* `DerivedGeometry.Prestack.pullbackTransformation_eq_comp`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open SSet.modelCategoryQuillen

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y U V : Prestack k}

/-- The algebras of dg points form a left fibration over semifree algebras. -/
theorem leftFibrations_dgPointsAlgebra (Y : Prestack k) : SSet.leftFibrations (dgPoints.algebra Y) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) (isPullback_dgPoints Y)
    Y.property

/-- The dg points of a map of prestacks are the base change of its points. -/
theorem isPullback_dgPointsMap (g : X ⟶ Y) :
    IsPullback ((dgPoints X).ι ≫ fst _ _) (dgPointsMap g) (Hom.points g)
      ((dgPoints Y).ι ≫ fst _ _) := by
  refine IsPullback.of_bot ?_ ?_ (isPullback_dgPoints Y)
  · rw [dgPointsMap_algebra, Hom.points_proj]
    exact isPullback_dgPoints X
  · rw [dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc, whiskerRight_fst]

/-- A left fibration on points is one on dg points. -/
theorem leftFibrations_dgPointsMap (g : X ⟶ Y) (hg : SSet.leftFibrations (Hom.points g)) :
    SSet.leftFibrations (dgPointsMap g) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp)
    (isPullback_dgPointsMap g) hg

/-- A strict pullback of points is one of dg points. -/
theorem isPullback_dgPointsMap_of_points {t : U ⟶ V} {a : U ⟶ X} {b : V ⟶ Y} {s : X ⟶ Y}
    (h : IsPullback (Hom.points t) (Hom.points a) (Hom.points b) (Hom.points s))
    (w : t ≫ b = a ≫ s) :
    IsPullback (dgPointsMap t) (dgPointsMap a) (dgPointsMap b) (dgPointsMap s) := by
  refine IsPullback.of_right ?_
    (by rw [← dgPointsMap_comp, ← dgPointsMap_comp, w]) (isPullback_dgPointsMap b)
  convert (isPullback_dgPointsMap a).paste_horiz h using 1
  · rw [dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc, whiskerRight_fst]
  · rw [dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc, whiskerRight_fst]

variable (g : X ⟶ V) (f : U ⟶ V)

/-- The fibre product is the strict pullback of the path replacement on points. -/
theorem isPullback_points_toPathReplacement :
    IsPullback (Hom.points (fibreProduct.toPathReplacement g f))
      (Hom.points (fibreProduct.fst g f)) (Hom.points (pathReplacement.proj f))
      (Hom.points g) :=
  InfinityCat.pathFibreProduct.isPullback_mapFirst g.hom f.hom

/-- The fibre product is the strict pullback of the path replacement on dg points. -/
theorem isPullback_dgPoints_toPathReplacement :
    IsPullback (dgPointsMap (fibreProduct.toPathReplacement g f))
      (dgPointsMap (fibreProduct.fst g f)) (dgPointsMap (pathReplacement.proj f))
      (dgPointsMap g) :=
  isPullback_dgPointsMap_of_points (isPullback_points_toPathReplacement g f)
    (fibreProduct.toPathReplacement_proj g f)

/-- The path replacement projects to the target by a left fibration on points. -/
theorem pathReplacement.leftFibrations_points :
    SSet.leftFibrations (Hom.points (pathReplacement.proj f)) :=
  InfinityCat.pathFibreProduct.leftFibrations_fst_id f.hom U.property V.property

/-- The path replacement projects to the target by a left fibration on dg points. -/
theorem pathReplacement.leftFibrations_dgPoints :
    SSet.leftFibrations (dgPointsMap (pathReplacement.proj f)) :=
  leftFibrations_dgPointsMap _ (pathReplacement.leftFibrations_points f)

/-- The map to the path replacement keeps the point of the second source. -/
theorem fibreProduct.toPathReplacement_comp_snd :
    fibreProduct.toPathReplacement g f ≫ fibreProduct.snd (𝟙 V) f = fibreProduct.snd g f := by
  exact ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.mapFirst_snd g.hom f.hom)

variable [Algebra ℚ k]

/-- Single sheaves pull back along a composite by the composite. -/
theorem underlyingPullback_comp (a : X ⟶ Y) (b : Y ⟶ V) :
    underlyingPullback (a ≫ b) = underlyingPullback b ≫ underlyingPullback a := by
  rw [← cancel_mono (QCoh X).ι, Category.assoc, underlyingPullback, underlyingPullback,
    underlyingPullback, Subcomplex.lift_ι, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
    Category.assoc, pullback_comp]

/-- Single sheaves pull back along the identity by the identity. -/
theorem underlyingPullback_id (Y : Prestack k) : underlyingPullback (𝟙 Y) = 𝟙 _ := by
  rw [← cancel_mono (QCoh Y).ι, underlyingPullback, Subcomplex.lift_ι, pullback_id,
    Category.id_comp, Category.comp_id]

/-- **The transformation of a fibre product is that of the path replacement, pulled back.** -/
theorem pullbackTransformation_eq_comp :
    fibreProduct.pullbackTransformation g f =
      fibreProduct.pullbackTransformation (𝟙 V) f ≫
        underlyingPullback (fibreProduct.toPathReplacement g f) := by
  refine pullbackHomotopy_precomp (fibreProduct.toPathReplacement g f)
    (InfinityCat.pathFibreProduct.homotopy (𝟙 V : V ⟶ V).hom f.hom) _ _
    (InfinityCat.pathFibreProduct.mapFirst_homotopy g.hom f.hom).symm

variable [InnerFibration (moduleFamilyProj k)] [Quasicategory (moduleFamily k)]

omit [InnerFibration (moduleFamilyProj k)] [Quasicategory (moduleFamily k)] in
/-- Pullback along the end of the paths, then along the constant paths, is the identity. -/
theorem pathReplacement.underlyingPullback_snd_incl :
    underlyingPullback (fibreProduct.snd (𝟙 V) f) ≫ underlyingPullback (pathReplacement.incl f) =
      𝟙 _ := by
  rw [← underlyingPullback_comp, pathReplacement.incl_snd, underlyingPullback_id]

/-- Pullback along the constant paths is an equivalence of quasi-coherent sheaves. -/
theorem pathReplacement.isEquivalence_underlyingPullback_incl :
    InfinityCat.IsEquivalence (underlyingPullback (pathReplacement.incl f)) := by
  have h := pathReplacement.isEquivalence_underlyingPullback_snd f
  obtain ⟨_, _, -⟩ := id h
  refine InfinityCat.IsEquivalence.of_comp_left h ?_
  rw [pathReplacement.underlyingPullback_snd_incl]
  exact InfinityCat.isEquivalence_of_isIso _

/-- Pullback along the constant paths, then along the end of the paths, is equivalent to the
identity. -/
theorem pathReplacement.areNaturallyEquivalent_incl_snd :
    InfinityCat.AreNaturallyEquivalent
      (underlyingPullback (pathReplacement.incl f) ≫
        underlyingPullback (fibreProduct.snd (𝟙 V) f)) (𝟙 _) := by
  obtain ⟨hU, hP, G, -, hG⟩ := pathReplacement.isEquivalence_underlyingPullback_snd f
  have h₂ := hG.comp_right (underlyingPullback (pathReplacement.incl f) ≫
    underlyingPullback (fibreProduct.snd (𝟙 V) f))
  rw [Category.id_comp, Category.assoc,
    reassoc_of% (pathReplacement.underlyingPullback_snd_incl f)] at h₂
  exact h₂.symm.trans hG

end DerivedGeometry.Prestack
