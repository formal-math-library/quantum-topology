import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.AffineProduct.SpecProduct
import Canon.Lemmas.DerivedGeometry.AffineSheaves.SpecPoints
import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialTriples
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PushoutCommas

/-!
# The dg points of a product of affine prestacks

When dg algebras model animated algebras, the dg points of a product of two prestacks over the
point are, up to equivalence, the fibre product of theirs over dg algebras, and the map of the dg
points of an affine prestack to those of the point has initial triples at every point, given by
pushouts of dg algebras.

## Main results

* `DerivedGeometry.Prestack.isIso_algebra_point`
* `DerivedGeometry.Prestack.exists_isStronglyInitial_triples_toPoint`
* `DerivedGeometry.Prestack.isEquivalence_dgPoints_lift_of_isProduct`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open InfinityCat SSet.ArrowRetraction

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The dg points of the point are the dg algebras. -/
theorem isIso_algebra_point : IsIso (dgPoints.algebra (point k)) := by
  have : IsIso (point k).proj := inferInstanceAs (IsIso (𝟙 _))
  exact (isPullback_dgPoints (point k)).isIso_snd_of_isIso

/-- The dg points of a prestack map to those of the point by a left fibration. -/
theorem leftFibrations_dgPointsMap_toPoint (Y : Prestack k) :
    SSet.leftFibrations (dgPointsMap (toPoint Y)) :=
  leftFibrations_dgPointsMap _ Y.property

/-- The fibre product of dg points over dg algebras is that over the dg points of the point. -/
theorem isPullback_dgPointsMap_toPoint (X Y : Prestack k) :
    IsPullback (Limits.pullback.fst (dgPoints.algebra X) (dgPoints.algebra Y))
      (Limits.pullback.snd (dgPoints.algebra X) (dgPoints.algebra Y))
      (dgPointsMap (toPoint X)) (dgPointsMap (toPoint Y)) := by
  have := isIso_algebra_point (k := k)
  exact (IsPullback.of_hasPullback (dgPoints.algebra X) (dgPoints.algebra Y)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (dgPoints.algebra (point k))).symm
    (by simp) (by simp)
    (by simp [← dgPointsMap_algebra (toPoint X)])
    (by simp [← dgPointsMap_algebra (toPoint Y)])

variable [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
include hT

/-- The dg points of an affine prestack have initial triples over every dg point of the point. -/
theorem exists_isStronglyInitial_triples_toPoint
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (y : (Δ[0] : SSet.{u + 1}) ⟶ dgPoints (point k)) :
    ∃ c : (arrowTriples y (dgPointsMap (toPoint (Spec A)))) _⦋0⦌, IsStronglyInitial c := by
  have := quasicategory_dgAlgebra k
  have hl := leftFibrations_dgPointsAlgebra (point k)
  have := hl.innerFibration
  have : Quasicategory (dgPoints (point k) : SSet.{u + 1}) :=
    SSet.quasicategory_of_innerFibration (dgPoints.algebra (point k))
  obtain ⟨x, hx⟩ := exists_dgPoint_isStronglyInitial hT A
  have ht := (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point (groundPoint k)).1
    (isStronglyInitial_groundSemifree k)
  have haff : IsAffineMorphism (dgPointsMap (toPoint (Spec A))) :=
    isAffineMorphism_of_hasPushouts (hasPushouts_dgAlgebra k) hl
      ((congrArg (fun t => SSet.leftFibrations t) (dgPointsMap_algebra (toPoint (Spec A)))).mpr
        (leftFibrations_dgPointsAlgebra (Spec A)))
      ht (isStronglyInitial_dgPoint_of_point hT (Spec A) hx)
  obtain ⟨c, hc⟩ := haff.exists_leftAnodyne (SSet.yonedaEquiv y)
  have hy : y = SSet.const (SSet.yonedaEquiv y) :=
    (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  rw [hy]
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := SSet.ChainColimit.quasicategory_stdSimplex 0
  have := LocalComma.quasicategory_arrowTriples (leftFibrations_dgPointsMap_toPoint (Spec A))
    (SSet.const (SSet.yonedaEquiv y) : (Δ[0] : SSet.{u + 1}) ⟶ dgPoints (point k))
  exact ⟨SSet.yonedaEquiv c, isStronglyInitial_of_leftAnodyne
    (by rwa [Equiv.symm_apply_apply])⟩

omit [Algebra ℚ k] in
/-- **The dg points of a product** are equivalent to the fibre product of the dg points. -/
theorem isEquivalence_dgPoints_lift_of_isProduct {X Y Z : Prestack k} {p : Z ⟶ X} {q : Z ⟶ Y}
    (h : IsProduct p q) :
    InfinityCat.IsEquivalence (Limits.pullback.lift (dgPointsMap p) (dgPointsMap q)
      ((dgPointsMap_algebra p).trans (dgPointsMap_algebra q).symm)) := by
  obtain ⟨-, -, G, -, hG⟩ := id hT
  have := animatedAlgebras.quasicategory k
  let ρ : Limits.pullback X.proj Y.proj ⟶ animatedAlgebras k := pullback.fst _ _ ≫ X.proj
  have hρ : SSet.leftFibrations ρ :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
        (IsPullback.of_hasPullback X.proj Y.proj).flip Y.property) X.property
  have hm := ((isCoCartesianFibration_of_leftFibrations hρ).exists_isEquivalence_lift_of_isPullback
    (isPullback_pairs_dgPoints X Y) hT hG.symm).1
  refine InfinityCat.IsEquivalence.of_comp_right hm ?_
  convert (isEquivalence_dgPoints_fst hT Z).comp h using 1
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    rw [pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst, dgPointsMap,
      Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst, Category.assoc]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    rw [pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd, dgPointsMap,
      Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst, Category.assoc]

end DerivedGeometry.Prestack
