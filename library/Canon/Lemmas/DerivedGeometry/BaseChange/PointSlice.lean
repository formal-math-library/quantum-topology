import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport

/-!
# The slice of a prestack under a point

The points of a prestack under a fixed point form a prestack with a left fibration to it.  When
dg algebras model animated algebras, the identity at a dg point is strongly initial among its dg
points, so evaluation there identifies its quasi-coherent sheaves with the modules over the
algebra of the point, and the evaluation of a sheaf at the point is its pullback to the slice.

## Main definitions and results

* `DerivedGeometry.Prestack.pointSlice`, with `pointSlice.toBase` and `pointSlice.identityDGPoint`.
* `DerivedGeometry.Prestack.pointSlice.leftFibrations_dgPointsMap`: the left fibration.
* `DerivedGeometry.Prestack.pointSlice.isStronglyInitial_identityDGPoint`.
* `DerivedGeometry.Prestack.pointSlice.isEquivalence_evaluation`,
  `DerivedGeometry.Prestack.pointSlice.isEquivalence_underlyingEvaluation`.
* `DerivedGeometry.Prestack.pointSlice.underlyingPullback_comp_evaluation`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The points of a prestack form a quasicategory. -/
theorem pointSlice.quasicategory_base (Y : Prestack k) : Quasicategory Y.points := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Y.proj := SSet.leftFibrations.innerFibration Y.property
  exact SSet.quasicategory_of_innerFibration Y.proj

/-- The slice of a prestack under one of its points, as a prestack. -/
noncomputable def pointSlice (Y : Prestack k) (z : Y.points _⦋0⦌) : Prestack k :=
  ⟨Over.mk (altSlice.forget (SSet.const z : Δ[0] ⟶ Y.points) ≫ Y.proj),
    have := pointSlice.quasicategory_base Y
    SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ (altSlice.leftFibrations_forget _) Y.property⟩

/-- The map of the slice under a point to the prestack. -/
noncomputable def pointSlice.toBase (Y : Prestack k) (z : Y.points _⦋0⦌) :
    pointSlice Y z ⟶ Y :=
  ObjectProperty.homMk (Over.homMk (altSlice.forget (SSet.const z : Δ[0] ⟶ Y.points)) rfl)

/-- The slice maps to the prestack by a left fibration on points. -/
theorem pointSlice.leftFibrations_points (Y : Prestack k) (z : Y.points _⦋0⦌) :
    SSet.leftFibrations (Hom.points (pointSlice.toBase Y z)) :=
  have := pointSlice.quasicategory_base Y
  altSlice.leftFibrations_forget _

/-- The slice maps to the prestack by a left fibration on dg points. -/
theorem pointSlice.leftFibrations_dgPointsMap (Y : Prestack k) (z : Y.points _⦋0⦌) :
    SSet.leftFibrations (dgPointsMap (pointSlice.toBase Y z)) :=
  Prestack.leftFibrations_dgPointsMap _ (pointSlice.leftFibrations_points Y z)

/-- The identity of a point, as a point of the slice under it. -/
noncomputable def pointSlice.identityPoint (Y : Prestack k) (z : Y.points _⦋0⦌) :
    (pointSlice Y z).points _⦋0⦌ :=
  altSlice.coconeVertexOf (p := (SSet.const z : Δ[0] ⟶ Y.points)) (SSet.const z) z
    (SSet.comp_const _ _) (SSet.comp_const _ _)

/-- The identity at a point lies over it. -/
theorem pointSlice.toBase_identityPoint (Y : Prestack k) (z : Y.points _⦋0⦌) :
    (Hom.points (pointSlice.toBase Y z)).app _ (pointSlice.identityPoint Y z) = z :=
  SSet.yonedaEquiv_const z

variable (Y : Prestack k) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)

/-- The identity at a dg point, as a dg point of the slice under its point. -/
noncomputable def pointSlice.identityDGPoint :
    (dgPoints (pointSlice Y y.1.1) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(pointSlice.identityPoint Y y.1.1, y.1.2),
    (congrArg (Y.proj.app _) (pointSlice.toBase_identityPoint Y y.1.1)).trans y.2⟩

/-- The identity at a dg point lies over it. -/
theorem pointSlice.dgPointsMap_identityDGPoint :
    (dgPointsMap (pointSlice.toBase Y y.1.1)).app _ (pointSlice.identityDGPoint Y y) = y :=
  Subtype.ext (Prod.ext (pointSlice.toBase_identityPoint Y y.1.1) rfl)

/-- When dg algebras model animated algebras, the identity at a dg point is strongly initial in
the slice under it. -/
theorem pointSlice.isStronglyInitial_identityDGPoint
    (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    IsStronglyInitial (pointSlice.identityDGPoint Y y) :=
  have := pointSlice.quasicategory_base Y
  isStronglyInitial_dgPoint_of_point hT (pointSlice Y y.1.1)
    (HomInitial.isStronglyInitial_identity y.1.1)

variable [Algebra ℚ k]

/-- The value of a sheaf at a dg point is its pullback to the slice, evaluated at the identity. -/
theorem pointSlice.pullback_comp_evaluation :
    pullback (pointSlice.toBase Y y.1.1) ≫
        evaluation (pointSlice Y y.1.1) (pointSlice.identityDGPoint Y y) =
      evaluation Y y := by
  refine (cancel_mono (Mod ((dgPoints.algebra Y).app _ y)).ι).1 ?_
  have h := coCartesianSectionsRestrict_comp_eval (moduleFamilyProj k)
    (dgPoints.algebra Y ▷ NFin.{u + 1}) (dgPointsMap (pointSlice.toBase Y y.1.1))
    (pointSlice.identityDGPoint Y y)
  rw [pointSlice.dgPointsMap_identityDGPoint] at h
  refine Eq.trans ?_ (h.trans (Subcomplex.lift_ι _ _).symm)
  rfl

/-- The module of a sheaf at a dg point is that of its pullback to the slice at the identity. -/
theorem pointSlice.underlyingPullback_comp_evaluation :
    underlyingPullback (pointSlice.toBase Y y.1.1) ≫
        underlyingEvaluation (pointSlice Y y.1.1) (pointSlice.identityDGPoint Y y) =
      underlyingEvaluation Y y := by
  refine (cancel_mono (underlying (modProj ((dgPoints.algebra Y).app _ y))).ι).1 ?_
  refine Eq.trans ?_ (Subcomplex.lift_ι _ _).symm
  rw [← pointSlice.pullback_comp_evaluation Y y]
  rfl

variable (hT : InfinityCat.IsEquivalence (toAnimated k))
include hT

/-- Evaluation at the identity identifies the families of sheaves on the slice with the tuples of
modules over the algebra of the point. -/
theorem pointSlice.isEquivalence_evaluation (hq : IsCoCartesianFibration (moduleFamilyProj k)) :
    InfinityCat.IsEquivalence
      (evaluation (pointSlice Y y.1.1) (pointSlice.identityDGPoint Y y)) :=
  isEquivalence_evaluation_of_isStronglyInitial hq _
    (pointSlice.isStronglyInitial_identityDGPoint Y y hT)

/-- Evaluation at the identity is a symmetric monoidal equivalence. -/
theorem pointSlice.isSymMonFunctor_evaluation (hq : IsCoCartesianFamily (moduleFamilyProj k)) :
    IsSymMonFunctor (qcohProj (pointSlice Y y.1.1))
        (modProj ((dgPoints.algebra (pointSlice Y y.1.1)).app _
          (pointSlice.identityDGPoint Y y)))
        (evaluation (pointSlice Y y.1.1) (pointSlice.identityDGPoint Y y)) ∧
      InfinityCat.IsEquivalence
        (evaluation (pointSlice Y y.1.1) (pointSlice.identityDGPoint Y y)) :=
  have := quasicategory_dgAlgebra k
  ⟨Prestack.isSymMonFunctor_evaluation hq _ _, pointSlice.isEquivalence_evaluation Y y hT hq.1⟩

/-- **Sheaves on the slice under a point are the modules over its algebra.** -/
theorem pointSlice.isEquivalence_underlyingEvaluation
    (hq : IsCoCartesianFibration (moduleFamilyProj k)) :
    InfinityCat.IsEquivalence
      (underlyingEvaluation (pointSlice Y y.1.1) (pointSlice.identityDGPoint Y y)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := hq.1
  have : InnerFibration (modProj ((dgPoints.algebra (pointSlice Y y.1.1)).app _
      (pointSlice.identityDGPoint Y y))) :=
    ⟨MorphismProperty.of_isPullback (P := innerFibrations) (isPullback_mod _)
      (mem_innerFibrations _)⟩
  have : Quasicategory (underlying (modProj ((dgPoints.algebra (pointSlice Y y.1.1)).app _
      (pointSlice.identityDGPoint Y y))) : SSet.{u + 1}) :=
    quasicategory_fibre (modProj _) _
  obtain ⟨e, he, hei⟩ := exists_isEquivalence_of_isStronglyInitial hq (pointSlice Y y.1.1)
    (pointSlice.isStronglyInitial_identityDGPoint Y y hT)
  convert he using 1
  exact (cancel_mono (underlying (modProj _)).ι).1
    ((Subcomplex.lift_ι _ _).trans hei.symm)

end DerivedGeometry.Prestack
