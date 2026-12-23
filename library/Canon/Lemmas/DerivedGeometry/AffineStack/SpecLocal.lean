import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.AffineSheaves.SpecPoints
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.CorepresentedPrecomp
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.ReflectiveRestriction
import Canon.Lemmas.InfinityCat.UnderVertex.Initial
import Canon.Lemmas.InfinityCat.UnderVertex.LimitCone

/-!
# Affine prestacks are local along limit cones of dg algebras

When dg algebras model animated algebras, an affine prestack is local along the inclusion of the
base of a limit cone of dg algebras, read in animated algebras: the arrows out of every algebra
are local along it and corepresent the points.

## Main results

* `DerivedGeometry.Prestack.isLocalAlong_spec_of_isLimitCone`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  InfinityCat InfinityCat.ConeCylinder InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **An affine prestack is local along a limit cone of dg algebras.** -/
theorem isLocalAlong_spec_of_isLimitCone (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) [Quasicategory (DGAlgebra k)]
    {P : Type (u + 1)} [Category.{u + 1} P] {B : SSet.{u + 1}}
    (φ : nerve (WithInitial P) ≅ B) (Y : B ⟶ DGAlgebra k) (ι : nerve P ⟶ B)
    (hι : inclMap P ≫ φ.hom = ι)
    (hc : IsLimitCone (stdSimplex.isTerminalObj₀.from (DGAlgebra k)) (φ.hom ≫ Y)) :
    IsLocalAlong (Over.homMk ι rfl :
      Over.mk (ι ≫ Y ≫ toAnimated k) ⟶ Over.mk (Y ≫ toAnimated k)) (Spec A).1 := by
  subst hι
  have := animatedAlgebras.quasicategory k
  obtain ⟨y, hy₀⟩ := exists_dgPoint_isStronglyInitial hT A
  have sq := isPullback_dgPoints (Spec A)
  have hP : leftFibrations (dgPoints.algebra (Spec A)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq (Spec A).2
  let t := (dgPoints.algebra (Spec A)).app (op ⦋0⦌) y
  have hq := underVertex.leftFibrations_forget t
  let g₁ : Over.mk (inclMap P ≫ φ.hom ≫ Y) ⟶ Over.mk (φ.hom ≫ Y) := Over.homMk (inclMap P) rfl
  let g₂ : Over.mk (φ.hom ≫ Y) ⟶ Over.mk Y := Over.homMk φ.hom rfl
  let W : Over (DGAlgebra k) := Over.mk (underVertex.forget t)
  have : IsIso g₂ := (Over.isoMk φ rfl : Over.mk (φ.hom ≫ Y) ≅ Over.mk Y).isIso_hom
  have h : IsLocalAlong (g₁ ≫ g₂) W :=
    IsLocalAlong.comp (ConeCylinder.isLocalAlong_forget_of_isLimitCone hc t)
      (isLocalAlong_of_isIso hq g₂)
  let j : nerve P ⟶ B := inclMap P ≫ φ.hom
  have h₂ := leftFibrations.isWeakEquivalence_precomp_of_isStronglyInitial hP hq
    (isStronglyInitial_dgPoint_of_point hT (Spec A) hy₀)
    (underVertex.isStronglyInitial_idVertex t) (underVertex.forget_idVertex t).symm j Y
    ((@SSet.isEquivalence_iff_isWeakEquivalence _ _ (hq.kanComplex_mapOver _)
      (hq.kanComplex_mapOver _) _).1 ((SSet.isLocalAlong_iff_isEquivalence_precomp _ _).1 h))
  refine (SSet.isLocalAlong_iff_isEquivalence_precomp _ _).2
    ((@SSet.isEquivalence_iff_isWeakEquivalence _ _ ((Spec A).2.kanComplex_mapOver _)
      ((Spec A).2.kanComplex_mapOver _) _).2 ?_)
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (mapOverIsoOfIsPullback sq Y).hom) ?_
  refine Eq.mpr ?_ (h₂.comp
    (HigherCat.isWeakEquivalence_of_isIso (mapOverIsoOfIsPullback sq (j ≫ Y)).hom))
  refine congrArg HigherCat.IsWeakEquivalence (Eq.symm ?_)
  apply mapOver.hom_ext
  simp only [mapOverIsoOfIsPullback, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    mapOver.whiskerLeft_curry_ev, mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc,
    reassoc_of% (mapOver.whiskerLeft_precomp_ev j (rfl : j ≫ Y = j ≫ Y)
      (dgPoints.algebra (Spec A)))]
  rfl

end DerivedGeometry.Prestack
