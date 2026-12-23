import Canon.Bridge.Proofs.DerivedGeometry.RanResolutionLocality
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.DeRhamPointEvaluation
import Canon.Lemmas.DerivedGeometry.RanContractible.PullbackRestriction
import Canon.Lemmas.DerivedGeometry.RanContractible.SectionRepresentatives
import Canon.Lemmas.DerivedGeometry.ReducedPoints.RanIndexContractible
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful

/-!
# D-modules on the point inside those on the Ran space

Let `F` be a functor of sets on algebras whose points on the resolutions have only constant
families and no higher derived limits, and whose elements over the indices of a reduced algebra
form weakly contractible spaces.  Then pullback to the prestack `A ↦ F((π₀ A)_red)` from one with
a single point over each algebra is fully faithful.  The Ran space is an example.

## Main results

* `DerivedGeometry.RanContractible.isFullyFaithful_underlyingPullback_deRhamOfFunctor`
* `DerivedGeometry.RanContractible.isFullyFaithful_underlyingPullback_toPoint`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open AlgebraicGeometry (IsSeparated LocallyOfFiniteType QuasiCompact GeometricallyConnected)

noncomputable section

namespace DerivedGeometry.RanContractible

open InfinityCat (NFin)

variable {k : Type u} [Field k] [Algebra ℚ k]

attribute [local instance 2000] Functor.hasLimits_moduleCat_succ

/-- **Pullback to the points in reduced quotients of `F` is fully faithful.** -/
theorem isFullyFaithful_underlyingPullback_deRhamOfFunctor (F : CommAlgCat.{u} k ⥤ Type u)
    (hG : HasConstantFamilies (resolutionReduced k ⋙ F))
    (a₀ : Points (resolutionReduced k ⋙ F)) [Nontrivial a₀.1.1]
    (hvanish : ∀ (M : ModuleCat.{u + 1} k) (q : ℕ),
      Subsingleton (Cohomology (resolutionReduced k ⋙ F) M (q + 1)))
    (hcof : ∀ S : (DGAlgebra k) _⦋0⦌, InfinityCat.IsCofinal (ReducedPoints.sliceToIndex S))
    (hM : ∀ (A : CommAlgCat.{u} k) [IsReduced A] (y : (ClassicalPrestack.ofFunctor F).points _⦋0⦌),
      (ClassicalPrestack.ofFunctor F).pointsProjection.app _ y = nerveEquiv.symm A →
        SSet.IsContractible (SSet.Eventual.conePoints
          (ClassicalPrestack.ofFunctor F).pointsProjection
          (InfinityCat.nerveCocone (ReducedPoints.indexForgetCocone A)) y))
    {Z : Prestack k} [IsIso Z.proj] (f : deRhamOfFunctor.obj F ⟶ Z) :
    InfinityCat.IsFullyFaithful (Prestack.underlyingPullback f) := by
  have hq := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨j, hj, hres⟩ := exists_resolutionElements F hcof hM
  refine isFullyFaithful_underlyingPullback_of_restriction hq f j hres ?_
  rw [hj]
  exact fun R hR => isFullyFaithful_restriction_familyAlgebras hq hG a₀ hvanish
    (fun a => exists_invertibleEdge_sectionsAt hq a) R hR

variable [CharZero k] (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
  [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [GeometricallyConnected X.hom]

/-- **D-modules on the point inside those on the Ran space.** -/
theorem isFullyFaithful_underlyingPullback_toPoint
    (hcof : ∀ S : (DGAlgebra k) _⦋0⦌, InfinityCat.IsCofinal (ReducedPoints.sliceToIndex S))
    {η : Prestack.ranSpace X ⟶ Prestack.deRham (Prestack.ranSpace X)}
    (hη : InfinityCat.IsEquivalence (Prestack.underlyingPullback η)) :
    InfinityCat.IsFullyFaithful
      (Prestack.underlyingPullback
        (Prestack.deRhamMap (Prestack.toPoint (Prestack.ranSpace X)))) := by
  obtain ⟨a₀, ha₀⟩ := exists_nontrivial_ranPoint X
  have := Prestack.isIso_proj_deRham_point (k := k)
  have hP : ranPoints X = resolutionReduced k ⋙ finiteSubsets (Prestack.algebraPoints X) := rfl
  have h := isFullyFaithful_underlyingPullback_deRhamOfFunctor
    (finiteSubsets (Prestack.algebraPoints X)) (hasConstantFamilies_ranPoints X) a₀
    (hP ▸ subsingleton_cohomology_ranPoints X) hcof
    (fun A _ y hy => ReducedPoints.isContractible_conePoints_finiteSubsets X A hy)
    (η ≫ Prestack.deRhamMap (Prestack.toPoint (Prestack.ranSpace X)))
  have h' := (congrArg InfinityCat.IsFullyFaithful (Prestack.underlyingPullback_comp η
    (Prestack.deRhamMap (Prestack.toPoint (Prestack.ranSpace X))))).mp h
  have hηqc := hη.1
  have hηqc' := hη.2.1
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := InfinityCat.innerFibration_familiesProj (q := moduleFamilyProj k)
    (g := Prestack.dgPoints.algebra (Prestack.deRham (Prestack.point k)) ▷ NFin.{u + 1})
    (isCoCartesianFibration_moduleFamilyProj k).1
  have : Quasicategory (Prestack.QCoh (Prestack.deRham (Prestack.point k)) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre (InfinityCat.coCartesianSectionsProj (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (Prestack.deRham (Prestack.point k)) ▷ NFin.{u + 1})) _
  exact InfinityCat.isFullyFaithful_of_comp_right hη.isFullyFaithful_mapSpace h'

end DerivedGeometry.RanContractible

end
