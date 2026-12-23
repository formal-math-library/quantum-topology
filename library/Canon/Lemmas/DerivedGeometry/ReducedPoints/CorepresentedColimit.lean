import Canon.Lemmas.AlgebraicGeometry.SubalgebraPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.FibreProductPoints
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Prestacks corepresented by algebras of finite type on reduced algebras

Let a prestack have a strongly initial point over a reduced algebra `R` of finite type over a
noetherian ring.  Its points over reduced algebras are then the maps out of `R`, so they take the
subalgebras of finite type of a reduced algebra to a colimit.

## Main results

* `ReducedPoints.isWeakEquivalence_start_of_isStronglyInitial`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  AlgebraicGeometry InfinityCat DerivedGeometry

noncomputable section

namespace ReducedPoints

variable {k : Type u} [CommRing k]

/-- The spectrum of an algebra of finite type over a noetherian ring is locally of finite
presentation. -/
theorem locallyOfFinitePresentation_algSpec [IsNoetherianRing k]
    (R : (reducedFiniteType k).FullSubcategory) :
    LocallyOfFinitePresentation ((algSpec (CommRingCat.of k)).obj (op R.obj)).hom := by
  have : LocallyOfFiniteType ((algSpec (CommRingCat.of k)).obj (op R.obj)).hom := by
    change LocallyOfFiniteType (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap k R.obj)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 R.property.1
  infer_instance

/-- **The points over reduced algebras of a prestack corepresented by an algebra of finite type
take the subalgebras of finite type to a colimit.** -/
theorem isWeakEquivalence_start_of_isStronglyInitial [IsNoetherianRing k] {X : Prestack k}
    (R : (reducedFiniteType k).FullSubcategory) (x : redPoints X _⦋0⦌)
    (hx : InfinityCat.IsStronglyInitial ((Prestack.restrictedPoints.point _ _).app _ x))
    (hv : (redBase X).app _ x = ComposableArrows.mk₀ ((finiteTypeToRed k).obj R))
    (A : CommAlgCat.{u} k) [IsReduced A] :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (redBase X)
      (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)) SSet.ι₀) := by
  let R' : RedAlg k := (finiteTypeToRed k).obj R
  obtain ⟨e, -, he, -⟩ :=
    exists_isEquivalenceOver_of_isStronglyInitial (P := reducedAlgebras k) R' x hx hv
  have : LocallyOfFinitePresentation ((algSpec (CommRingCat.of k)).obj (op R'.obj)).hom :=
    locallyOfFinitePresentation_algSpec R
  have hq := leftFibrations_nerveMap_π_small (specPointsFunctor R')
  have : SSet.Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point
  have : SSet.InnerFibration (redBase X) :=
    SSet.leftFibrations.innerFibration (leftFibrations_redBase _)
  have : SSet.InnerFibration (nerveMap (CategoryOfElements.π (specPointsFunctor R'))) :=
    SSet.leftFibrations.innerFibration hq
  refine SSet.Eventual.isWeakEquivalence_start_of_fibrewise (leftFibrations_redBase _) hq e he.1
    (fun b => (he.isEquivalence_baseChange (IsPullback.of_hasPullback _ _)
      (IsPullback.of_hasPullback _ _) (SSet.pullbackFibreMap_fst e he.1 _)
      (SSet.pullbackFibreMap_snd e he.1 _)).isWeakEquivalence) ?_
  exact isWeakEquivalence_start_elements A _
    (fun g => Scheme.exists_subalgebra_point g)
    (fun S a b h => Scheme.exists_subalgebra_point_eq a b h)

end ReducedPoints

end
