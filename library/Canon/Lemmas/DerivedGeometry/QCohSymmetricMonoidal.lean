import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# The pointwise symmetric monoidal structure on quasi-coherent sheaves

When modules form a coCartesian family of symmetric monoidal infinity-categories over dg algebras,
quasi-coherent sheaves on a prestack form a symmetric monoidal infinity-category, and evaluation
at a dg point and pullback along a map of prestacks are symmetric monoidal functors (Gaitsgory
and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.2).

## Main results

* `DerivedGeometry.Prestack.isSymmetricMonoidal_qcohProj`
* `DerivedGeometry.Prestack.isSymMonFunctor_evaluation`
* `DerivedGeometry.Prestack.isSymMonFunctor_pullback`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

include hq

/-- Quasi-coherent sheaves form a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_qcohProj (Y : Prestack k) : IsSymmetricMonoidal (qcohProj Y) :=
  hq.isSymmetricMonoidal_sections (dgPoints.algebra Y)

/-- Evaluation at a dg point is a symmetric monoidal functor. -/
theorem isSymMonFunctor_evaluation (Y : Prestack k)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    IsSymMonFunctor (qcohProj Y) (modProj _) (evaluation Y y) := by
  have := quasicategory_tensor_NFin (DGAlgebra k)
  refine ⟨evaluation_proj Y y, fun e he => ?_⟩
  refine IsCoCartesianEdge.of_isPullback (isPullback_mod ((dgPoints.algebra Y).app _ y)) ?_
  have h := (hq.1.isCoCartesianEdge_familiesProj_iff (g := dgPoints.algebra Y ▷ _) e).1 he y
  refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr h
  exact congrArg (fun z => (familiesMap (moduleFamilyProj k) _).app _ (z, e))
    (const_app_one (A := (QCohTensor Y : SSet.{u + 1})) y e)

/-- Pullback along a map of prestacks is a symmetric monoidal functor. -/
theorem isSymMonFunctor_pullback {X Y : Prestack k} (f : X ⟶ Y) :
    IsSymMonFunctor (qcohProj Y) (qcohProj X) (pullback f) := by
  refine ⟨pullback_proj f, fun e he => ?_⟩
  have h := (hq.isSymMonFunctor_restrict (dgPoints.algebra Y) (dgPointsMap f)).2 e he
  have key : ∀ (g : (dgPoints X : SSet.{u + 1}) ⊗ NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1})
      (he' : dgPointsMap f ▷ _ ≫ dgPoints.algebra Y ▷ _ = g) (x),
      IsCoCartesianEdge (coCartesianSectionsProj (moduleFamilyProj k) _) x →
        IsCoCartesianEdge (coCartesianSectionsProj (moduleFamilyProj k) g)
          ((Subcomplex.homOfLE
            (le_of_eq (congrArg (coCartesianSections (moduleFamilyProj k)) he'))).app _ x) := by
    rintro g rfl x hx
    exact hx
  exact key _ (by rw [← comp_whiskerRight, dgPointsMap_algebra]) _ h

end DerivedGeometry.Prestack
