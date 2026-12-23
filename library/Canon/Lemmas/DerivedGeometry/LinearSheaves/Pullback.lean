import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.LinearSheaves.Action
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.CatColimits.InvertingMaps
import Canon.Lemmas.InfinityCat.FunctorModule.LinearMaps

/-!
# Pullback of sheaves under the sheaves on the point

Simplices of maps of prestacks act on tuples of sheaves by symmetric monoidal functors, compatible
with pullback from the point, and strictly compatible with composition.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.

## Main definitions and results

* `DerivedGeometry.LinearSheaves.pullbackTuples`: the action as simplices of functors.
* `DerivedGeometry.LinearSheaves.pullbackTuples_homEquiv'`: a map acts by pullback along it.
* `DerivedGeometry.LinearSheaves.range_pullbackTuples_le`: the functors are symmetric monoidal and
  under the sheaves on the point.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry DerivedGeometry.Prestack
open SimplicialCategory (sHom sHomComp homEquiv')

namespace DerivedGeometry.LinearSheaves

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A map of prestacks acts on sheaves by pullback along it. -/
theorem pullbackAction_homEquiv' {X Y : Prestack k} (f : X ⟶ Y) {m : SimplexCategoryᵒᵖ}
    (g : op ⦋0⦌ ⟶ m) (s : (QCohTensor Y : SSet.{u + 1}).obj m) :
    (pullbackAction X Y).app m (s, (sHom X Y).map g (homEquiv' X Y f)) = (pullback f).app m s := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  apply Functor.HomObj.ext
  funext m' g'
  ext y
  refine Eq.trans (b := (s.1.1.app m' g') ((dgPointsMap f).app m' y)) rfl ?_
  exact (pre_app_app (dgPointsMap f) s.1.1 g' y).symm

/-- The action carries the pullbacks of sheaves on the point to their pullbacks. -/
theorem pullbackAction_point {X Y : Prestack k} {m : SimplexCategoryᵒᵖ} (σ : (sHom X Y).obj m)
    (s : (QCohTensor (point k) : SSet.{u + 1}).obj m) :
    (pullbackAction X Y).app m ((pullback (toPoint Y)).app m s, σ) =
      (pullback (toPoint X)).app m s := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  apply Functor.HomObj.ext
  funext m' g'
  ext y
  refine Eq.trans ?_ (pre_app_app (dgPointsMap (toPoint X)) s.1.1 g' y).symm
  refine Eq.trans (pre_app_app (dgPointsMap (toPoint Y)) s.1.1 g' _) ?_
  refine congrArg (s.1.1.app m' g') (Subtype.ext (Prod.ext ?_ rfl))
  exact ConcreteCategory.congr_hom (σ.2 m' g') y.1.1

/-- Pullback of sheaves on the point along a composite with the map to the point. -/
theorem pullback_toPoint_comp {X Y : Prestack k} (f : X ⟶ Y) :
    pullback (toPoint Y) ≫ pullback f = pullback (toPoint X) := by
  ext m s
  have h := pullbackAction_homEquiv' f (SimplexCategory.isTerminalZero.from _).op
    ((pullback (toPoint Y)).app m s)
  exact h.symm.trans (pullbackAction_point _ s)

/-- The action on tuples of sheaves as a map to the simplices of functors. -/
noncomputable def pullbackTuples (X Y : Prestack k) :
    sHom X Y ⟶ sHom (QCohTensor Y : SSet.{u + 1}) (QCohTensor X : SSet.{u + 1}) :=
  MonoidalClosed.curry (pullbackAction X Y)

/-- A map of prestacks goes to pullback along it. -/
theorem pullbackTuples_homEquiv' {X Y : Prestack k} (f : X ⟶ Y) :
    (pullbackTuples X Y).app _ (homEquiv' X Y f) = homEquiv' _ _ (pullback f) := by
  apply Functor.HomObj.ext
  funext m g
  ext s
  exact pullbackAction_homEquiv' f g s

/-- The action of a composite is the composite of the actions. -/
theorem pullbackTuples_comp {X Y Z : Prestack k} {d : SimplexCategoryᵒᵖ} (a : (sHom X Y).obj d)
    (b : (sHom Y Z).obj d) :
    (pullbackTuples X Z).app d ((sHomComp X Y Z).app d (a, b)) =
      (sHomComp (QCohTensor Z : SSet.{u + 1}) (QCohTensor Y : SSet.{u + 1})
        (QCohTensor X : SSet.{u + 1})).app d
        ((pullbackTuples Y Z).app d b, (pullbackTuples X Y).app d a) :=
  rfl

/-- **Simplices of maps of prestacks act by symmetric monoidal functors under the sheaves on the
point.** -/
theorem range_pullbackTuples_le (X Y : Prestack k) :
    Subcomplex.range (pullbackTuples X Y) ≤ functorModule.linearMaps (qcohProj Y) (qcohProj X)
      (pullback (toPoint Y)) (pullback (toPoint X)) := by
  rintro d _ ⟨σ, rfl⟩
  refine ⟨fun m g => rfl, fun m g => ?_, fun v => ?_⟩
  · ext s
    exact pullbackAction_point _ s
  · have := quasicategory_dgAlgebra k
    obtain ⟨f, hf⟩ := (homEquiv' X Y).surjective ((sHom X Y).map v.op σ)
    rw [← NatTrans.naturality_apply, ← hf, pullbackTuples_homEquiv', Equiv.symm_apply_apply]
    exact isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f

end DerivedGeometry.LinearSheaves
