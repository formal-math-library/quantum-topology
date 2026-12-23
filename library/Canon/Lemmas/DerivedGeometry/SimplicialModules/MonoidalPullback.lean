import Canon.DerivedGeometry.SimplicialMonoidalPullback
import Canon.InfinityCat.SymmetricMonoidalFunctor
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PathReplacementPullback
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCohMonoidal

/-!
# Pullback of sheaves as a monoidal functor, over any commutative ring

Pullback of quasi-coherent sheaves is restriction of coCartesian sections along the maps of
simplicial points, so it is strictly functorial.  When modules over simplicial algebras form a
coCartesian family of symmetric monoidal infinity-categories it is symmetric monoidal, and so
monoidal after restriction along the cut functor.

## Main results

* `DerivedGeometry.Prestack.qcMonoidalPullback_comp`
* `DerivedGeometry.Prestack.isSymMonFunctor_qcPullback`
* `DerivedGeometry.Prestack.isSymmetricMonoidalFunctor_qcPullback`
* `DerivedGeometry.Prestack.isMonoidalFunctor_qcMonoidalPullback`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y Z : Prestack k}

/-- Pullback, followed by the inclusion into families of modules, is restriction. -/
theorem qcPullback_ι (f : X ⟶ Y) :
    qcPullback f ≫ (QCTensor X).ι =
      (QCTensor Y).ι ≫ (MonoidalClosed.pre (simplicialPointsMap f)).app
        (simplicialModuleFamily k) ▷ _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  rfl

/-- Pullback along a composite is the composite of the pullbacks, over any commutative ring. -/
theorem qcPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    qcPullback (f ≫ g) = qcPullback g ≫ qcPullback f := by
  rw [← cancel_mono (QCTensor X).ι, Category.assoc, qcPullback_ι, qcPullback_ι,
    reassoc_of% (qcPullback_ι g), simplicialPointsMap_comp, MonoidalClosed.pre_map,
    NatTrans.comp_app, comp_whiskerRight]

/-- Monoidal pullback along a composite is the composite, over any commutative ring. -/
theorem qcMonoidalPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    qcMonoidalPullback (f ≫ g) = qcMonoidalPullback g ≫ qcMonoidalPullback f := by
  refine pullback.hom_ext ?_ ?_
  · rw [qcMonoidalPullback, pullback.lift_fst, qcPullback_comp, Category.assoc,
      qcMonoidalPullback, qcMonoidalPullback, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.assoc]
  · rw [qcMonoidalPullback, pullback.lift_snd, Category.assoc, qcMonoidalPullback,
      qcMonoidalPullback, pullback.lift_snd, pullback.lift_snd]

variable (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))

include hq

/-- Pullback of sheaves along a map of prestacks is a symmetric monoidal functor. -/
theorem isSymMonFunctor_qcPullback (f : X ⟶ Y) :
    IsSymMonFunctor (qcProj Y) (qcProj X) (qcPullback f) := by
  refine ⟨qcPullback_proj f, fun e he => ?_⟩
  have h := (hq.isSymMonFunctor_restrict (simplicialPointsOf.algebra Y)
    (simplicialPointsMap f)).2 e he
  have key : ∀ (g : (simplicialPointsOf X : SSet.{u + 1}) ⊗ NFin.{u + 1} ⟶
        (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1})
      (he' : simplicialPointsMap f ▷ _ ≫ simplicialPointsOf.algebra Y ▷ _ = g) (x),
      IsCoCartesianEdge (coCartesianSectionsProj (simplicialModuleFamilyProj k) _) x →
        IsCoCartesianEdge (coCartesianSectionsProj (simplicialModuleFamilyProj k) g)
          ((Subcomplex.homOfLE (le_of_eq (congrArg
            (coCartesianSections (simplicialModuleFamilyProj k)) he'))).app _ x) := by
    rintro g rfl x hx
    exact hx
  exact key _ (by rw [← comp_whiskerRight, simplicialPointsMap_algebra]) _ h

/-- Pullback of sheaves, as a functor of the bundled symmetric monoidal infinity-categories. -/
theorem isSymmetricMonoidalFunctor_qcPullback (f : X ⟶ Y) :
    SymmetricMonoidalInfinityCategory.IsSymmetricMonoidalFunctor (qcMonoidal hq Y)
      (qcMonoidal hq X) (qcPullback f) :=
  isSymMonFunctor_qcPullback hq f

/-- Monoidal pullback of sheaves is a monoidal functor. -/
theorem isMonoidalFunctor_qcMonoidalPullback (f : X ⟶ Y) :
    IsMonoidalFunctor (associativeMonoidal (qcProj Y)) (associativeMonoidal (qcProj X))
      (qcMonoidalPullback f) := by
  have hY := isSymmetricMonoidal_qcProj hq Y
  have hX := isSymmetricMonoidal_qcProj hq X
  have := hX.isCoCartesianFibration.1
  refine ⟨qcMonoidalPullback_proj f, fun e he => ?_⟩
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
  have h := (isSymMonFunctor_qcPullback hq f).2 _
    ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
      hY.isCoCartesianFibration
      (IsPullback.of_hasPullback (qcProj Y) (NDelta.cut 1)) e).2 he)
  exact (congrArg
    (fun φ : associativeMonoidalTotal (qcProj Y) ⟶ (QCTensor X : SSet.{u + 1}) =>
    IsCoCartesianEdge (qcProj X) (φ.app _ e)) (pullback.lift_fst _ _ _)).mpr h

end DerivedGeometry.Prestack
