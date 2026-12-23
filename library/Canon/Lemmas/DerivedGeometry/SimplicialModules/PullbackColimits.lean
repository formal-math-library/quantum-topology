import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestrictColimits
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.InfinityCat.LinearFunctors

/-!
# Pullback of sheaves preserves colimits, over any commutative ring

If modules over simplicial algebras form a coCartesian family whose members have small colimits
preserved by base change, colimits of quasi-coherent sheaves on a prestack are computed at its
points, so pullback along any map of prestacks preserves them (Lurie, *Higher topos theory*,
5.1.2.2).

## Main results

* `DerivedGeometry.Prestack.preservesSmallColimits_qcPullback`
* `DerivedGeometry.Prestack.preservesSmallColimits_qcMonoidalPullback`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- Evaluation of a pulled back family is evaluation at the image. -/
theorem qcPullback_comp_eval (f : X ⟶ Y) (x : (simplicialPointsOf X : SSet.{u + 1}) _⦋0⦌) :
    qcPullback f ≫ coCartesianSectionsEval (simplicialModuleFamilyProj k)
        (simplicialPointsOf.algebra X ▷ NFin.{u + 1}) x =
      coCartesianSectionsEval (simplicialModuleFamilyProj k)
        (simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) ((simplicialPointsMap f).app _ x) := by
  have h : qcPullback f ≫ (QCTensor X).ι ≫ fst _ _ = ((QCTensor Y).ι ≫ fst _ _) ≫
      (MonoidalClosed.pre (simplicialPointsMap f)).app (simplicialModuleFamily k) := by
    rw [reassoc_of% (qcPullback_ι f), whiskerRight_fst, Category.assoc]
  change qcPullback f ≫ lift (SSet.const x) (𝟙 (QCTensor X : SSet.{u + 1})) ≫
      MonoidalClosed.uncurry ((QCTensor X).ι ≫ fst _ _) =
    lift (SSet.const ((simplicialPointsMap f).app _ x)) (𝟙 (QCTensor Y : SSet.{u + 1})) ≫
      MonoidalClosed.uncurry ((QCTensor Y).ι ≫ fst _ _)
  rw [comp_lift_assoc, comp_const,
    Category.comp_id, ← const_comp, ← lift_whiskerRight_assoc, ← MonoidalClosed.uncurry_pre_app]
  rw [← h, MonoidalClosed.uncurry_natural_left (qcPullback f), lift_whiskerLeft_assoc,
    Category.id_comp]

variable (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  (hcol : ∀ (L : SSet.{u + 1}) (_ : ∀ n, Small.{u} (L.obj n)) (A),
    HasColimitsOfShape L
      (fibre (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) A : SSet.{u + 1}))
  (hF : ∀ (L : SSet.{u + 1}) (_ : ∀ n, Small.{u} (L.obj n))
    {A B : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌} (φ : Edge A B),
    ∃ F, IsAssociatedFunctor (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) φ F ∧
      PreservesColimitsOfShape L F)

include hq hcol hF

/-- **Pullback of sheaves preserves small colimits.** -/
theorem preservesSmallColimits_qcPullback (f : X ⟶ Y) :
    PreservesSmallColimits.{u} (fibreMap (qcPullback f) (qcPullback_proj f) (NFin.pt.{u + 1} 1)) := by
  have := @quasicategory_fibre _ _ _
    (isSymmetricMonoidal_qcProj hq X).isCoCartesianFibration.1 (NFin.pt.{u + 1} 1)
  have := @quasicategory_fibre _ _ _
    (isSymmetricMonoidal_qcProj hq Y).isCoCartesianFibration.1 (NFin.pt.{u + 1} 1)
  refine (preservesSmallColimits_iff _).2 fun L hL => ?_
  refine preservesColimitsOfShape_coCartesianSectionsRestrict hq.1 (NFin.pt 1) (hcol L hL)
    (hF L hL) (simplicialPointsMap f) (simplicialPointsMap_algebra f) _ fun x => ?_
  exact (Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (qcPullback_comp_eval f x)))

/-- **Monoidal pullback preserves small colimits on the underlying infinity-categories.** -/
theorem preservesSmallColimits_qcMonoidalPullback (f : X ⟶ Y) :
    PreservesSmallColimits.{u} (fibreMap (qcMonoidalPullback f) (qcMonoidalPullback_proj f)
      (NDelta.corolla.{u + 1} 1)) := by
  have hX := isSymmetricMonoidal_qcProj hq X
  have hY := isSymmetricMonoidal_qcProj hq Y
  have := (isDeltaMonoidal_associativeMonoidal (qcProj X)).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal (qcProj Y)).isCoCartesianFibration.1
  have := isIso_associativeUnderlying (qcProj X)
  have := isIso_associativeUnderlying (qcProj Y)
  have key : fibreMap (qcMonoidalPullback f) (qcMonoidalPullback_proj f)
      (NDelta.corolla.{u + 1} 1) ≫ associativeUnderlying (qcProj X) =
      associativeUnderlying (qcProj Y) ≫
        fibreMap (qcPullback f) (qcPullback_proj f) (NFin.pt.{u + 1} 1) := by
    refine (cancel_mono (underlying (qcProj X)).ι).1 ?_
    simp only [associativeUnderlying, fibreMap, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc]
    rw [qcMonoidalPullback, pullback.lift_fst]
  rw [← Category.comp_id (fibreMap _ _ _), ← IsIso.hom_inv_id (associativeUnderlying (qcProj X)),
    ← Category.assoc, key, Category.assoc]
  exact PresentableObj.preservesSmallColimits_comp
    (isEquivalence_of_isIso (associativeUnderlying (qcProj Y))).preservesSmallColimits
    (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_qcPullback hq hcol hF f)
      (isEquivalence_of_isIso (inv (associativeUnderlying (qcProj X)))).preservesSmallColimits)

end DerivedGeometry.Prestack
