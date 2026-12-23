import Canon.DerivedGeometry.ClassicalAmong.Extension
import Canon.DerivedGeometry.ClassicalDeRham
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Maps out of left Kan extensions from ordinary algebras

The points of a prestack in groupoids on ordinary algebras map to its left Kan extension by a left
anodyne map, naturally.  So maps of extensions compose as the morphisms do, and isomorphic morphisms
have homotopic maps.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.toPrestackUnit`: the points in the extension.

## Main results

* `DerivedGeometry.ClassicalPrestack.isLocalAlong_toPrestackUnit`: the universal property.
* `DerivedGeometry.ClassicalPrestack.toPrestackMap_comp`: composites.
* `DerivedGeometry.ClassicalPrestack.areNaturallyEquivalentOver_toPrestackMap`: isomorphic
  morphisms.
-/

universe u

open CategoryTheory SSet InfinityCat

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (Y : ClassicalPrestack k) {W V : ClassicalPrestack k}

/-- The points of `Y` as points of its left Kan extension. -/
def toPrestackUnit : Y.animatedPoints ⟶ Y.toPrestack.obj :=
  Over.homMk (leftFactorization.i.app (Arrow.mk Y.animatedPoints.hom))
    (leftFactorization.fac_app (f := Arrow.mk Y.animatedPoints.hom))

/-- **Maps out of the extension** to a prestack are maps out of the points. -/
theorem isLocalAlong_toPrestackUnit {U : Over (animatedAlgebras k)} (hU : leftFibrations U.hom) :
    IsLocalAlong Y.toPrestackUnit U :=
  isLocalAlong_of_leftAnodyne Y.toPrestackUnit
    (leftFactorization.hi (Arrow.mk Y.animatedPoints.hom)) hU

/-- Maps from the points of `Y` to a prestack extend to the left Kan extension of `Y`. -/
theorem exists_toPrestackUnit_comp_eq {U : Prestack k} (f : Y.animatedPoints ⟶ U.obj) :
    ∃ g : Y.toPrestack ⟶ U, Y.toPrestackUnit ≫ g.hom = f := by
  have sq : CommSq f.left Y.toPrestackUnit.left U.obj.hom Y.toPrestack.obj.hom :=
    ⟨(Over.w f).trans (Over.w Y.toPrestackUnit).symm⟩
  have : HasLiftingProperty Y.toPrestackUnit.left U.obj.hom :=
    leftFactorization.hi (Arrow.mk Y.animatedPoints.hom) _ U.property
  exact ⟨ObjectProperty.homMk (Over.homMk sq.lift sq.fac_right),
    Over.OverMorphism.ext sq.fac_left⟩

variable {Y}

/-- The points in the extension are natural. -/
theorem toPrestackUnit_naturality (F : Y.toBasedCategory ⥤ᵇ W.toBasedCategory) :
    Y.toPrestackUnit ≫ (toPrestackMap F).hom = animatedPointsMap F ≫ W.toPrestackUnit :=
  Over.OverMorphism.ext (leftFactorization.i.naturality
    (Arrow.homMk (animatedPointsMap F).left (𝟙 _) : Arrow.mk Y.animatedPoints.hom ⟶
      Arrow.mk W.animatedPoints.hom)).symm

/-- The map of the identity is the identity. -/
theorem toPrestackMap_id : toPrestackMap (𝟙 Y.toBasedCategory) = 𝟙 Y.toPrestack :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (leftFactorization.Z.map_id _))

/-- The map of a composite is the composite of the maps. -/
theorem toPrestackMap_comp (F : Y.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (G : W.toBasedCategory ⥤ᵇ V.toBasedCategory) :
    toPrestackMap (F.comp G) = toPrestackMap F ≫ toPrestackMap G := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  change leftFactorization.Z.map _ = leftFactorization.Z.map _ ≫ leftFactorization.Z.map _
  rw [← Functor.map_comp]
  exact congrArg leftFactorization.Z.map (Arrow.hom_ext _ _ rfl (Category.comp_id _).symm)

/-- **Isomorphic morphisms** have homotopic maps. -/
theorem areNaturallyEquivalentOver_toPrestackMap {F G : Y.toBasedCategory ⥤ᵇ W.toBasedCategory}
    (α : F ⟶ G) : AreNaturallyEquivalentOver W.toPrestack.proj
      (Prestack.Hom.points (toPrestackMap F)) (Prestack.Hom.points (toPrestackMap G)) := by
  have := animatedAlgebras.quasicategory k
  refine (Y.isLocalAlong_toPrestackUnit W.toPrestack.property).areNaturallyEquivalentOver
    W.toPrestack.property ?_
  rw [toPrestackUnit_naturality, toPrestackUnit_naturality]
  refine areNaturallyEquivalentOver_of_overHomotopy (T := Y.animatedPoints)
    (Q := W.toPrestack.obj) W.toPrestack.property
    (nerveHomotopy α.toNatTrans ≫ W.toPrestackUnit.left) (ι₀_nerveHomotopy_assoc _ _)
    (ι₁_nerveHomotopy_assoc _ _) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w W.toPrestackUnit)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (nerveHomotopy_pointsProjection α)).trans (Category.assoc _ _ _))

end DerivedGeometry.ClassicalPrestack

end
