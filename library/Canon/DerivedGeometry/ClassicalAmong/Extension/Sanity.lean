import Canon.DerivedGeometry.ClassicalAmong.Extension
import Canon.DerivedGeometry.ClassicalAmong.Extension.Basic.Sanity

/-!
# Tests of maps of left Kan extensions

The map of left Kan extensions is the given morphism on points over ordinary algebras, and it is
functorial.
-/

namespace DerivedGeometry.ClassicalExtensionSanity

open CategoryTheory ClassicalPrestack

variable {k : Type*} [CommRing k] {Y W V : ClassicalPrestack k}

/-- The map of extensions is the given one on the points of `Y`. -/
theorem unit_naturality (f : Y.toBasedCategory ⥤ᵇ W.toBasedCategory) :
    unit Y ≫ (toPrestackMap f).hom = animatedPointsMap f ≫ unit W :=
  Over.OverMorphism.ext (leftFactorization.i.naturality
    (Arrow.homMk (animatedPointsMap f).left (𝟙 _) : Arrow.mk Y.animatedPoints.hom ⟶
      Arrow.mk W.animatedPoints.hom)).symm

/-- The extension is functorial. -/
theorem toPrestackMap_id : toPrestackMap (𝟙 Y.toBasedCategory) = 𝟙 Y.toPrestack :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (leftFactorization.Z.map_id _))

theorem toPrestackMap_comp (f : Y.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (g : W.toBasedCategory ⥤ᵇ V.toBasedCategory) :
    toPrestackMap (f.comp g) = toPrestackMap f ≫ toPrestackMap g := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  change leftFactorization.Z.map _ = leftFactorization.Z.map _ ≫ leftFactorization.Z.map _
  rw [← Functor.map_comp]
  exact congrArg leftFactorization.Z.map (Arrow.hom_ext _ _ rfl (Category.comp_id _).symm)

end DerivedGeometry.ClassicalExtensionSanity
