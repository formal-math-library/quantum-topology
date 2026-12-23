import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SmoothLevels
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelDescent

/-!
# Adding a point shifts the injective maps

Adding a point takes injective maps of nonempty finite sets to injective maps, and the old and
new points are injective maps.  So sections descend along the injective levels of a point as they
descend along all of its levels.

## Main results

* `DerivedGeometry.tuplePower.hasPointShift_injective`.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.tuplePower

/-- The injective maps shift by adding a point. -/
theorem hasPointShift_injective :
    HasPointShift (wideSubcategoryInclusion injectiveMaps.{u}) := by
  refine ⟨{ obj := fun i => ⟨addPointSmall.obj i.obj⟩
            map := fun g => ⟨addPointSmall.map g.hom, Option.map_injective g.property⟩
            map_id := fun i => WideSubcategory.hom_ext _ (addPointSmall.map_id _)
            map_comp := fun g g' =>
              WideSubcategory.hom_ext _ (addPointSmall.map_comp g.hom g'.hom) },
    { app := fun i => ⟨oldPoints.app i.obj, fun _ _ h => Option.some_injective _ h⟩
      naturality := fun _ _ g => WideSubcategory.hom_ext _ (oldPoints.naturality g.hom) },
    ⟨singleton⟩,
    { app := fun i => ⟨newPoint.app i.obj, fun _ _ _ => Subsingleton.elim (α := PUnit.{1}) _ _⟩
      naturality := fun _ _ g => WideSubcategory.hom_ext _ (newPoint.naturality g.hom) },
    fun _ a => a, fun _ a => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  cases a <;> rfl

end DerivedGeometry.tuplePower

end
