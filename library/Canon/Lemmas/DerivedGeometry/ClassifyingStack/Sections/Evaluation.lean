import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Underlying
import Canon.Lemmas.DerivedGeometry.DG.ModuleSections

/-!
# The values of complexes of representations as sections

As an object of the sections, a complex of representations has at every trivial torsor the value
of the family of the torsors there.

## Main results

* `DerivedGeometry.ComoduleTuple.toSectionsUnderlying_ι`;
* `DerivedGeometry.ComoduleTuple.toSectionsUnderlying_eval`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.ComoduleTuple

open TrivialTorsors

variable (k : Type u) [Field k] [CharZero k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- As sections, complexes are the sections of tuples with one position. -/
@[reassoc]
theorem toSectionsUnderlying_ι :
    toSectionsUnderlying k H ≫ (underlying (sectionsProj k H)).ι =
      nerveMap (Functor.Fiber.fiberInclusion : Point k H ⥤ ComoduleTuple k H) ≫ toSections k H := by
  rw [toSectionsUnderlying, Category.assoc, fibreMap, Subcomplex.lift_ι]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ toSections k H)
    (Subcomplex.lift_ι _ (range_nerveMap_fiberInclusion_le k H)))

/-- The value of a complex at a trivial torsor is the family of the torsors there. -/
theorem toSectionsUnderlying_eval (a : (nerve (TrivialTorsors k H)) _⦋0⦌) :
    toSectionsUnderlying k H ≫ moduleSectionsEval (resolutionsMap k H) a ≫
        (underlying (modProj ((resolutionsMap k H).app _ a))).ι ≫
          (Mod ((resolutionsMap k H).app _ a)).ι =
      nerveMap (Functor.Fiber.fiberInclusion : Point k H ⥤ ComoduleTuple k H) ≫
        lift (SSet.const a) (𝟙 _) ≫ torsorFamily k H := by
  rw [moduleSectionsEval_ι, toSectionsUnderlying_ι_assoc, coCartesianSectionsEval,
    comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left, uncurry_toSections]

end DerivedGeometry.ComoduleTuple
