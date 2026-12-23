import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.HasColimits

/-!
# The points of a colimit of locally ringed spaces

## Main results

* `ComplementaryLemmas.GeometricSpace.isColimitPoints`: the points of a colimit of locally ringed spaces
  form the colimit of the points.
* `ComplementaryLemmas.GeometricSpace.isOpen_colimit_iff`: the topology is the one of the colimit.
-/

universe w v₁ u₁

open CategoryTheory Limits TopologicalSpace
open AlgebraicGeometry (LocallyRingedSpace SheafedSpace)

noncomputable section

namespace ComplementaryLemmas.GeometricSpace

variable {J : Type u₁} [Category.{v₁} J] [EssentiallySmall.{w} J]

instance : HasColimitsOfShape J LocallyRingedSpace.{w} :=
  hasColimitsOfShape_of_essentiallySmall _ _

instance : PreservesColimitsOfShape J LocallyRingedSpace.forgetToTop.{w} :=
  have : PreservesColimits LocallyRingedSpace.forgetToTop.{w} :=
    inferInstanceAs
      (PreservesColimits (LocallyRingedSpace.forgetToSheafedSpace ⋙ SheafedSpace.forget _))
  preservesColimitsOfShape_of_equiv (equivSmallModel.{w} J).symm _

variable (F : J ⥤ LocallyRingedSpace.{w})

/-- The points of a colimit of locally ringed spaces form the colimit of the points. -/
def isColimitPoints : IsColimit ((LocallyRingedSpace.forgetToTop ⋙ forget TopCat).mapCocone
    (colimit.cocone F)) :=
  isColimitOfPreserves _ (colimit.isColimit F)

variable {F}

/-- A set of points of a colimit of locally ringed spaces is open if its preimages are open. -/
theorem isOpen_colimit_iff (S : Set (colimit F).toTopCat) :
    IsOpen S ↔ ∀ j, IsOpen ((colimit.ι F j).base ⁻¹' S) :=
  TopCat.isOpen_iff_of_isColimit _
    (isColimitOfPreserves LocallyRingedSpace.forgetToTop (colimit.isColimit F)) S

theorem exists_ι_eq (P : (colimit F).toTopCat) : ∃ j p, (colimit.ι F j).base p = P :=
  Types.jointly_surjective_of_isColimit (isColimitPoints F) P

end ComplementaryLemmas.GeometricSpace
