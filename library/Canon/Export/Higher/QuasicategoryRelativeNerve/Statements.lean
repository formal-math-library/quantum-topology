import Canon.Export.Higher.RelativeNerve
import Canon.InfinityCat.CoCartesian
import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# The relative nerve of a diagram of quasicategories
-/

universe u

open CategoryTheory

namespace Export

/-- The relative nerve of a diagram of quasicategories over a small category `I` is a
quasicategory; its projection to the nerve of `I` is a coCartesian fibration, and that nerve is
a quasicategory.

Catalogue: qt-thm-w-export-quasicategory-relativenerve -/
theorem quasicategory_relativeNerve {I : Type u} [SmallCategory I] (F : I ⥤ SSet.{u})
    (hF : ∀ i, SSet.Quasicategory (F.obj i)) :
    SSet.Quasicategory (relativeNerve F) ∧
      InfinityCat.IsCoCartesianFibration (relativeNerve.proj F) ∧
        SSet.Quasicategory (nerve I) :=
  sorry

end Export
