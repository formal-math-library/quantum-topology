import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# The underlying infinity-category is a quasicategory

The underlying infinity-category of a symmetric monoidal infinity-category is its fibre over `⟨1⟩`,
a fibre of an inner fibration.

## Main results

* `InfinityCat.Rectification.quasicategory_underlying`
-/

universe u

open SSet

namespace InfinityCat.Rectification

/-- The underlying infinity-category is a quasicategory. -/
theorem quasicategory_underlying {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q) :
    Quasicategory (underlying q : SSet.{u}) := by
  have := hq.isCoCartesianFibration.1
  exact quasicategory_fibre q _

end InfinityCat.Rectification
