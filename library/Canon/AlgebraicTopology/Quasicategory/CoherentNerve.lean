/-
Homotopy coherent nerves that are quasi-categories.
-/
import Canon.Models.CoherentNerve.KanNerve
import Canon.AlgebraicTopology.SimplicialCategory.CoherentDiagram

/-!
# The homotopy coherent nerve of a fibrant simplicial category

By the theorem of Cordier and Porter the coherent nerve of a simplicial category whose hom
complexes are Kan complexes has fillers for all inner horns. Applied to the simplicial category
of Kan complexes it gives the ∞-category of spaces.

## Main results

* `SSet.simplicialNerve_isQuasicategory`: the theorem.
* `SSet.kanComplexNerve_isQuasicategory`, `SSet.quasicategory_infinityCategoryOfSpaces`: the two
  names of the nerve of the category of Kan complexes name a quasi-category.
-/

open CategoryTheory

universe v u

namespace SSet

/-- If all hom complexes of a simplicial category are Kan complexes, every inner horn of its
coherent nerve has a filler. -/
theorem simplicialNerve_isQuasicategory (C : Type u) [Category.{v} C] [SimplicialCategory C]
    (hC : ∀ X Y : C, KanComplex (SimplicialCategory.sHom X Y)) :
    (SimplicialNerve C).Quasicategory := by
  exact Canon.Models.CoherentNerve.cordierPorter C hC

/-- The coherent nerve of the category of Kan complexes is a quasi-category. -/
theorem kanComplexNerve_isQuasicategory : kanComplexNerve.{u}.Quasicategory := by
  exact quasicategory_kanComplexNerve

/-- The ∞-category of spaces is a quasi-category. -/
theorem quasicategory_infinityCategoryOfSpaces : infinityCategoryOfSpaces.{u}.Quasicategory := by
  exact quasicategory_kanComplexNerve

end SSet
