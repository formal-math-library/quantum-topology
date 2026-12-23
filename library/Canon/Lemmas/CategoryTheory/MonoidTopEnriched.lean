import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Algebra.Monoid

/-!
# A topological monoid as a one-object topological category

A topological monoid `M` is a category enriched in topological spaces with one object whose
space of endomorphisms is `M`; the composite "first `g`, then `f`" is the product `f * g`.
-/

universe v

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- The type of objects of the one-object topological category of `M`: a single object
`star`. -/
inductive TopSingleObj (M : Type v) : Type
  | star

/-- The one-object category enriched in topological spaces of a topological monoid `M`: the
space of endomorphisms of the object is `M`, the identity is `1`, and the composite "first
`g`, then `f`" is the product `f * g`. -/
instance TopSingleObj.enrichedCategory (M : Type v) [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] : EnrichedCategory TopCat.{v} (TopSingleObj M) where
  Hom _ _ := TopCat.of M
  id _ := TopCat.ofHom ⟨fun _ => (1 : M), continuous_const⟩
  comp _ _ _ := TopCat.ofHom ⟨fun p => (p.2 * p.1 : M), by fun_prop⟩
  id_comp _ _ := by
    ext (m : M)
    exact mul_one m
  comp_id _ _ := by
    ext (m : M)
    exact one_mul m
  assoc _ _ _ _ := by
    ext ⟨(a : M), (b : M), (c : M)⟩
    exact (mul_assoc c b a).symm

end CategoryTheory
