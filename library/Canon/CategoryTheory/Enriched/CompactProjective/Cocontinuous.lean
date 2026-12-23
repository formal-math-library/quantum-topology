import Canon.CategoryTheory.Adjunction.UnitCounit

/-!
# Enriched functors that preserve small colimits

The colimits of enriched category theory are the weighted colimits. Among them are the conical ones,
which generalise the colimits of ordinary diagrams, and the copowers `v ⊗ m` of an object `m` by an
object `v` of the base.

## Main definitions

* `ComplementaryLemmas.PreservesWeightedColimits`: the enriched functor preserves all small weighted
  colimits.
-/

universe w u u₁ u₂

open CategoryTheory

namespace ComplementaryLemmas

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- A `V`-functor `G` preserves small colimits if it sends every colimit cocone over a small diagram,
with any weight, to a colimit cocone. -/
def PreservesWeightedColimits {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
    [BraidedCategory V] {M : Type u₁} [EnrichedCategory V M] {N : Type u₂} [EnrichedCategory V N]
    (G : EnrichedFunctor V M N) : Prop :=
  ∀ (D : Type w) [EnrichedCategory V D] (W : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M)
    (c : Enriched.WeightedCocone W F), c.IsColimit → (c.map G).IsColimit

end ComplementaryLemmas
