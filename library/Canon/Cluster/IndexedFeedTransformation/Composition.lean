/-
The composite of two transformations between indexed feeds.
-/
import Canon.Cluster.IndexedFeedTransformation

/-!
# Composition of transformations between indexed feeds

Transformations that meet at a feed are composed by putting their steps end to end.

## Main definitions

* `Cluster.IndexedFeed.Transformation.comp c₁ c₂`: the composite `c₂ ∘ c₁`.
-/

universe u

namespace Cluster

/-- For a feed cluster transformation `c₁` from `f` to `g` and one `c₂` from `g` to `h`, their
composite `c₂ ∘ c₁` from `f` to `h`: the steps of `c₁`, in their order, and then those of `c₂`.

See more: fock-goncharov-quantum-dilogarithm p.12
See more: fock-goncharov-quantum-dilogarithm p.35 -/
def IndexedFeed.Transformation.comp {f g h : IndexedFeed.{u}}
    (c₁ : IndexedFeed.Transformation f g) (c₂ : IndexedFeed.Transformation g h) :
    IndexedFeed.Transformation f h :=
  Quiver.Path.comp c₁ c₂

end Cluster
