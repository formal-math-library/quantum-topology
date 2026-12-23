import Canon.InfinityCat.EquivalentOver

/-!
# Associated functors along the two sides of a square

For a coCartesian fibration the functor associated to a composite edge is the composite of the
associated functors, so two pairs of composable edges with one composite give naturally
equivalent composites of functors between fibres.  The predicate here says this of two given
pairs of edges.

## Main definition

* `InfinityCat.AssociatedFunctorsCommute p f g f' g'`: the composites of the associated functors
  exist and are naturally equivalent.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- Functors associated to the edges `f`, `g` and to the edges `f'`, `g'`, two pairs of composable
edges of the base with the same ends, exist, and for any choice of them the two composites are
naturally equivalent, naturally in the objects of the fibre over the common source.

See more: standard notion (Lurie, Higher Topos Theory, 5.2.1, functoriality of associated functors)
Convention: the composites are compared as functors to the total space over the base. -/
def AssociatedFunctorsCommute {X S : SSet.{u}} (p : X ⟶ S) {s t t' v : S _⦋0⦌}
    (f : Edge s t) (g : Edge t v) (f' : Edge s t') (g' : Edge t' v) : Prop :=
  (∃ F G F' G', IsAssociatedFunctor p f F ∧ IsAssociatedFunctor p g G ∧
    IsAssociatedFunctor p f' F' ∧ IsAssociatedFunctor p g' G') ∧
    ∀ F G F' G', IsAssociatedFunctor p f F → IsAssociatedFunctor p g G →
      IsAssociatedFunctor p f' F' → IsAssociatedFunctor p g' G' →
      AreNaturallyEquivalentOver p (F ≫ G ≫ (fibre p v).ι) (F' ≫ G' ≫ (fibre p v).ι)

end InfinityCat
