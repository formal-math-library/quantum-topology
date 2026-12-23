import Canon.InfinityCat.Equivalence

/-!
# Conservative maps

A functor of infinity-categories is conservative if it reflects invertible morphisms.

## Main definitions

* `InfinityCat.IsConservative F`: the map `F` reflects invertible edges.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- A map `F : X ⟶ Y` of simplicial sets is *conservative* if every edge of `X` whose image in
`Y` is invertible is invertible.

See more: standard textbooks
See more: lurie-ha p.527
Convention: stated for all simplicial sets; between quasicategories this is reflection of isomorphisms by the functor of homotopy categories. -/
def IsConservative {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), IsInvertibleEdge (e.map F) → IsInvertibleEdge e

end InfinityCat
