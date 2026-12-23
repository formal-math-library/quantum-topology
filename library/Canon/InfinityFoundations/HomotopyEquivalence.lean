import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Homotopy equivalences of simplicial sets

A map of simplicial sets is a homotopy equivalence when it has an inverse up to simplicial
homotopy.  Between Kan complexes these are the isomorphisms of the homotopy category of spaces.
-/

universe u

open CategoryTheory

namespace InfinityFoundations

/-- A map `f : A ⟶ B` of simplicial sets is a *homotopy equivalence* when there are a map
`g : B ⟶ A`, a simplicial homotopy from `f ≫ g` to the identity of `A`, and a simplicial
homotopy from `g ≫ f` to the identity of `B`.

See more: standard textbooks
Original citation: Riehl (2014), Categorical homotopy theory, p.58; Riehl (2014), Categorical homotopy theory, p.59.
See more: standard; Riehl, Homotopical categories, arXiv:1904.00886
Convention: each homotopy is one simplicial homotopy, directed towards the identity, not a zigzag; between Kan complexes homotopy is an equivalence relation, so this is the usual homotopy equivalence there. -/
def IsHomotopyEquivalence {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  ∃ g : B ⟶ A, Nonempty (SSet.Homotopy (f ≫ g) (𝟙 A)) ∧
    Nonempty (SSet.Homotopy (g ≫ f) (𝟙 B))

end InfinityFoundations
