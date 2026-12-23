import Mathlib.Combinatorics.Graph.Basic

variable {α β : Type*}

namespace Graph

/-- The pair `(V₀, V₁)` is a bipartition of `G`: the vertex set is the union `V(G) = V₀ ∪ V₁` of
the two disjoint subsets `V₀` and `V₁`, and every edge of `G` has
an extremity in `V₀` and an extremity in `V₁`.
See more: Kowalski, An introduction to expander graphs, Definition 2.1.23, pdf p. 23 (p. 19).
Catalogue: qt-def-bipartite-graph. -/
def IsBipartition (G : Graph α β) (V₀ V₁ : Set α) : Prop :=
  V₀ ∪ V₁ = V(G) ∧ Disjoint V₀ V₁ ∧
    ∀ e ∈ E(G), (∃ x ∈ V₀, G.Inc e x) ∧ ∃ x ∈ V₁, G.Inc e x

/-- `G` is bipartite: there is a partition `V(G) = V₀ ∪ V₁` of its vertex set into two disjoint
subsets such that every edge has one extremity in `V₀` and one in `V₁`.
See more: Kowalski, An introduction to expander graphs, Definition 2.1.23, pdf p. 23 (p. 19).
Catalogue: qt-def-bipartite-graph. -/
def IsBipartite (G : Graph α β) : Prop :=
  ∃ V₀ V₁ : Set α, G.IsBipartition V₀ V₁

end Graph
