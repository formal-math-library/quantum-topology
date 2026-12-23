/-
The cohomology of a closed graph in the parity of the graph.
-/
import Canon.KhovanovRozansky.ClosedGraph
import Mathlib.CategoryTheory.GradedObject

/-!
# The cohomology `H(Γ)` of a closed graph

For a closed graph `Γ`, that is, a planar graph with wide edges and oriented thin edges that has
no boundary points, the factorization `C(Γ)` of Khovanov and Rozansky is a 2-periodic complex of
graded rational vector spaces.  The parity `p(Γ)` is the number of circles obtained by putting
two oriented arcs in place of each wide edge, and `H(Γ)` is the cohomology of `C(Γ)` in the
cohomological degree `p(Γ)` modulo `2`.

* `KhovanovRozansky.ClosedGraph.parityCohomology Γ n`: the graded rational vector space `H(Γ)`,
  for the potential `x ^ (n + 1)`.
-/

open MatrixFactorization CategoryTheory

namespace KhovanovRozansky

namespace ClosedGraph

variable {M : Type}

/-- The cohomology of the 2-periodic complex `C(Γ)` of a closed graph in the cohomological
degree `ε` and in the degree `j` of the internal grading, as a rational vector space. -/
noncomputable def factorizationCohomology (Γ : ClosedGraph M) (n : ℕ) (ε : ZMod 2) (j : ℤ) :
    ModuleCat ℚ :=
  ModuleCat.of ℚ ((Γ.factorization n).cohomology ε j)

/-- The cohomology `H(Γ)` of a closed graph `Γ`, a planar graph with wide edges and oriented
thin edges that has no boundary points: the cohomology `H^{p(Γ)}(C(Γ))` of the 2-periodic complex
`C(Γ)` in the cohomological degree `p(Γ)` modulo `2`.  Here the parity `p(Γ)` is the number of
circles left when a neighbourhood of each wide edge is removed and two oriented arcs are put in
its place.  It is a graded rational vector space: its part of degree `j`, for an integer `j`, is
the cohomology of `C(Γ)` in the parity `p(Γ)` and in the degree `j` of the internal grading.

See more: khovanov-rozansky-matrix-factorizations-i p.79
Convention: the cohomology is taken in the parity `p(Γ)`, as in the source's formula `H(Γ) = H^{p(Γ)}(C(Γ))`; that `C(Γ)` has none in the other parity is a result of the source, no part of this definition; the potential is `x ^ (n + 1)`; the graded space is the family of its parts, one per degree. -/
noncomputable def parityCohomology (Γ : ClosedGraph M) (n : ℕ) : GradedObject ℤ (ModuleCat ℚ) :=
  fun j => Γ.factorizationCohomology n ((Γ.parity : ℕ) : ZMod 2) j

end ClosedGraph

end KhovanovRozansky
