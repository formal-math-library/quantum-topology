import Canon.Graph.Rank
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The Tutte polynomial

The Tutte polynomial of a finite multigraph, in its rank-nullity form: a sum over all sets of
edges. It is a polynomial in two variables `x` and `y` with integer coefficients, here an element
of `MvPolynomial (Fin 2) ℤ` in which `X 0` is `x` and `X 1` is `y`.
-/

namespace Graph

variable {α β : Type*}

open Classical in
/-- The Tutte polynomial `T(G; x, y) = ∑ (x - 1) ^ (r(E) - r(A)) * (y - 1) ^ n(A)` of a finite
multigraph `G`, the sum running over all subsets `A` of the edge set `E` of `G`; here `r` is the
rank and `n` the nullity of a set of edges. Loops and parallel edges are allowed.

See more: ellis-monaghan-merino-tutte p.6
Convention: the variable `x` is `X 0` and `y` is `X 1`; a graph with infinitely many vertices or edges gets the polynomial 0. -/
noncomputable def tuttePolynomialB (G : Graph α β) : MvPolynomial (Fin 2) ℤ :=
  if h : V(G).Finite ∧ E(G).Finite then
    ∑ A ∈ h.2.toFinset.powerset,
      (MvPolynomial.X 0 - 1) ^ (G.rank E(G) - G.rank A) * (MvPolynomial.X 1 - 1) ^ G.nullity A
  else 0

end Graph
