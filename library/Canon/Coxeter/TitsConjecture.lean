import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.Coxeter.Matrix

/-!
# The commutation graph of a Coxeter matrix

Crisp and Paris show that the squares of the generators of an Artin group satisfy no relations
other than commutations, one for each entry `2` of the Coxeter matrix. The pairs of indices with
entry `2` form the commutation graph; its right-angled Artin group presents that subgroup.

## Main definitions

* `CoxeterMatrix.commutationGraph M`: the simple graph on the index set whose edges are the
  pairs with entry `2`.
-/

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- The **commutation graph** of a Coxeter matrix `M`: its vertices are the indices, and two
indices are adjacent when their entry is `2`. So the edges are the pairs of generators of the
Artin group which are required to commute, and the graph is the complement of the Coxeter graph.
It is the defining graph of the right-angled Artin group with these commutations.

See more: standard textbooks
Convention: The edges are the pairs with entry 2, not the edges of the Coxeter graph; an entry 0 stands for ∞ and gives no edge. -/
def commutationGraph : SimpleGraph B where
  Adj i i' := M i i' = 2
  symm := ⟨fun i i' h => (M.symmetric i' i).trans h⟩
  loopless := ⟨fun i h => by simp at h⟩

end CoxeterMatrix
