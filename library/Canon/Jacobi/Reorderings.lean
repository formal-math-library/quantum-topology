import Canon.Jacobi.SetLegs
import Mathlib.Data.List.Permutation

/-!
# Reordering the legs at several sites

The diagrams obtained from a Jacobi diagram on a skeleton by listing the legs of each site of a
list of sites in all possible orders.
-/

namespace Jacobi

namespace TangleDiagram

variable {S : Type} [DecidableEq S]

/-- The diagrams obtained from `D` by listing the legs at each site of the list `l` in all
possible orders: one diagram for each choice of an ordering of the legs at every site of `l`,
the graph and the legs at the other sites being those of `D`. The sites are treated one after
the other, the last site of the list first: every diagram obtained so far is replaced by the
diagrams in which its legs at the next site are listed in all possible orders. -/
def reorderings (D : TangleDiagram S) (l : List S) : List (TangleDiagram S) :=
  l.foldr (fun s Ds => Ds.flatMap fun E => (E.legs s).permutations.map fun p => E.setLegs s p)
    [D]

end TangleDiagram

end Jacobi
