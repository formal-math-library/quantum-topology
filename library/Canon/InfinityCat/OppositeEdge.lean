import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Edges of the opposite simplicial set

An edge from `x` to `y` in a simplicial set is an edge from `y` to `x` in its opposite.

## Main definitions

* `InfinityCat.opEdge f`: the edge of the opposite simplicial set given by an edge `f`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- The edge of the opposite simplicial set that an edge `f` from `x` to `y` is; it goes from
`y` to `x`.

See more: standard textbooks -/
def opEdge {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y) :
    Edge (opObjEquiv.symm y : X.op _⦋0⦌) (opObjEquiv.symm x) :=
  Edge.mk (opObjEquiv.symm f.edge)
    (by rw [op_δ, Equiv.apply_symm_apply]; exact congrArg _ f.tgt_eq)
    (by rw [op_δ, Equiv.apply_symm_apply]; exact congrArg _ f.src_eq)

end InfinityCat
