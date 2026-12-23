/-
The Lagrangian subspaces which a decorated cobordism induces on its two surfaces.
-/
import Canon.CGP.DecoratedCobordism

/-!
# The Lagrangians induced by a decorated cobordism

A decorated cobordism `M` from the decorated surface `S` to the decorated surface `S'` carries
the Lagrangian subspace of `S` to a subspace on `S'`, and the Lagrangian subspace of `S'` back to
a subspace on `S`.  The two enter the Maslov index which corrects the weight of a gluing.

## Main definitions

* `CGP.DecoratedCobordism.pushLagrangian M`: the subspace `M_*(L₋)` of the outgoing surface.
* `CGP.DecoratedCobordism.pullLagrangian M`: the subspace `M^*(L₊)` of the incoming surface.
-/

open AlgebraicTopology

noncomputable section

namespace CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

/-- The subspace `M_*(L₋)` which a decorated cobordism `M` from `S` to `S'` induces on `S'`, for
the Lagrangian subspace `L₋` of the decoration of `S`: the classes of the outgoing surface which
have, in `M`, the same image as a class of `L₋`.  Only the underlying cobordism and the
Lagrangian subspace enter; the graph, the class and the weight play no part.

See more: bcgp-non-semisimple-tqft p.12
See more: bcgp-non-semisimple-tqft p.12
Convention: homology classes of a surface are replaced by their Poincaré dual cohomology classes, as in `DecoratedSurface`; having the same image in the homology of `M` becomes being the two restrictions of one class of `M`, so the subspace is `BordismB.pushLagrangian`. -/
def pushLagrangian (M : DecoratedCobordism S S') :
    Submodule ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1) :=
  M.toBordismB.pushLagrangian S.lagrangian

/-- The subspace `M^*(L₊)` which a decorated cobordism `M` from `S` to `S'` induces on `S`, for
the Lagrangian subspace `L₊` of the decoration of `S'`: the classes of the incoming surface which
have, in `M`, the same image as a class of `L₊`.

See more: bcgp-non-semisimple-tqft p.12
See more: bcgp-non-semisimple-tqft p.12
Convention: Poincaré dual cohomology classes, as for `DecoratedCobordism.pushLagrangian`; the subspace is `BordismB.pullLagrangian`. -/
def pullLagrangian (M : DecoratedCobordism S S') :
    Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
  M.toBordismB.pullLagrangian S'.lagrangian

end CGP.DecoratedCobordism
