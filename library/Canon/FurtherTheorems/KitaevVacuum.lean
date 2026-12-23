import Canon.Lemmas.Quantum.KitaevMap
import Mathlib.Data.Finset.NoncommProd

/-!
# The ground state of the quantum double model grown from the vacuum

On every closed oriented surface the quantum double model has one ground state that is given by a
formula: the vertex terms, which commute, project the vacuum to it.  On the sphere it spans the
ground space; on the torus there are other ground states if the group has more than one element.

## Main definitions

* `FurtherTheorems.KitaevVacuum.groundState M o G`: this ground state, not normalised.
-/

namespace FurtherTheorems.KitaevVacuum

variable {D V E F : Type*} [Finite D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The ground state `ξ₀ = ∏_v A_v |e⟩` of the quantum double model of the finite group `G` on a
cell decomposition `M` of a closed oriented surface, with edges oriented by `o`: the product of the
vertex terms of all vertices, applied to the vacuum `|e⟩`, the basis vector of the labelling of
all edges by the identity.  It lies in the space of ground states
(`FurtherTheorems.KitaevVacuum.groundState_mem_groundSpace`) and is not zero
(`FurtherTheorems.KitaevVacuum.groundState_ne_zero`).  It is the average of the basis vectors `h|e⟩`
over the group that the gauge transformations at the vertices generate
(`FurtherTheorems.KitaevVacuum.groundState_eq_average`). It is not normalised.

See more: fhhw-topological-entanglement-renyi p.5
Convention: any cell decomposition of a closed oriented surface in place of the source's square lattice; the order of the factors does not matter, as the vertex terms commute. -/
noncomputable def groundState (M : CombinatorialMapB D V E F)
    (o : {dir : E → D // ∀ e, M.edge (dir e) = e}) (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] : EuclideanSpace ℂ (E → G) :=
  Finset.univ.noncommProd (M.quantumDoubleVertexTerm o G)
    (fun v _ w _ _ => M.commute_quantumDoubleVertexTerm o v w) (EuclideanSpace.single 1 1)

end FurtherTheorems.KitaevVacuum
