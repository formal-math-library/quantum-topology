/-
The Hamiltonian of the Walker–Wang model on an arbitrary cellulation.
-/
import Canon.LatticeConjectures.WalkerWang

/-!
# The Walker–Wang Hamiltonian on an arbitrary cellulation

The terms of the model are one projection `A_v` for each vertex of the resolved one-skeleton and
one operator `B_p` for each two-cell. The Hamiltonian is minus the sum of all of them, so that
its ground states are the states fixed by every term.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.hamiltonian`: the operator `H = -∑_v A_v - ∑_p B_p`.
-/

namespace LatticeConjectures

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*}

namespace PlaquetteCurves

/-- The Walker–Wang Hamiltonian `H = -∑_v A_v - ∑_p B_p` of the fusion theory `T` with braiding
`B` on the resolved and framed one-skeleton `Γ` with the curves `L` of the two-cells: minus the
sum of the vertex projections over all vertices and of the plaquette operators over all
two-cells. A two-cell may run along an edge several times.

See more: kbs-three-dimensional-topological p.30 ; kbs-three-dimensional-topological p.31
Convention: A_v projects onto the configurations admissible at v, on the space with one factor for each edge and, for fusion multiplicities, each vertex; b only fixes the bases of the vertex spaces. -/
noncomputable def hamiltonian [Fintype P] (L : PlaquetteCurves Γ P) (T : FusionTheory M)
    (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir}) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  -(∑ v, T.vertexProj Γ b v) - ∑ p, L.plaquetteOp T B b p

end PlaquetteCurves

end LatticeConjectures
