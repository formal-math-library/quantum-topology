/-
The Hamiltonian of the Kitaev honeycomb model in the four-Majorana representation.
-/
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb
import Canon.Lemmas.Physics.MajoranaHopping
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The transformed honeycomb Hamiltonian

In the honeycomb model every vertex carries a spin and every link has one of three kinds.  After
writing each spin through its four Majorana operators the Hamiltonian is quadratic in the `c_j`,
with the bond operators `û_jk` in its coefficients, and it is used on the physical subspace.  The
lattice enters only as the graph of its links with their kinds, so the definitions are made for
any finite simple graph with edges of three kinds.

## Main definitions

* `HoneycombLattice.couplingMatrix`: the operator coefficients `Â_jk`.
* `HoneycombLattice.transformedHamiltonian`: `(i/4) ∑ Â_jk c_j c_k` on the physical subspace.
-/

open Complex

noncomputable section

namespace HoneycombLattice

variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]

/-- The coefficient operators `Â_jk` of the honeycomb Hamiltonian in Majorana operators:
`2 J_α û_jk` for vertices joined by a link of kind `α`, with the bond operator
`û_jk = i b^α_j b^α_k` of that link (`HoneycombLattice.bondVariable`), and zero for other pairs.

See more: kitaev-anyons p.12
Convention: the vertices and links are those of a finite simple graph `G` (a periodic honeycomb lattice or any finite piece, or more generally any such graph), so that the Fock space of the Majorana operators exists as a matrix representation; `linkType` gives each link its kind; `x, y, z` are `0, 1, 2`. -/
def couplingMatrix (S : MajoranaSpinRep V κ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (linkType : G.edgeSet → Fin 3) (J : Fin 3 → ℝ) : Matrix V V (Matrix κ κ ℂ) :=
  Matrix.of fun j k =>
    if h : G.Adj j k then
      let α := linkType ⟨s(j, k), G.mem_edgeSet.2 h⟩
      (2 * (J α : ℂ)) • (I • (S.b j α * S.b k α))
    else 0

/-- The operator `(i/4) ∑_{j, k} Â_jk c_j c_k` on the extended space, the sum over all ordered
pairs of vertices. -/
def extendedHamiltonian (S : MajoranaSpinRep V κ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (linkType : G.edgeSet → Fin 3) (J : Fin 3 → ℝ) : Matrix κ κ ℂ :=
  (I / 4) • ∑ j, ∑ k, couplingMatrix S G linkType J j k * (S.c j * S.c k)

/-- The operator on the extended space commutes with all gauge operators. -/
theorem commute_extendedHamiltonian_gaugeOperator (S : MajoranaSpinRep V κ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (linkType : G.edgeSet → Fin 3) (J : Fin 3 → ℝ) (l : V) :
    Commute (extendedHamiltonian S G linkType J) (S.gaugeOperator l) := by
  refine Commute.smul_left
    (Commute.sum_left _ _ _ fun j _ => Commute.sum_left _ _ _ fun k _ => ?_) _
  by_cases h : G.Adj j k
  · simp only [couplingMatrix, Matrix.of_apply, dif_pos h, smul_mul_assoc]
    exact ((S.commute_hopping_gaugeOperator j k l _).smul_left _).smul_left _
  · simp [couplingMatrix, h]

/-- The transformed Hamiltonian `H̃ = (i/4) ∑_{j, k} Â_jk c_j c_k` of the honeycomb model, the
sum over all ordered pairs of vertices, restricted to the physical subspace, the common
eigenspace of the gauge operators `D_j` for the eigenvalue `1`.

See more: kitaev-anyons p.12
Convention: finitely many vertices and links given by a graph, as for `HoneycombLattice.couplingMatrix`; the operator is the endomorphism of the physical subspace, which it preserves. -/
def transformedHamiltonian (S : MajoranaSpinRep V κ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (linkType : G.edgeSet → Fin 3) (J : Fin 3 → ℝ) : Module.End ℂ S.physicalSubspace :=
  (Matrix.toLin' (extendedHamiltonian S G linkType J)).restrict
    (S.mapsTo_physicalSubspace (commute_extendedHamiltonian_gaugeOperator S G linkType J))

end HoneycombLattice
