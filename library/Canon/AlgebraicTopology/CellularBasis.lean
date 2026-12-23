/-
The basis over the group ring of the cellular chains of a covering space, given by lifted and
oriented cells.
-/
import Canon.AlgebraicTopology.CellularChain
import Canon.EulerStructure.FundamentalFamily
import Canon.Lemmas.CWComplex.OrientedCellularBasis

/-!
# The cellular basis of the chains of a covering space over the group ring

Let `p : E → X` be a regular covering of a CW complex `X` with group `G` of covering
transformations, for instance the universal covering, where `G` is the fundamental group of `X`.
The cellular chain complex `C_*(E)` of the covering space, with the CW structure lifted from
`X`, is a complex of free modules over the group ring `ℤ[G]`
(`Topology.CWComplex.coveringCellularChainComplex`).  A basis of it comes from two choices for
every cell of `X`: a cell of `E` above it, and an orientation.

## Main definitions

* `Topology.CWComplex.FundamentalFamily.cellularBasis f hp o n`: the basis of the module
  `C_n(E)` over `ℤ[G]` made of the cells of the fundamental family `f` above the `n`-cells of
  `X`, with the orientations `o`.
-/

universe u w

namespace Topology.CWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]

/-- The **cellular basis** over the group ring of the cellular chains of a covering space.  Let
`p : E → X` be a regular covering of a CW complex `X` with group `G` of covering
transformations, and `C_*(E)` the cellular chain complex of `E`, a complex of modules over the
group ring `ℤ[G]` (`Topology.CWComplex.coveringCellularChainComplex`).  Choose for every cell of
`X` a cell of `E` mapping onto it, that is, a lift to `E` of its characteristic map (the
fundamental family `f`), and an orientation (the sign `o n i` of the `n`-cell `i`).  The chosen
lifts of the `n`-cells of `X`, with their orientations, freely generate `C_n(E)` as a module
over `ℤ[G]`; this is the basis of `C_n(E)`, indexed by the `n`-cells of `X`, whose vector at
the cell `i` is the class of the chosen cell of `E` above `i` with its chosen orientation.  For
the universal covering of a connected finite CW complex `K` this is the basis over `ℤ[π₁(K)]`
of the cellular chain complex of the universal covering space.

See more: Lück, A Basic Introduction to Surgery Theory, §1.2 (cellular basis)
See more: Lück, A Basic Introduction to Surgery Theory, §1.2 (cellular basis)
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.358.
See more: Lück, A Basic Introduction to Surgery Theory, §1.2 (cellular basis)
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.113.
See more: Lück, A Basic Introduction to Surgery Theory, §1.2 (cellular basis)
Convention: stated for every regular covering with group `G` acting on the left; for the universal covering `E` is simply connected, `G` is the opposite group of `π₁(K, x₀)` and left `ℤG`-modules are right `ℤπ`-modules. The sign `1` is the orientation of the characteristic map, `-1` the opposite one. -/
noncomputable def FundamentalFamily.cellularBasis (f : FundamentalFamily p)
    (hp : IsQuotientCoveringMap p G) (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) (n : ℕ) :
    Module.Basis (cell (Set.univ : Set X) n) (MonoidAlgebra ℤ G)
      ((coveringCellularChainComplex hp).X n) :=
  haveI := hp.toContinuousConstSMul
  Module.Basis.mk
    (v := fun i => o n i • RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
      (fun g _ => hp.map_smul g) n (f.lift n i))
    (RelCWComplex.linearIndependent_units_smul_equivariantCellClass hp f n (o n))
    (RelCWComplex.top_le_span_units_smul_equivariantCellClass hp f n (o n))

end Topology.CWComplex
