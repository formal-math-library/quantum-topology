/-
The Walker–Wang Hamiltonian of the half space as an interaction of the quantum lattice system.
-/
import Canon.HigherFusion.WalkerWang.HalfSpace
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The interaction of the Walker–Wang model on the half space

Each vertex term and each plaquette term acts on a finite set of sites. Grouped by these sets,
with the sign of the Hamiltonian, they are an interaction, whose Hamiltonian in a finite volume
has the terms that fit inside the volume.

## Main definitions

* `FurtherTheory.WalkerWang.hamiltonianInteraction`: the interaction of `H = -∑_v A_v - ∑_p B_p`.
-/

open HigherFusion.WalkerWang Quantum.Lattice

namespace FurtherTheory.WalkerWang

variable {M : Type} [Fintype M] [DecidableEq M] (S : HalfSpaceLattice) (T : FusionTheory M)
  (B : T.Braiding)

/-- The Walker–Wang Hamiltonian `H = -∑_v A_v - ∑_p B_p` of the half space as an interaction: to a
finite set `X` of sites it gives minus the sum of the vertex terms and of the plaquette terms
that act on exactly the sites of `X`.

See more: kbs-three-dimensional-topological p.30 ; bmns-automorphic-equivalence-within p.14
Convention: a term is attached to the set of sites it acts on, a node with its three edges, or the nodes of a loop with their edges; only finitely many terms have one such set, so the sums are finite; sets that carry no term get zero. -/
noncomputable def hamiltonianInteraction (X : Finset Site) : VolumeOp (localDim T) X :=
  -(∑ᶠ x : {x : Node // nodeSites S x = X}, includeOp x.2.le (vertexTerm S T x.1)) -
    ∑ᶠ P : {P : Plaquette // plaquetteSites S P = X}, includeOp P.2.le (plaquetteTerm S T B P.1)

end FurtherTheory.WalkerWang
