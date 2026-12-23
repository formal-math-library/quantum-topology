/-
The bimodule of a minimum on its partial Kauffman states.
-/
import Canon.Lemmas.FurtherTheory.BorderedKnot.MinimumEquivalence

/-!
# The bimodule of a minimum on its partial Kauffman states

The iterated product that gives a minimum beyond `c = 1` has more generators than there are
partial Kauffman states.  It is homotopy equivalent to a bimodule with one generator for each of
them.

## Main definitions

* `BorderedKnot.reducedMinimum`: the bimodule.
-/

namespace BorderedKnot

/-- The type DA bimodule `Min^c` of a minimum on its partial Kauffman states: one generator for each
preferred state above it, with both gradings zero.

At `c = 1` it is `BorderedKnot.minimum`, with the operation graph of either orientation.  Beyond, it
follows the same recursion `Min^{c-1} ⊠ P^c ⊠ P^{c-1}`.  After each step the pairs of generators
that an arrow with coefficient one joins are cancelled by homological perturbation; one generator
remains over each preferred state, and it keeps its gradings: those of its corners at the two
crossings cancel.  When one end of the minimum is upward, the result is homotopy equivalent to
`BorderedKnot.minimum`; the definition contains the proof.

See more: ozsvath-szabo-kauffman-states-bordered p.100
See more: ozsvath-szabo-kauffman-states-bordered p.23
See more: ozsvath-szabo-kauffman-states-bordered p.95
Convention: for `c > 1` p.95's product `minimum` has more generators than p.100's partial states, so `minimumPair`s are cancelled as on p.23; the others keep their gradings, all 0; proved homotopy equivalent to `minimum` on the domain, where one of `c`, `c+1` is upward; elsewhere it is an unused default. -/
noncomputable abbrev reducedMinimum (m k c : ℕ) (S : Finset ℕ) :
    DAOperations (m - 2) (k - 1) (minimumPoints c S) m k S :=
  (⟨reducedMinimumOver m k (minimumPoints c S) c S,
      fun h => FurtherTheory.minimum_homotopyEquivalent c h.1 h.2.1 S h.2.2.1 h.2.2.2⟩ :
    {M : DAOperations (m - 2) (k - 1) (minimumPoints c S) m k S //
      1 ≤ c ∧ c + 1 ≤ m ∧ S ⊆ Finset.Icc 1 m ∧ (c ∈ S ↔ c + 1 ∉ S) →
        FurtherTheory.DAHomotopyEquivalent M (minimum m k c S)}).1

end BorderedKnot
