import Canon.FockGoncharov.CanonicalX.Statements
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicX.Atom
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reduction.Glue
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.SpanA.Extreme
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.SpanA.Stable
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Decomposition

/-!
# Proof of the duality conjecture for `SL₂` and `PSL₂` on a surface

The twelve clauses follow from four facts: on each of the two spaces the canonical functions of
the points of the other one span the good Laurent polynomials up to a positive multiple, and in a
finite set of them each one is picked out by a coefficient in some chart. All four rest on charts
in which a point is stable for finitely many points of the other space.

## Main result

* `FockGoncharov.duality_conjecture_proved`
-/

open ConjectureProofs.FGDuality

namespace FockGoncharov

/-- **The duality conjecture of Fock and Goncharov for `SL₂` and `PSL₂` on a surface.**

Route: the source states the conjecture without proof, after its theorem that the canonical
functions are good positive Laurent polynomials, here
`ConjectureProofs.FGDuality.IA.canonicalA_mem_goodPositive_xAtlas` and
`ConjectureProofs.FGDuality.IXFlip.canonicalX_mem_goodPositive_extended`. The twelve clauses
are `ConjectureProofs.FGDuality.duality_of_span_of_atom`, from spanning and atomicity on each
space. Departures: no cluster scattering diagram, snake graph or skein algebra is used. Charts in
which points are stable come from minimising widths by flips
(`ConjectureProofs.FGDuality.StableChart.hasStableCharts`) and, for points with arcs, from
straightening the arcs first (`ConjectureProofs.FGDuality.SpanA.hasCommonStableCharts`). In such
a chart one coefficient separates the functions
(`ConjectureProofs.FGDuality.HasStableCharts.hasAtomX`,
`ConjectureProofs.FGDuality.AtomicX.hasAtomA_of_stableCharts`) and the term of largest weight is
peeled off (`ConjectureProofs.FGDuality.HasStableCharts.hasSpanX`,
`ConjectureProofs.FGDuality.hasSpanA_of_peelable`); on the `A`-space that term exists by a chart
of bands and trees (`ConjectureProofs.FGDuality.SpanA.isPeelable`). -/
theorem duality_conjecture_proved {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    (Γ : TrivalentRibbonGraph E) (hΓ : Γ.IsConnected) :
    Set.BijOn (Finsupp.linearCombination ℕ (canonicalA Γ)) Set.univ (goodPositive (xAtlas Γ)) ∧
    Set.BijOn (Finsupp.linearCombination ℕ (canonicalX Γ)) Set.univ
      (goodPositive (extendedAAtlas Γ)) ∧
    Set.BijOn (Finsupp.linearCombination ℤ (canonicalA Γ)) Set.univ (goodLaurent (xAtlas Γ)) ∧
    Set.BijOn (Finsupp.linearCombination ℤ (canonicalX Γ)) Set.univ
      (goodLaurent (extendedAAtlas Γ)) ∧
    Set.BijOn (canonicalA Γ) Set.univ (extremal (xAtlas Γ)) ∧
    Set.BijOn (canonicalX Γ) Set.univ (extremal (extendedAAtlas Γ)) ∧
    (∀ f ∈ goodLaurent (xAtlas Γ),
      ∃! c : ATropicalPoint Γ →₀ ℤ, Finsupp.linearCombination ℤ (canonicalA Γ) c = f) ∧
    (∀ f ∈ goodLaurent (extendedAAtlas Γ),
      ∃! c : XTropicalPoint Γ →₀ ℤ, Finsupp.linearCombination ℤ (canonicalX Γ) c = f) ∧
    (∀ c : ATropicalPoint Γ →₀ ℤ,
      Finsupp.linearCombination ℤ (canonicalA Γ) c ∈ goodPositive (xAtlas Γ) → ∀ l, 0 ≤ c l) ∧
    (∀ c : XTropicalPoint Γ →₀ ℤ,
      Finsupp.linearCombination ℤ (canonicalX Γ) c ∈ goodPositive (extendedAAtlas Γ) →
        ∀ l, 0 ≤ c l) ∧
    (∀ l l' : ATropicalPoint Γ, l ≠ l' →
      canonicalA Γ l - canonicalA Γ l' ∉ goodPositive (xAtlas Γ)) ∧
    ∀ l l' : XTropicalPoint Γ, l ≠ l' →
      canonicalX Γ l - canonicalX Γ l' ∉ goodPositive (extendedAAtlas Γ) :=
  duality_of_span_of_atom Γ hΓ (StableChart.hasStableCharts Γ).hasSpanX
    (StableChart.hasStableCharts Γ).hasAtomX
    (fun Δ _ _ hD => hasSpanA_of_peelable Δ (SpanA.hasCommonStableCharts Δ) hD
      fun _ hf hfD hf0 => SpanA.isPeelable hD hf hfD hf0)
    fun _ _ _ hD => AtomicX.hasAtomA_of_stableCharts StableChart.hasStableCharts hD

end FockGoncharov
