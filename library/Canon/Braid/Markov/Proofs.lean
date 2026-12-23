import Canon.Braid.Markov.Statements
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.PLMarkov.Assembly

/-!
# Markov's theorem: proof

The closures of two braids are equivalent oriented links exactly when the braids are related by
Markov moves.
-/

open scoped Manifold

namespace Braid

/-- Markov's theorem: let `β` be a braid on `n ≥ 1` strands and `β'` a braid on `m ≥ 1`
strands, let the link `L` in `ℝ³` be a closure of `β` and let the link `L'` be a closure of
`β'`. Then `L` and `L'` are equivalent as oriented links if and only if `β'` is obtained from
`β` by finitely many Markov moves: conjugations, stabilisations and destabilisations.

Route: the sources quote the theorem from Markov and Birman without proof; the proof here is the
polygonal one. Markov moves keep the closure (`Braid.MarkovEquiv.exists_equivalent`): conjugate
braids have isotopic closed braids, and a stabilisation is undone by an isotopy of the closed
braid. Conversely (`Braid.markovEquiv_of_equivalent_closures`) the two closures are closed
braids that are isotopic after a renumbering of the components, and the holonomy of a closed
braid is the braid of its word (`Braid.IsClosedBraid.isHolonomyOf`). The proof keeps track of
the components: the slots of a holonomy are labelled by the numbers of the components through
them, the labelled holonomies of isotopic links that are braided about the axis are labelled
Markov equivalent (`Braid.IsBraided.lMarkovEquiv_of_isotopic`), and forgetting the labels gives
the Markov equivalence of the holonomies (`Braid.IsBraided.markovEquiv_of_isotopic`). Fine
polygons inscribed in isotopic links are joined by slides of single vertices
(`Reidemeister.exists_slideChain_of_isotopic`), and a fine polygon inscribed in a link that is
braided about the axis is a positive embedded polygonal link whose labelled braid is labelled
Markov equivalent to the labelled holonomy of the link
(`Braid.IsBraided.exists_forall_lConjEquiv_inscribed`). The relation between positive
embedded polygonal links of having labelled Markov equivalent labelled braids contains the
slides between positive links and the stabilisations, a triangle move followed by a tooth
(`Braid.LBraidsMarkovEquiv.of_stab`), so it is a Markov relation
(`Braid.LBraidsMarkovEquiv.markovRel`); for such a relation all positive links obtained from a
link by sawteeth on its negative edges are related (`PolyLink.Resolves.rel`), and a slide keeps
this class (`PolyLink.MarkovRel.class_of_genericSlideStep`), so the ends of a chain of slides
are related (`PolyLink.MarkovRel.of_slideChain_ofConfig`). Departures: the published proofs
work with diagrams of closed braids and Reidemeister moves in the annulus, or with Birman's
operations on polygonal links; here the braid of a positive polygonal link is the holonomy of
the loop of configurations cut out by the half-planes bounded by the axis, conjugacy is homotopy
of such loops (`Braid.IsLHolonomyOf.lConjEquiv_of_family`), and a stabilisation is recognised
in the half-planes (`Braid.Holonomy.lStabEquiv_of_visible`,
`Braid.FingerSlices.lStabEquiv_of_after`) instead of in a diagram; the labels are carried
through all steps. -/
theorem equivalent_closures_iff_markovEquiv_proved {n m k k' : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (β : BraidGroup n) (β' : BraidGroup m)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k')
    (hL : IsClosure β L) (hL' : IsClosure β' L') :
    (∃ h : k = k', (h ▸ L).Equivalent L') ↔ MarkovEquiv ⟨n, β⟩ ⟨m, β'⟩ := by
  constructor
  · rintro ⟨rfl, he⟩
    exact markovEquiv_of_equivalent_closures hn hm hL hL' he
  · exact fun h => h.exists_equivalent hL hL'

end Braid
