import Canon.CGP.AdmissibleTriple
import Canon.CGP.ZInvariant

/-!
# The invariant of connected admissible triples is well defined

Statement that a connected admissible triple has exactly one value of the invariant of Costantino,
Geer and Patureau-Mirand, extended to admissible triples.
-/

open scoped Manifold ContDiff
open AlgebraicTopology QuantumGroup UnrolledSl2 RibbonGraphB

namespace Export

/-- **Well-definedness of the extended invariant.** Let `r ≥ 2` be a level not divisible by `4`
and `(M, T, ω)` an admissible triple: `M` is a closed, oriented, connected 3-manifold, `T` a
ribbon graph in it coloured by weight modules of the unrolled quantum group of `sl(2)` at
`q = e^{iπ/r}` and `ω` a compatible class of `H¹(M ∖ T; ℂ/2ℤ)`, such that a colour of `T` is
projective or `ω` is not integral (`CGP.IsAdmissible`).  Then exactly one number is a value of
the extended invariant (`CGP.IsTripleValue`): the renormalised surgery formula gives one number,
whatever computable surgery presentation, Kirby colours and, for an integral class, modification
along a projective edge are used.

Convention: `4 ∤ r` is assumed, without which no number is a value (`Δ₊ = Δ₋ = 0`); admissible is read as in `CGP.IsAdmissible`, a projective colour in the place of a typical one; closed means compact, Hausdorff and without boundary, in half-space charts.
Catalogue: qt-thm-w-export-existsunique-isextendedcgpinvariant -/
theorem existsUnique_isTripleValue (r : ℕ) [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
    [IsManifold (𝓡∂ (2 + 1)) ∞ M] [BoundarylessManifold (𝓡∂ (2 + 1)) M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡∂ (2 + 1)) M}
    (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (h : CGP.IsAdmissible r T w) : ∃! x : ℂ, CGP.IsTripleValue T w x := sorry

end Export
