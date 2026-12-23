import Canon.Export.CGP.ExistsUniqueTripleValue.Statements
import Canon.Bridge.Proofs.Export.CGP.TripleValue

/-!
# The invariant of connected admissible triples is well defined: the proof

The triple is moved to a closed manifold charted on space and read by an admissible coloured
triple of the older part of the library, which has exactly one value.
-/

open scoped Manifold ContDiff
open AlgebraicTopology QuantumGroup UnrolledSl2 RibbonGraphB

namespace Export

/-- An admissible connected triple has exactly one value of the extended invariant.

Route: the published proof (Costantino, Geer and Patureau-Mirand, Proposition 2.5, Theorems 2.4
and 2.7, with their extension to projective colours) has presentations computable for a class
that is not integral, the surgery formula and modifications along an edge.  Here a value exists by
`CGP.exists_isSurgeryValue_of_notIntegral`, or by a local modification
(`CGP.exists_isModelModification`) for an integral class.  Uniqueness is the theorem
`Canon.ColouredTriple.existsUnique_isExtendedCGPInvariant`, whose graphs and classes are tied to
those of the triple by `CGP.IsTripleDiffeomorphism.isExtendedCGPInvariant`.  Departure: the
manifold in half-space charts is first replaced by the same one in charts of space
(`Export.CGPTriple.exists_closedTriple`). -/
theorem existsUnique_isTripleValue_proved (r : ℕ) [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
    [IsManifold (𝓡∂ (2 + 1)) ∞ M] [BoundarylessManifold (𝓡∂ (2 + 1)) M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡∂ (2 + 1)) M}
    (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (h : CGP.IsAdmissible r T w) : ∃! x : ℂ, CGP.IsTripleValue T w x := by
  have : r.AtLeastTwo := ⟨hr⟩
  obtain ⟨x, hx⟩ := CGPTriple.exists_isTripleValue h4 h
  exact ⟨x, hx, fun y hy => CGPTriple.isTripleValue_unique h4 h hy hx⟩

end Export
