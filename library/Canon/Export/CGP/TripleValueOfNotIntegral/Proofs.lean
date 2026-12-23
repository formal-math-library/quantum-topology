import Canon.Export.CGP.TripleValueOfNotIntegral.Statements
import Canon.Bridge.Proofs.Export.CGP.TripleValue

/-!
# The extended invariant of a triple with a class which is not integral: the proof

A value from a modification along a projective edge and a value from a presentation of the triple
are values of one admissible coloured triple of the older part of the library, so they agree.
-/

open scoped Manifold ContDiff
open AlgebraicTopology QuantumGroup UnrolledSl2 RibbonGraphB

namespace Export

/-- For a class that is not integral a value of the extended invariant is the surgery value.

Route: the published proof (Costantino, Geer and Patureau-Mirand, the last clause of Theorem 2.7)
compares the stabilised triple with a computable presentation of the triple.  Here a surgery
value of the triple exists (`CGP.exists_isSurgeryValue_of_notIntegral`), and it and the value
from a modification are values of one admissible triple of the older part of the library, where
`Canon.ColouredTriple.existsUnique_isExtendedCGPInvariant` makes them equal
(`Export.CGPTriple.isSurgeryValue_of_isProjectiveModification`); two surgery values agree by
`CGP.IsSurgeryValue.eq_of_hasValue`.  Departure: connectedness of the manifold is read off the
presentation that gives the value. -/
theorem isSurgeryValue_of_isTripleValue_of_notIntegral_proved (r : ℕ) [NeZero r] (hr : 2 ≤ r)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
    [IsManifold (𝓡∂ (2 + 1)) ∞ M] [BoundarylessManifold (𝓡∂ (2 + 1)) M] [T2Space M]
    [CompactSpace M] {o : Manifold.Orientation (𝓡∂ (2 + 1)) M}
    (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hc : CGP.IsCompatible r T w)
    (hw : IsNotIntegral w)
    (v : ℂ)
    (hv : CGP.IsTripleValue T w v ∨
      ∃ (T' : InManifold (WeightModuleB r) o)
        (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
        CGP.IsProjectiveModification T w T' w' ∧ CGP.IsSurgeryValue r T' w' v) :
    CGP.IsSurgeryValue r T w v ∧ ∀ x : ℂ, CGP.IsSurgeryValue r T w x → x = v := by
  have : r.AtLeastTwo := ⟨hr⟩
  have hv' : CGP.IsSurgeryValue r T w v := by
    rcases hv with hv | ⟨T', w', hmod, hv⟩
    · exact CGPTriple.isSurgeryValue_of_isTripleValue hv hw
    · exact CGPTriple.isSurgeryValue_of_isProjectiveModification hc
        (CGPTriple.exists_circle_of_loop hw) hmod hv
  exact ⟨hv', fun x hx => CGPTriple.isSurgeryValue_unique hx hv'⟩

end Export
