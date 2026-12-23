import Canon.CGP.ZInvariant
import Canon.Export.CGP.SurgeryData

/-!
# The extended invariant of a triple with a class which is not integral

Statement that the extension of the invariant of Costantino, Geer and Patureau-Mirand to
admissible triples gives back the invariant when the class is not integral.
-/

open scoped Manifold ContDiff
open AlgebraicTopology QuantumGroup UnrolledSl2 RibbonGraphB

namespace Export

/-- **The extended value is the invariant for a class which is not integral.** Let `r ≥ 2`, let
`(M, T, ω)` be a compatible triple on a closed oriented 3-manifold, and let `ω` take a value
outside `ℤ/2ℤ` on a loop of `M ∖ T`.  Let `v` be a value of the extended invariant, obtained from
a computable surgery presentation of the triple or of a triple `(M, T', ω')` got from it by a
modification along an edge with a projective colour.  Then `v` is the invariant `N(M, T, ω)`
computed from computable surgery presentations of the triple itself: it is a value of it
(`CGP.IsSurgeryValue`), and the only one.

Convention: `CGP.IsTripleValue` uses modifications only for an integral class, which would make the claim immediate, so the values from modifications are admitted here for every class; this only widens the hypothesis.
Catalogue: qt-thm-w-export-isextendedcgpinvariant-iscgpinvariant -/
theorem isSurgeryValue_of_isTripleValue_of_notIntegral (r : ℕ) [NeZero r] (hr : 2 ≤ r)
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
    CGP.IsSurgeryValue r T w v ∧ ∀ x : ℂ, CGP.IsSurgeryValue r T w x → x = v := sorry

end Export
