/-
Links avoiding a given point span the state space of a connected surface.
-/
import Canon.Bridge.Proofs.Export.TQFT.SpanAvoiding
import Canon.Export.TQFT.SpanVectorAvoiding.Statements

/-!
# Spanning by links which avoid a point, proved

The spanning theorem for links given by curves, carried along the isomorphism of the state
spaces; a link whose curves miss the point has thin bands which miss it.

## Main results

* `Export.bhmvSpace_span_vector_avoiding_eq_top_proved`
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace Export

/-- **Links avoiding a point span `V_p(Σ)`.**

Route: the older `Canon.bhmvSpace.span_vector_avoiding_eq_top`, with `θ` the values given by
`Canon.exists_bhmv_tqft_proved`, through `WRT.stateSpaceEquiv` and its value
`WRT.stateSpaceEquiv_mk`; a link missing the point comes from bands missing it by
`Export.exists_toOtherLink_isIsotopic_notMem`; all this is `Export.mem_span_mk_notMem`. -/
theorem bhmvSpace_span_vector_avoiding_eq_top_proved (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface)
    [ConnectedSpace S.surface.carrier] (E : ExtendedSurface) [IsEmpty E.surface.carrier]
    (M : ExtendedBordismB E S) [ConnectedSpace M.toBordismB.carrier]
    (z₀ : M.toBordismB.carrier) :
    Submodule.span ℂ {v : WRT.StateSpace p A S |
      ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier,
        z₀ ∉ (L : Set M.toBordismB.carrier) ∧ WRT.StateSpace.mk p A M L = v} = ⊤ := by
  exact eq_top_iff.2 fun x _ => mem_span_mk_notMem hp hA M z₀ x

end Export

end
