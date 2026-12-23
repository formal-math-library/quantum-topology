import Canon.Export.TQFT.VectorMemLinkSpan.Statements
import Canon.Bridge.Proofs.Export.TQFT.LinkSpan
import Canon.Bridge.Proofs.Export.TQFT.SurgeryRelBoundary
import Canon.Bridge.Proofs.Export.TQFT.SurgeryColouring

/-!
# Proof that surgery keeps the span of the links of a filling
-/

open scoped Manifold ContDiff
open BordismB

namespace Export

/-- The vectors of surgered fillings lie in the span of the links of the filling.

Route: the older `Canon.WeightedBordism.vector_mem_linkSpan_of_isSurgeryAlong`, for the surgery
inside the copies given by `Export.IsSurgeryRelBoundary.isSurgeryAlong_openTube`.  The function
`θ` it needs is chosen from `Canon.exists_bhmv_tqft_proved`; its span is the image of the span here
under `WRT.stateSpaceEquiv` (`Export.linkSpan_fillingWeighted`), which is injective. -/
theorem vector_mem_linkSpan_of_isSurgeryRelBoundary_proved (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {E S : ExtendedSurface} [IsEmpty E.surface.carrier]
    (M M' : ExtendedBordismB E S) [ConnectedSpace M.toBordismB.carrier] {n : ℕ}
    (κ : Fin n → ℝ × ℂ → M.toBordismB.carrier) (f : M.toBordismB.carrier → M'.toBordismB.carrier)
    (ν : Fin n → ℝ × ℂ → M'.toBordismB.carrier)
    (h : IsSurgeryRelBoundary M.toBordismB M'.toBordismB κ f ν)
    (L' : Skein.FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier) :
    WRT.StateSpace.mk p A M' L' ∈ Submodule.span ℂ
      (Set.range fun L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier =>
        WRT.StateSpace.mk p A M L) := by
  obtain ⟨θ, hθ⟩ := Classical.axiom_of_choice fun W =>
    ((Canon.exists_bhmv_tqft_proved p hp A hA).1 W).exists
  let x := fillingWeighted M
  let x' := fillingWeighted M'
  have : ConnectedSpace x.bordism.carrier := inferInstanceAs (ConnectedSpace M.toBordismB.carrier)
  have hs := h.isSurgeryAlong_openTube
  have h' : x.bordism.IsSurgeryAlong x'.bordism _ _ _ :=
    ⟨hs.gluing, hs.range_subset, hs.range_newTube_subset, fun q => isEmptyElim q,
      hs.comp_outCollar⟩
  have hL : ∀ i t, ((M'.toBordismB.toOtherLink L').band i t).proj ∈
      (Canon.collarModel 2).interior x'.bordism.carrier := fun i t =>
    M'.toBordismB.isInterior_toOtherLink L' _
      ((M'.toBordismB.toOtherLink L').proj_band_mem_image i t)
  have hmem := Canon.WeightedBordism.vector_mem_linkSpan_of_isSurgeryAlong hp hA hθ
    (x := x) (x' := x') h' (M'.toBordismB.toOtherLink L') hL
  have e := WRT.stateSpaceEquiv_mk hp hA hθ M' L'
  rw [linkSpan_fillingWeighted hp hA hθ M] at hmem
  rw [Submodule.mem_map] at hmem
  obtain ⟨v, hv, hv'⟩ := hmem
  have hv'' : WRT.stateSpaceEquiv hp hA hθ S v =
      WRT.stateSpaceEquiv hp hA hθ S (WRT.StateSpace.mk p A M' L') := hv'.trans e.symm
  exact (WRT.stateSpaceEquiv hp hA hθ S).injective hv'' ▸ hv

end Export
