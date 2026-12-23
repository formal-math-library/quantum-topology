/-
The span of the links of a filling in the two parts of the library.
-/
import Canon.Bridge.Proofs.Export.TQFT.LinkVectors
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Reduction

/-!
# The span of the links of a filling

The span, in the other part of the library, of the vectors of the links in a filling is the image of the span
of the vectors of the framed links of bands in it.

## Main results

* `Export.linkSpan_fillingWeighted`
-/

open scoped Manifold ContDiff
open Set Function BordismB Skein Skein.OtherBridge

noncomputable section

namespace Export

variable {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
  (hθ : ∀ W, Canon.LinkedBordism.IsThetaValue p A W (θ W))
  {S S' : BordismB.ExtendedSurface} [IsEmpty S'.surface.carrier] (M : ExtendedBordismB S' S)

include hp hA hθ in
/-- Every interior link of the other part of the library in a filling gives the vector of a framed link. -/
theorem exists_mk_eq_vector_withLink
    (L : Canon.FramedLink (Canon.collarModel 2) (fillingWeighted M).bordism.carrier) (hL) :
    ∃ K : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier,
      WRT.stateSpaceEquiv hp hA hθ S (WRT.StateSpace.mk p A M K) =
        Canon.bhmvSpace.vector θ ((fillingWeighted M).withLink L hL) := by
  let L₀ : Canon.FramedLink (Canon.collarModel 2) M.toBordismB.toOther.carrier := L
  have hL' : IsInterior L₀ := fun y hy => by
    obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hy
    exact hL i t
  obtain ⟨K', hK'⟩ := Quotient.exists_rep (linkClass L₀)
  obtain ⟨K, hK⟩ := M.toBordismB.exists_framedLink_eq_preimage K'
  refine ⟨K, (WRT.stateSpaceEquiv_mk hp hA hθ M K).trans (WRT.vector_congr hp hA hθ ?_).symm⟩
  exact (fillingWeighted M).isEquivalent_withLink
    (M.toBordismB.isIsotopic_toOtherLink hK hL' hK'.symm) hL fun i t =>
      M.toBordismB.isInterior_toOtherLink K _
        ((M.toBordismB.toOtherLink K).proj_band_mem_image i t)

include hp hA hθ in
/-- **The spans of the links of a filling correspond.** -/
theorem linkSpan_fillingWeighted :
    Canon.bhmvSpace.linkSpan θ (fillingWeighted M) =
      (Submodule.span ℂ (range fun K : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier =>
        WRT.StateSpace.mk p A M K)).map
        (WRT.stateSpaceEquiv hp hA hθ S).toLinearMap := by
  rw [Submodule.map_span, ← range_comp, Canon.bhmvSpace.linkSpan]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;> rintro _ ⟨u, rfl⟩
  · obtain ⟨K, hK⟩ := exists_mk_eq_vector_withLink hp hA hθ M u.1 u.2
    exact Submodule.subset_span ⟨K, hK⟩
  · exact Submodule.subset_span ⟨⟨M.toBordismB.toOtherLink u, fun i t =>
      M.toBordismB.isInterior_toOtherLink u _
        ((M.toBordismB.toOtherLink u).proj_band_mem_image i t)⟩,
      (WRT.stateSpaceEquiv_mk hp hA hθ M u).symm⟩

end Export
