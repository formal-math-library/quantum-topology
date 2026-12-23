/-
The linear map from the skein module of a filling to the state space of its boundary.
-/
import Canon.Bridge.Proofs.BHMV.HandlebodyClause
import Canon.Bridge.Proofs.BHMV.SkeinModuleOfBands
import Canon.Bridge.Proofs.Export.TQFT.LinkVectors
import Canon.Bridge.Proofs.Skein.InverseInterior
import Canon.Bridge.Proofs.Skein.InverseUnion
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.SurgeryAxiom

/-!
# Skein vectors of a filling

The vector of a connected or disconnected filling with a framed link depends linearly on the class
of the link in the skein module of the filling: the skein module, read on cores and widths in the
other part of the library, has the skein vectors of that library.

## Main results

* `Export.exists_skeinModule_toStateSpace`
-/

open scoped Manifold ContDiff
open Set Function BordismB Skein Skein.OtherBridge

noncomputable section

namespace Export

/-- The vectors of a filling with framed links come from one linear map on its skein module. -/
theorem exists_skeinModule_toStateSpace {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {S S' : BordismB.ExtendedSurface}
    [IsEmpty S'.surface.carrier] (M : ExtendedBordismB S' S) :
    ∃ q : SkeinModule M.toBordismB.orientation ℂ A →ₗ[ℂ] WRT.StateSpace p A S,
      ∀ K : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier,
        q (SkeinModule.mk M.toBordismB.orientation ℂ A K) = WRT.StateSpace.mk p A M K := by
  obtain ⟨θ, hθ⟩ := Classical.axiom_of_choice fun W =>
    ((Canon.exists_bhmv_tqft_proved p hp A hA).1 W).exists
  have hinv : ∀ W W' : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty,
      W.IsEquivalent W' → θ W = θ W' := fun _ _ hW => WRT.thetaValue_congr hp hA hθ hW
  obtain ⟨q, hq⟩ := (fillingWeighted M).exists_skeinVector hθ hinv fun B _ =>
    (B.exists_pairFunctional hp hA).imp fun _ hΦ => hΦ.1
  obtain ⟨G, hG⟩ := exists_hom_diffeomorph_of_inverse M.toBordismB.orientation (by simp) ℂ A
    (fun _ _ _ h => exists_isKauffmanTriple_isInterior_of_isSkeinTriple _ h)
    (fun _ _ h => by
      obtain ⟨L, L', hL, e, e', hi, hi'⟩ := exists_isTrivialCircleExtension h
      exact ⟨L, L', hL, ⟨hi, hi'⟩, e, e'⟩)
    M.toBordismB.toOtherDiffeomorph M.toBordismB.isOrientationPreserving_toOtherDiffeomorph
  refine ⟨(WRT.stateSpaceEquiv hp hA hθ S).symm.toLinearMap.comp (q.comp G), fun K => ?_⟩
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  erw [LinearMap.comp_apply, hG n b hb K hK]
  exact (hq _ (band_proj_mem_interior M _)).trans
    (vector_withLink_bandLink hp hA hθ M hb K hK _)

end Export
