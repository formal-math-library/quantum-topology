/-
The skein module of a bordism and the handlebodies, for the clause on handlebodies of the field
theory.
-/
import Canon.Bridge.Proofs.BHMV.SkeinModuleOfBands
import Canon.Bridge.Proofs.Skein.InverseInterior
import Canon.Bridge.Proofs.Skein.InverseUnion
import Canon.Bridge.Proofs.Bordism.CopyOrientation
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting

/-!
# Skein modules of bordisms that are handlebodies

The manifold of a bordism of surfaces is a handlebody in one library when it is in the other, and
its skein module maps to the skein module of the bordism in the other part of the library by cores and
widths of bands.

## Main results

* `BordismB.isHandlebody_toOther`: the handlebodies agree.
* `BordismB.exists_hom_toOther_skeinModule`: the map of skein modules.
-/

open Skein
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {S T : ClosedOrientedManifold 2}

/-- A bordism whose manifold is a handlebody is one in the other part of the library. -/
theorem isHandlebody_toOther (W : BordismB S T) {g : ℕ}
    (h : Nonempty (W.carrier ≃ₜ Manifold3.handlebody g)) :
    Canon.IsHandlebody g W.toOther.carrier := by
  obtain ⟨e⟩ := h
  obtain ⟨d⟩ := Bridge.nonempty_handlebody_homeomorph_standardHandlebody g
  exact ⟨W.toOtherDiffeomorph.toHomeomorph.symm.trans (e.trans d)⟩

/-- **The skein module of a bordism** maps to that of its copy in the other part of the library, a link of
bands going to their cores and widths. -/
theorem exists_hom_toOther_skeinModule (W : BordismB S T) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ G : SkeinModule W.orientation R A →ₗ[R] Canon.SkeinModule W.toOther.orientation R A,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → W.carrier) (hb : IsBandFamily (𝓡∂ (2 + 1)) b)
        (K : FramedLink (𝓡∂ (2 + 1)) W.carrier), (K : Set W.carrier) = bandSet b →
        G (SkeinModule.mk W.orientation R A K) = Canon.SkeinModule.mk W.toOther.orientation R A
          (OtherBridge.bandLink
            (OtherBridge.isBandGerm_comp_diffeomorph hb.isBandGerm W.toOtherDiffeomorph)) :=
  OtherBridge.exists_hom_diffeomorph_of_inverse W.orientation (by simp) R A
    (fun _ _ _ h => OtherBridge.exists_isKauffmanTriple_isInterior_of_isSkeinTriple _ h)
    (fun _ _ h => by
      obtain ⟨L, L', hL, e, e', hi, hi'⟩ := OtherBridge.exists_isTrivialCircleExtension h
      exact ⟨L, L', hL, ⟨hi, hi'⟩, e, e'⟩)
    W.toOtherDiffeomorph W.isOrientationPreserving_toOtherDiffeomorph

end BordismB

end
