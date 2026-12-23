import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.HandleGeneration
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.SurfaceCoframe

/-!
# Equivalent reframings of one oriented surface

Equivalent framed surfaces of the same oriented surface differ, up to homotopy of coframings, by
an orientation-preserving diffeomorphism of that surface with compact support.

## Main definitions

* `CobordismLow.FramedSurface.coframeIn S O`: the coframing of `S` on the space of `O`.

## Main results

* `CobordismLow.FramedSurface.IsEquivalent.exists_diffeomorph`
-/

open Set Function Bundle
open scoped Manifold ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

/-- The coordinates in the framing of `S` of the tangent vectors of an oriented surface `O` with
the same points. -/
def coframeIn (S : FramedSurface) (O : Canon.SignedSubmanifold ℤˣ 2 SurfaceSpace) :
    TangentBundle (𝓡 2) O.Space → ℂ := fun w ↦
  frameCoord (S.frame (O.incl w.proj)) (O.tangentMap w.proj w.2)

/-- On its own space the coframing is the one of the surface. -/
theorem coframeIn_orientation (S : FramedSurface) : S.coframeIn S.orientation = S.coframe :=
  rfl

variable {S T : FramedSurface}

/-- Equivalent framings of one oriented surface, compact over compact parts of the plane, differ
up to homotopy by an orientation-preserving diffeomorphism with compact support. -/
theorem IsEquivalent.exists_diffeomorph {O : Canon.SignedSubmanifold ℤˣ 2 SurfaceSpace}
    (hS : S.orientation = O) (hT : T.orientation = O) (h : S.IsEquivalent T)
    (hc : ∀ K, IsCompact K → IsCompact (O.carrier ∩ heightTime ⁻¹' K)) :
    ∃ φ : O.Space ≃ₘ⟮𝓡 2, 𝓡 2⟯ O.Space,
      Canon.IsOrientationPreserving O.orientation O.orientation φ ∧
      HasCompactSupportIn univ φ ∧
      CoframesHomotopic (S.coframeIn O) (T.coframeIn O ∘ tangentMap (𝓡 2) (𝓡 2) φ) := by
  subst hS
  obtain ⟨φ, ψ, hφ, hψ, hψφ, hφψ, hfix, ho, hhom⟩ := h.exists_coframesHomotopic hc
  rw [← coframeIn_orientation T] at hhom
  generalize T.orientation = Q at φ ψ hφ hψ hψφ hφψ hfix ho hhom hT
  subst hT
  obtain ⟨K, hK, hfix⟩ := hfix
  refine ⟨{ toFun := φ, invFun := ψ, left_inv := hψφ, right_inv := hφψ,
            contMDiff_toFun := hφ, contMDiff_invFun := hψ }, ho, ?_, ?_⟩
  · refine ⟨S.orientation.incl ⁻¹' (S.orientation.carrier ∩ heightTime ⁻¹' K),
      S.orientation.isEmbedding_incl.isInducing.isCompact_preimage' (hc K hK)
        (inter_subset_left.trans S.orientation.range_incl.symm.subset), subset_univ _,
      fun p hp ↦ S.orientation.incl_injective (hfix p fun h' ↦ hp ⟨S.orientation.incl_mem p, h'⟩)⟩
  · rw [coframeIn_orientation]
    exact hhom

end FramedSurface

end CobordismLow
