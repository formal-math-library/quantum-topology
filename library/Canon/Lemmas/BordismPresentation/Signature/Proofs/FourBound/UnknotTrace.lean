/-
The traces of the unit circle with framing plus or minus one.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.TraceNearness
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnknotSurgery

/-!
# Traces of the unit circle

Surgery on the unit circle with framing `±1` gives the sphere.  The class of its trace against the
ball does not depend, modulo twist classes, on the tubes and the identification with the sphere.

## Main results

* `BordismPresentation.Signature.exists_unknotGluing`.
* `BordismPresentation.Signature.delta_unknotTrace_sub_mem_twistClasses`.
-/

open scoped Manifold ContDiff
open Set Function Canon Canon.CircleSurgery
open Canon.Link.IsOpenTubeFamily (sphereTube)

noncomputable section

namespace BordismPresentation.Signature

open Filling

/-- Surgery on oriented tubes of the unit circle with framing `±1` gives the sphere. -/
theorem exists_unknotGluing (b : Bool) :
    ∃ (C : Fin (Link.unlink 1).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (σ : Fin (Link.unlink 1).numComponents → Circle × ℂ →
          (BordismB.ClosedOrientedManifold.sphere 3).carrier)
      (p : (BordismB.ClosedOrientedManifold.sphere 3).carrier →
          (BordismB.ClosedOrientedManifold.sphere 3).carrier),
      (Link.unlink 1).HasTubeFramings C (fun _ => twistFraming b) ∧
        IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
            (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation (sphereTube C) σ
          p := by
  obtain ⟨T, ψ, t, hT, g₀⟩ := isIntegralSurgery_unlink_one b
  obtain ⟨C, s, hC', g, hl⟩ := g₀.exists_oriented hT
  refine ⟨C, fun i => Link.onSolidTorus (s i), ψ, hC', ?_⟩
  rw [orientation_toOther_sphere]
  exact g.isFramedSurgeryGluing hl

/-- Modulo twist classes the trace of the unit circle has one class for each framing. -/
theorem delta_unknotTrace_sub_mem_twistClasses {f : Fin (Link.unlink 1).numComponents → ℤ}
    {C C' : Fin (Link.unlink 1).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {σ σ' : Fin (Link.unlink 1).numComponents → Circle × ℂ →
        (BordismB.ClosedOrientedManifold.sphere 3).carrier}
    {p p' : (BordismB.ClosedOrientedManifold.sphere 3).carrier →
        (BordismB.ClosedOrientedManifold.sphere 3).carrier}
        (hC : (Link.unlink 1).HasTubeFramings C f)
    (hC' : (Link.unlink 1).HasTubeFramings C' f)
    (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
        (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation (sphereTube C) σ p)
    (g' : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
        (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation (sphereTube C')
      σ' p') :
    (traceFilling g).delta ball - (traceFilling g').delta ball ∈ twistClasses := by
  obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply (Link.unlink 1) f
  let L : SpatialFramedLink := ⟨Link.unlink 1, v, hv⟩
  have hL : L.framingNumber = f := funext hn
  have h : IsNear twistClasses (traceFilling g) (traceFilling g') :=
    isNear_traceFilling_of_isIsotopicUnoriented le_rfl
      (SpatialFramedLink.isIsotopicUnoriented_refl L) (T := C) (T' := C')
      (by rw [hL]; exact hC) (by rw [hL]; exact hC') g g'
  have hmem := h.delta_map_mem (traceFilling g') (fun φ hφ => by
    rw [delta_map_self_eq _ ball φ hφ, delta_symm]
    exact twistClasses.neg_mem (delta_map_mem_twistClasses φ hφ))
    (Diffeomorph.refl (𝓡 3) _ ∞) (Manifold.Orientation.Preserves.id _)
  rw [delta_congr_left (mapReflIso _)] at hmem
  rwa [← delta_add (traceFilling g) (traceFilling g') ball, add_sub_cancel_right]

end BordismPresentation.Signature

end
