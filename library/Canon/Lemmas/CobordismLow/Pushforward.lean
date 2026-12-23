import Canon.CobordismLow.Framed.TwoBordism
import Canon.Lemmas.CobordismLow.Glue

/-!
# Framings carried along diffeomorphisms of carriers

A diffeomorphism from the carrier of a framed surface onto a submanifold carries the framing to
one of that submanifold. When it fixes the points over the outside of a compact part of the plane,
the new framed surface is equivalent to the old one.

## Main definitions

* `CobordismLow.FramedSurface.pushforward`: the framed surface on the new carrier.

## Main results

* `CobordismLow.FramedSurface.isEquivalent_pushforward`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

variable (S : FramedSurface) {C : Set SurfaceSpace} {f g : SurfaceSpace → SurfaceSpace}

open scoped Classical in
/-- The submanifold `C` framed by carrying the framing of `S` along a diffeomorphism. -/
def pushforward (hC : IsSubmanifold 2 C) (hf : MapsTo f S.carrier C) (hg : MapsTo g C S.carrier)
    (hfg : InvOn g f S.carrier C) (hfs : ContDiffOn ℝ ∞ f S.carrier)
    (hgs : ContDiffOn ℝ ∞ g C) : FramedSurface where
  carrier := C
  frame p := if p ∈ C then S.pushFrame f g p else 0
  isSubmanifold := hC
  contDiffOn_frame := by
    refine ContDiffOn.congr (f := fun p ↦ S.pushFrame f g p) ?_ fun p hp ↦ if_pos hp
    refine contDiffOn_pi.2 fun i ↦ ?_
    exact (S.isSubmanifold.contDiffOn_fderivWithin_apply hfs).comp
      (f := fun p : SurfaceSpace ↦ (g p, S.frame (g p) i))
      (hgs.prodMk ((contDiffOn_pi.1 S.contDiffOn_frame i).comp hgs hg))
      fun p hp ↦ S.frame_mem_tangentPairs (hg hp) i
  isTangentFrame p hp := by
    rw [if_pos hp]
    have h := (S.isTangentFrame _ (hg hp)).map_of_leftInvOn
      ((hfs _ (hg hp)).differentiableWithinAt (by simp))
      (by rw [hfg.2 hp]; exact (hgs _ hp).differentiableWithinAt (by simp)) hf hfg.1
    rwa [hfg.2 hp] at h
  frame_eq_zero p hp := if_neg hp

variable {S} (hC : IsSubmanifold 2 C) (hf : MapsTo f S.carrier C) (hg : MapsTo g C S.carrier)
  (hfg : InvOn g f S.carrier C) (hfs : ContDiffOn ℝ ∞ f S.carrier) (hgs : ContDiffOn ℝ ∞ g C)

/-- Where the diffeomorphism fixes the points over the outside of a closed set of the plane, the
new framed surface agrees with the old one. -/
theorem agreeOn_pushforward {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    (hfix : ∀ p ∈ S.carrier, heightTime p ∉ K → f p = p)
    (hfix' : ∀ p ∈ C, heightTime p ∉ K → g p = p) :
    AgreeOn (heightTime ⁻¹' Kᶜ) (S.pushforward hC hf hg hfg hfs hgs) S := by
  have hmem : ∀ q ∈ heightTime ⁻¹' Kᶜ, q ∈ C ↔ q ∈ S.carrier := fun q hq ↦
    ⟨fun h ↦ hfix' q h hq ▸ hg h, fun h ↦ hfix q h hq ▸ hf h⟩
  refine agreeOn_of_eqOn hmem fun q hq hqC ↦ ?_
  rw [show (S.pushforward hC hf hg hfg hfs hgs).frame q = S.pushFrame f g q from if_pos hqC]
  funext i
  have hev : f =ᶠ[𝓝[S.carrier] q] id := by
    filter_upwards
        [nhdsWithin_le_nhds ((hK.isOpen_compl.preimage continuous_heightTime).mem_nhds hq),
      self_mem_nhdsWithin] with p hp hpS using hfix p hpS hp
  simp only [pushFrame, hfix' q hqC hq]
  exact fderivWithin_apply_of_eventuallyEq_id hev (hfix q ((hmem q hq).1 hqC) hq)
    ((S.isTangentFrame q ((hmem q hq).1 hqC)).2.2 i)

/-- A framed surface is equivalent to its image under a diffeomorphism that fixes the points over
the outside of a compact part of the plane. -/
theorem isEquivalent_pushforward {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hfix : ∀ p ∈ S.carrier, heightTime p ∉ K → f p = p)
    (hfix' : ∀ p ∈ C, heightTime p ∉ K → g p = p) :
    S.IsEquivalent (S.pushforward hC hf hg hfg hfs hgs) :=
  ⟨K, hK, f, g, ⟨hf, hg, hfg⟩, ⟨hfs, hgs⟩, ⟨hfix, hfix'⟩,
    fun _ ↦ (S.pushforward hC hf hg hfg hfs hgs).frame,
    ⟨(S.pushforward hC hf hg hfg hfs hgs).continuousOn_frame.comp continuousOn_snd fun _ h ↦ h.2,
      fun _ ↦ (S.pushforward hC hf hg hfg hfs hgs).contDiffOn_frame,
      fun _ ↦ (S.pushforward hC hf hg hfg hfs hgs).isTangentFrame, fun _ _ _ _ ↦ rfl⟩,
    fun _ hp ↦ if_pos hp, fun _ _ ↦ rfl⟩

end FramedSurface

end CobordismLow
