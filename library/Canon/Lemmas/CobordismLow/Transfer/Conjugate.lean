import Canon.Lemmas.CobordismLow.FramedMap
import Canon.Lemmas.CobordismLow.Glue

/-!
# Framed maps are local; equivalences carried along framed maps

Being a framed map is local on both surfaces. A framed diffeomorphism relative to the outside of
a part of the plane is carried by framed isomorphisms which keep heights and times, and agree
there, to one between their targets.

## Main results

* `CobordismLow.FramedSurface.isFramedMap_of_local`: being a framed map is local.
* `CobordismLow.FramedSurface.IsFramedDiffeo.conjugate`: a framed diffeomorphism carried along
  framed isomorphisms.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

variable {S T S' T' : FramedSurface} {K : Set (ℝ × ℝ)} {f g P Q P' Q' : SurfaceSpace → SurfaceSpace}

/-- A map between framed surfaces which near each point of the source is a framed map of surfaces
agreeing with these is a framed map. -/
theorem isFramedMap_of_local
    (h : ∀ p ∈ S.carrier, ∃ U V : Set SurfaceSpace, ∃ S₁ T₁ : FramedSurface, ∃ f₁,
      IsOpen U ∧ p ∈ U ∧ AgreeOn U S S₁ ∧ f p ∈ V ∧ AgreeOn V T T₁ ∧
        EqOn f f₁ (S.carrier ∩ U) ∧ IsFramedMap f₁ S₁ T₁) :
    IsFramedMap f S T := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp i ↦ ?_⟩ <;>
    obtain ⟨U, V, S₁, T₁, f₁, hU, hpU, hS, hfV, hT, he, hf⟩ := h p hp
  · exact (hT _ hfV).1.2 (he ⟨hp, hpU⟩ ▸ hf.mapsTo ((hS p hpU).1.1 hp))
  all_goals
    have hev : f =ᶠ[𝓝[S.carrier] p] f₁ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hpU)] with q hq hqU
      exact he ⟨hq, hqU⟩
    have hset : S.carrier =ᶠ[𝓝 p] S₁.carrier :=
      eventuallyEq_set.2 (hS.eventually_mem_iff hU hpU)
  · exact ((hf.contDiffOn p ((hS p hpU).1.1 hp)).congr_set hset.symm
      ).congr_of_eventuallyEq_of_mem hev hp
  · rw [hev.fderivWithin_eq (he ⟨hp, hpU⟩), fderivWithin_congr_set hset, (hS p hpU).2,
      hf.fderivWithin_frame ((hS p hpU).1.1 hp), he ⟨hp, hpU⟩,
      (hT _ (he ⟨hp, hpU⟩ ▸ hfV)).2]

/-- A framed diffeomorphism relative to the outside of `K` is carried along framed isomorphisms
`P` of the source and `P'` of the target which keep heights and times and agree outside `K`. -/
theorem IsFramedDiffeo.conjugate (h : IsFramedDiffeo K S S' f g) (hP : IsFramedMap P S T)
    (hQ : IsFramedMap Q T S) (hPQ : InvOn Q P S.carrier T.carrier) (hP' : IsFramedMap P' S' T')
    (hQ' : IsFramedMap Q' T' S') (hPQ' : InvOn Q' P' S'.carrier T'.carrier)
    (hht : ∀ p ∈ T.carrier, heightTime (Q p) = heightTime p)
    (hht' : ∀ p ∈ T'.carrier, heightTime (Q' p) = heightTime p)
    (he : ∀ p ∈ S.carrier, heightTime p ∉ K → P p = P' p) :
    IsFramedDiffeo K T T' (P' ∘ f ∘ Q) (P ∘ g ∘ Q') := by
  obtain ⟨⟨hf, hg, hgf⟩, ⟨hfs, hgs⟩, ⟨hfix, hfix'⟩, H, ⟨hHc, hHs, hHt, hHe⟩, h0, h1⟩ := h
  have hf' : MapsTo (P' ∘ f ∘ Q) T.carrier T'.carrier := hP'.mapsTo.comp (hf.comp hQ.mapsTo)
  refine ⟨⟨hf', hP.mapsTo.comp (hg.comp hQ'.mapsTo), ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩⟩,
    ⟨hP'.contDiffOn.comp (hfs.comp hQ.contDiffOn hQ.mapsTo) (hf.comp hQ.mapsTo),
      hP.contDiffOn.comp (hgs.comp hQ'.contDiffOn hQ'.mapsTo) (hg.comp hQ'.mapsTo)⟩,
    ⟨fun q hq hqK ↦ ?_, fun q hq hqK ↦ ?_⟩,
    fun τ q i ↦ fderivWithin ℝ P' S'.carrier (Q' q) (H τ (Q' q) i),
    ⟨?_, fun τ ↦ ?_, fun τ q hq ↦ ?_, fun τ q hq hqK ↦ ?_⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · simp only [Function.comp_apply]
    rw [hPQ'.1 (hf (hQ.mapsTo hq)), hgf.1 (hQ.mapsTo hq), hPQ.2 hq]
  · simp only [Function.comp_apply]
    rw [hPQ.1 (hg (hQ'.mapsTo hq)), hgf.2 (hQ'.mapsTo hq), hPQ'.2 hq]
  · simp only [Function.comp_apply]
    have hK : heightTime (Q q) ∉ K := by rwa [hht q hq]
    rw [hfix _ (hQ.mapsTo hq) hK, ← he _ (hQ.mapsTo hq) hK, hPQ.2 hq]
  · simp only [Function.comp_apply]
    have hK : heightTime (Q' q) ∉ K := by rwa [hht' q hq]
    have e := hfix' _ (hQ'.mapsTo hq) hK
    rw [e, he _ (by simpa only [e] using hg (hQ'.mapsTo hq)) hK, hPQ'.2 hq]
  · have hpair : ContinuousOn (fun x : ℝ × SurfaceSpace ↦ H x.1 (Q' x.2))
        (univ ×ˢ T'.carrier) :=
      hHc.comp (continuousOn_fst.prodMk (hQ'.contDiffOn.continuousOn.comp continuousOn_snd
        fun x hx ↦ hx.2)) fun x hx ↦ ⟨trivial, hQ'.mapsTo hx.2⟩
    refine continuousOn_pi.2 fun i ↦ ((S'.isSubmanifold.contDiffOn_fderivWithin_apply
      hP'.contDiffOn).continuousOn.comp
        (f := fun x : ℝ × SurfaceSpace ↦ (Q' x.2, H x.1 (Q' x.2) i))
        ((hQ'.contDiffOn.continuousOn.comp continuousOn_snd fun x hx ↦ hx.2).prodMk
          ((continuous_apply i).comp_continuousOn hpair))
        fun x hx ↦ (hHt x.1 _ (hQ'.mapsTo hx.2)).mem_tangentPairs i)
  · refine contDiffOn_pi.2 fun i ↦ (S'.isSubmanifold.contDiffOn_fderivWithin_apply
      hP'.contDiffOn).comp (f := fun q : SurfaceSpace ↦ (Q' q, H τ (Q' q) i))
        (hQ'.contDiffOn.prodMk ((contDiffOn_pi.1 (hHs τ) i).comp hQ'.contDiffOn hQ'.mapsTo))
        fun q hq ↦ (hHt τ _ (hQ'.mapsTo hq)).mem_tangentPairs i
  · have e := (hHt τ _ (hQ'.mapsTo hq)).map_of_leftInvOn (S' := T'.carrier)
      (hP'.differentiableWithinAt (hQ'.mapsTo hq))
      (by rw [hPQ'.2 hq]; exact hQ'.differentiableWithinAt hq) hP'.mapsTo hPQ'.1
    rwa [hPQ'.2 hq] at e
  · funext i
    change fderivWithin ℝ P' S'.carrier (Q' q) (H τ (Q' q) i) = _
    rw [hHe τ _ (hQ'.mapsTo hq) (by rwa [hht' q hq]), hP'.fderivWithin_frame (hQ'.mapsTo hq),
      hPQ'.2 hq]
  · funext i
    have hp := hg (hQ'.mapsTo hq)
    have ht : P (g (Q' q)) ∈ T.carrier := hP.mapsTo hp
    have hw := (T.isTangentFrame _ ht).2.2 i
    have hd : DifferentiableWithinAt ℝ (f ∘ Q) T.carrier (P (g (Q' q))) :=
      (hfs.comp hQ.contDiffOn hQ.mapsTo _ ht).differentiableWithinAt (by simp)
    simp only [pushFrame, Function.comp_apply]
    rw [show P' ∘ f ∘ Q = P' ∘ (f ∘ Q) from rfl,
      fderivWithin_comp_apply (g := P') (f := f ∘ Q)
        (hP'.differentiableWithinAt (hf (hQ.mapsTo ht))) hd (hf.comp hQ.mapsTo) hw,
      fderivWithin_comp_apply (g := f) (f := Q)
        ((hfs _ (hQ.mapsTo ht)).differentiableWithinAt (by simp))
        (hQ.differentiableWithinAt ht) hQ.mapsTo hw, hQ.fderivWithin_frame ht]
    simp only [Function.comp_apply, hPQ.1 hp, hgf.2 (hQ'.mapsTo hq)]
    rw [h0 _ (hQ'.mapsTo hq)]
    rfl
  · funext i
    change fderivWithin ℝ P' S'.carrier (Q' q) (H 1 (Q' q) i) = _
    rw [h1 _ (hQ'.mapsTo hq), hP'.fderivWithin_frame (hQ'.mapsTo hq), hPQ'.2 hq]

end FramedSurface

end CobordismLow
