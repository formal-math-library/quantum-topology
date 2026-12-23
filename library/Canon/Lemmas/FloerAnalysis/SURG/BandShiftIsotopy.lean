/-
Twists that move with a parameter.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.SURG.BandShift
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# Moving the turns of a twist

A twist in a band whose shift depends smoothly on a parameter is smooth in point and parameter
together.  So an isotopy of circles, twisted by the moving twists, is an isotopy of circles as
long as it avoids the marked points.

## Main results

* `FloerAnalysis.Isotopy.IsBand.contMDiff_bandShift_prod`.
* `FloerAnalysis.Isotopy.IsBand.isSmoothCircleIsotopy_bandShift`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace FloerAnalysis.Isotopy.IsBand

open Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
  (hG : IsBand G) {δ : ℝ} {σ : ℝ → ℝ → ℝ} (hσ : ContDiff ℝ ∞ (uncurry σ))
  (hshift : ∀ t, IsShift δ (σ t))

include hG hσ hshift

/-- The twist is smooth in the point and the parameter of the shift together. -/
theorem contMDiff_bandShift_prod [T2Space S] :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × S => bandShift G (σ p.1) p.2 := by
  rintro ⟨t, x⟩
  by_cases hx : x ∈ G '' (univ ×ˢ Icc (-δ) δ)
  · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
    have hp1 : |p.2| < 1 := (abs_le.2 hp).trans_lt (hshift t).lt_one
    have hd := hG.isLocalDiffeomorphAt p hp1
    set V := hd.localInverse.source ∩
      hd.localInverse ⁻¹' (univ ×ˢ Ioo (-1 : ℝ) 1) with hV
    have hVo : IsOpen V := hd.contmdiffOn_localInverse.continuousOn.isOpen_inter_preimage
      hd.localInverse_open_source (isOpen_univ.prod isOpen_Ioo)
    have hpV : G p ∈ V := by
      refine ⟨hd.localInverse_mem_source, ?_⟩
      have e : hd.localInverse (G p) = p :=
        hd.localInverse_eqOn_left hd.localInverse_mem_target
      rw [mem_preimage, e]
      exact ⟨mem_univ _, abs_lt.1 hp1⟩
    have hshear : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        fun q : ℝ × (ℝ × ℝ) => (q.2.1 + σ q.1 q.2.2, q.2.2) :=
      (((contDiff_fst.comp contDiff_snd).add (hσ.comp
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))).prodMk
          (contDiff_snd.comp contDiff_snd)).contMDiff
    have hinv : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × (ℝ × ℝ)) ∞
        (fun q : ℝ × S => (q.1, hd.localInverse q.2)) (univ ×ˢ V) :=
      contMDiffOn_fst.prodMk_space
        ((hd.contmdiffOn_localInverse.mono inter_subset_left).comp contMDiffOn_snd
          fun q hq => hq.2)
    refine (((hG.contMDiff.comp hshear).comp_contMDiffOn hinv).congr fun q hq => ?_).contMDiffAt
      ((isOpen_univ.prod hVo).mem_nhds ⟨mem_univ _, hpV⟩)
    conv_lhs => rw [← hd.localInverse_right_inv hq.2.1]
    exact hG.bandShift_apply (σ q.1) (abs_lt.2 hq.2.2.2)
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hG.isClosed_image_middle.isOpen_compl.preimage continuous_snd).mem_nhds
      (show (t, x).2 ∈ (G '' (univ ×ˢ Icc (-δ) δ))ᶜ from hx)] with q hq
    exact hG.bandShift_eq_self (hshift q.1) fun r hr hrq =>
      hq ⟨r, ⟨mem_univ _, abs_le.1 hr.le⟩, hrq⟩

/-- **A twisted isotopy**: disjoint circles moved by an isotopy and twisted by moving twists give
an isotopy, as long as they avoid the marked points. -/
theorem isSmoothCircleIsotopy_bandShift [RiemannSurface S] {avoid : Set S} {n : ℕ}
    {F : Fin n → ℝ × Circle → S}
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (F i))
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u => F i (t, u))
    (hdis : ∀ t ∈ Icc (0 : ℝ) 1,
      Pairwise fun i j => Disjoint (range fun u => F i (t, u)) (range fun u => F j (t, u)))
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i u, bandShift G (σ t) (F i (t, u)) ∉ avoid) :
    IsSmoothCircleIsotopy avoid (fun i u => bandShift G (σ 0) (F i (0, u)))
      fun i u => bandShift G (σ 1) (F i (1, u)) := by
  refine ⟨fun i p => bandShift G (σ p.1) (F i p), fun i =>
    (hG.contMDiff_bandShift_prod hσ hshift).comp (contMDiff_fst.prodMk (hF i)), rfl, rfl,
    fun t ht => ⟨fun i => ⟨(hemb t ht i).diffeomorph_comp (hG.shiftDiffeomorph (hshift t)), ?_⟩,
      fun i j hij => ?_⟩⟩
  · rw [disjoint_left]
    rintro _ ⟨u, rfl⟩
    exact havoid t ht i u
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 (hdis t ht hij) ⟨u, rfl⟩
      ⟨v, (hG.shiftDiffeomorph (hshift t)).injective hv⟩

end FloerAnalysis.Isotopy.IsBand

end
