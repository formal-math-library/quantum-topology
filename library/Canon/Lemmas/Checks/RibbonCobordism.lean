/-
Ribbon concordances as knot cobordisms without local maxima.
-/
import Canon.Lemmas.Checks.CobordismReversal
import Canon.Lemmas.Checks.RibbonConcordance
import Canon.Lemmas.Surface.PlanarType

/-!
# Ribbon concordances as knot cobordisms

A ribbon concordance between knots of the 3-sphere with `b` saddles sweeps a knot cobordism of
genus zero whose height is a Morse function without local maxima.  Turned upside down it has
exactly `b` local maxima.

## Main results

* `Checks.RibbonConcordance.exists_sphereCobordism`
-/

open Set Filter Topology Metric Knot
open scoped ContDiff Manifold

noncomputable section

namespace Checks.RibbonConcordance

/-- The height has a local minimum on the surface of a concordance exactly when it has one on the
parameter plane. -/
theorem isLocalMinOn_snd_range_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k₀ k₁ : Link 𝓘(ℝ, E) E 1} {G : ℝ × ℝ → E × ℝ} (h : IsConcordance k₀ k₁ G) (r : ℝ × ℝ) :
    IsLocalMinOn Prod.snd (range G) (G r) ↔ IsLocalMin (fun p => (G p).2) r := by
  have hmap : map G (𝓝 r) = 𝓝[range G] (G r) := by
    refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨h.contDiff.continuous.tendsto r,
      Eventually.of_forall fun x => ⟨x, rfl⟩⟩) fun s hs => ?_
    obtain ⟨N, hN, hNo, hrN⟩ := _root_.mem_nhds_iff.1 (mem_map.1 hs)
    obtain ⟨U, hU, hUeq⟩ := h.exists_isOpen_image_range hNo
    have hrU : G r ∈ range G ∩ U := hUeq ▸ ⟨r, hrN, rfl⟩
    refine mem_nhdsWithin.2 ⟨U, hU, hrU.2, fun y hy => ?_⟩
    obtain ⟨w, hw, rfl⟩ : y ∈ G '' N := by rw [hUeq]; exact ⟨hy.2, hy.1⟩
    exact hN hw
  unfold IsLocalMinOn IsLocalMin IsMinFilter
  rw [← hmap, eventually_map]

variable {K₀ K₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ}

/-- **A ribbon concordance as a knot cobordism.**  A ribbon concordance with `b` saddles sweeps a
knot cobordism of genus zero with a Morse height without local maxima; turned upside down it has
exactly `b` local maxima. -/
theorem exists_sphereCobordism {b : ℕ} (h : IsRibbonConcordanceWith K₀ K₁ F b) :
    ∃ S : SphereCobordism K₀ K₁, S.carrier = range (coeSphereMap F) ∧ S.HasGenus 0 ∧
      S.IsMorse ∧ S.maxima = ∅ ∧ (CobordismReversal.reverse S).maxima.encard = b := by
  obtain ⟨hc, hnd, hmax, -⟩ := isRibbonConcordanceWith_iff.1 h
  have hG := hc.coeSphere
  let S : SphereCobordism K₀ K₁ :=
    { carrier := range (coeSphereMap F)
      coframe := annulusCoframe (coeSphereMap F)
      norm_eq_one' := fun _ hp => norm_of_mem_range_coeSphereMap hp
      exists_chart' := fun _ hp => hG.exists_isPositiveChart hp
      isCompact' := hG.isCompact_slab
      bottom' := by
        obtain ⟨ε, hε, hb, -⟩ := hG.exists_surface_ends
        refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, (hb t ht).2⟩⟩
        rw [← Link.carrier_coeSphere]
        exact (hb t ht).1 x
      top' := by
        obtain ⟨ε, hε, -, ht'⟩ := hG.exists_surface_ends
        refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, (ht' t ht).2⟩⟩
        rw [← Link.carrier_coeSphere]
        exact (ht' t ht).1 x }
  refine ⟨S, rfl, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e⟩ := hG.nonempty_homeomorph_slab
    exact Surface.isOfType_cylinder.of_homeomorph e
  · refine (SphereCobordism.isMorse_iff _).2 fun V φ hφ q hq hcrit => ?_
    refine hG.injective_fderiv_fderiv_snd_comp hnd
      (hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)) ?_ (hφ.injective_fderiv hq) hcrit
    filter_upwards [hφ.isOpen.mem_nhds hq] with x hx
    exact hφ.mapsTo hx
  · refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨r, rfl⟩, -, -, hr⟩
    exact hmax r ((hG.isLocalMaxOn_snd_range_iff r).1 hr)
  · have hset : {p ∈ S.carrier | 0 < p.2 ∧ p.2 < 1 ∧ IsLocalMinOn Prod.snd S.carrier p} =
        Prod.map Subtype.val id '' (F '' {r | IsLocalMin (fun q => (F q).2) r}) := by
      ext p
      constructor
      · rintro ⟨⟨r, rfl⟩, -, -, hr⟩
        exact ⟨F r, ⟨r, (isLocalMinOn_snd_range_iff hG r).1 hr, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        have hr' : IsLocalMin (fun q => (F q).2) r := hr
        have h01 := (isAnnulusHeight hc).snd_mem_Ioo_of_fderiv_eq_zero hr'.fderiv_eq_zero
        obtain ⟨h0, h1⟩ := hc.2.2.2.2.1 r.1 r.2 h01.1 h01.2
        exact ⟨⟨r, rfl⟩, h0, h1, (isLocalMinOn_snd_range_iff hG r).2 hr'⟩
    rw [CobordismReversal.maxima_reverse, timeFlip.injective.injOn.encard_image, hset,
      (Subtype.val_injective.prodMap Function.injective_id).injOn.encard_image, encard_minima h]

end Checks.RibbonConcordance
