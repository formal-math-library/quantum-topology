/-
A domain without boundary outside thin bands and a pair of pants vanishes there.
-/
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# Domains outside thin bands

A domain of a handleslide model, built from small translates of `β` and a pair of pants, is
locally constant off these bands and pants and vanishes at the basepoints.  Each component of
the surface cut along `β` holds a basepoint, and pushing the bands outwards keeps its
connectedness, so the domain vanishes outside the bands and the pants.

## Main results

* `FloerAnalysis.HS.isPreconnected_left_of_union`: one of two closed pieces of a connected set
  is connected when their common part is.
* `FloerAnalysis.HS.exists_band_push`: a retraction of the complement of a core onto the
  complement of the band of half width.
* `FloerAnalysis.HS.eq_zero_of_retraction`: vanishing outside a set that a retraction avoids.
-/

open Set Topology

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S]

/-- A closed piece `s` of a connected set `s ∪ t`, with `t` closed, is connected when `s ∩ t`
is connected. -/
theorem isPreconnected_left_of_union {s t : Set S} (hs : IsClosed s) (ht : IsClosed t)
    (hu : IsPreconnected (s ∪ t)) (hi : IsPreconnected (s ∩ t)) : IsPreconnected s := by
  refine isPreconnected_closed_iff.2 fun u v hu' hv' hsuv hsu hsv => ?_
  by_contra hne
  have hd : ∀ x ∈ s, x ∈ u → x ∈ v → False := fun x hx hxu hxv => hne ⟨x, hx, hxu, hxv⟩
  -- the common part lies in one of the two pieces; that piece absorbs `t`
  have hcase : s ∩ t ⊆ u ∨ s ∩ t ⊆ v := by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    obtain ⟨x, hx, hxu⟩ := not_subset.1 h1
    obtain ⟨y, hy, hyv⟩ := not_subset.1 h2
    obtain ⟨z, hz, hzu, hzv⟩ := isPreconnected_closed_iff.1 hi u v hu' hv'
      (inter_subset_left.trans hsuv) ⟨y, hy, (hsuv hy.1).resolve_right hyv⟩
      ⟨x, hx, (hsuv hx.1).resolve_left hxu⟩
    exact hd z hz.1 hzu hzv
  rcases hcase with h | h
  · obtain ⟨y, hy, hyv⟩ := hsv
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hu ((s ∩ u) ∪ t) (s ∩ v)
      ((hs.inter hu').union ht) (hs.inter hv')
      (by
        rintro x (hx | hx)
        · exact (hsuv hx).imp (fun hxu => Or.inl ⟨hx, hxu⟩) fun hxv => ⟨hx, hxv⟩
        · exact Or.inl (Or.inr hx))
      (by obtain ⟨x, hx, hxu⟩ := hsu; exact ⟨x, Or.inl hx, Or.inl ⟨hx, hxu⟩⟩)
      ⟨y, Or.inl hy, hy, hyv⟩
    exact hd z hz2.1 (hz1.elim (·.2) fun hzt => h ⟨hz2.1, hzt⟩) hz2.2
  · obtain ⟨y, hy, hyu⟩ := hsu
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hu ((s ∩ v) ∪ t) (s ∩ u)
      ((hs.inter hv').union ht) (hs.inter hu')
      (by
        rintro x (hx | hx)
        · exact (hsuv hx).symm.imp (fun hxv => Or.inl ⟨hx, hxv⟩) fun hxu => ⟨hx, hxu⟩
        · exact Or.inl (Or.inr hx))
      (by obtain ⟨x, hx, hxv⟩ := hsv; exact ⟨x, Or.inl hx, Or.inl ⟨hx, hxv⟩⟩)
      ⟨y, Or.inl hy, hy, hyu⟩
    exact hd z hz2.1 hz2.2 (hz1.elim (·.2) fun hzt => h ⟨hz2.1, hzt⟩)

/-- The band of half width, with the core removed, is pushed to its two edges.  The band is the
image of `Θ × [-1/2, 1/2]`, `Θ` compact, under a continuous map `F` whose values determine the
height, and the whole segment of that height; the height `t ≠ 0` goes to `±1/2`.  The result fixes
everything outside the open band of half width and takes its values outside it; in the closed
band its values are as said. -/
theorem exists_band_push [T2Space S] {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    {F : Θ × ℝ → S} (hF : ContinuousOn F (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))
    (hinj : ∀ θ θ' : Θ, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ t' ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      F (θ, t) = F (θ', t') → t = t' ∧ ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2), F (θ, s) = F (θ', s))
    (hO : IsOpen (F '' (univ ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)))) :
    ∃ r : S → S, ContinuousOn r (F '' (univ ×ˢ {(0 : ℝ)}))ᶜ ∧
      (∀ x, x ∉ F '' (univ ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) → r x = x) ∧
        (∀ x, r x ∉ F '' (univ ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2))) ∧
          ∀ θ : Θ, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
            r (F (θ, t)) = F (θ, if 0 ≤ t then 1 / 2 else -(1 / 2)) := by
  classical
  set φ : ℝ → ℝ := fun t => if 0 ≤ t then 1 / 2 else -(1 / 2) with hφ
  have hφmem : ∀ t, φ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := fun t => by
    simp only [hφ]
    split <;> norm_num
  set K := F '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) with hK
  set O := F '' (univ ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2))
  set r : S → S := fun x =>
    if h : x ∈ O then F (h.choose.1, φ h.choose.2) else x with hr
  have hval : ∀ θ : Θ, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), r (F (θ, t)) = F (θ, φ t) := by
    intro θ t ht
    by_cases h : F (θ, t) ∈ O
    · obtain ⟨hm, he⟩ := h.choose_spec
      simp only [hr, dif_pos h]
      obtain ⟨h2, hs⟩ := hinj _ θ _ (Ioo_subset_Icc_self hm.2) t ht he
      rw [h2]
      exact hs _ (hφmem t)
    · simp only [hr, dif_neg h]
      have : t = 1 / 2 ∨ t = -(1 / 2) := by
        by_contra h'
        obtain ⟨h1, h2⟩ := not_or.1 h'
        exact h ⟨(θ, t), ⟨trivial, lt_of_le_of_ne ht.1 (Ne.symm h2), lt_of_le_of_ne ht.2 h1⟩, rfl⟩
      rcases this with rfl | rfl <;> norm_num [hφ]
  refine ⟨r, ?_, fun x hx => dif_neg hx, fun x => ?_, fun θ t ht => hval θ t ht⟩
  · set C := F '' (univ ×ˢ {(0 : ℝ)})
    have hKc : IsClosed K :=
      ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn hF).isClosed
    -- on the closed band, `r` comes from the compact band by the closed map `F`
    have hrK : ContinuousOn r (K \ C) := by
      set T : Set (Θ × ℝ) := univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) with hT
      have : CompactSpace T := isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
      set f : T → S := T.domRestrict F
      have hf : Continuous f := continuousOn_iff_continuous_domRestrict.1 hF
      have hA : ∀ x : ↥(K \ C), ∃ p : f ⁻¹' (K \ C), f p = x := fun x => by
        obtain ⟨p, hp, hpx⟩ := x.2.1
        exact ⟨⟨⟨p, hp⟩, show F p ∈ K \ C from hpx ▸ x.2⟩, hpx⟩
      have hq : IsQuotientMap ((K \ C).restrictPreimage f) :=
        (IsClosedMap.restrictPreimage hf.isClosedMap _).isQuotientMap hf.restrictPreimage
          fun x => ⟨(hA x).choose, Subtype.ext (hA x).choose_spec⟩
      rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
      have heq : (K \ C).domRestrict r ∘ (K \ C).restrictPreimage f =
          fun p : f ⁻¹' (K \ C) => F ((p : Θ × ℝ).1, φ (p : Θ × ℝ).2) :=
        funext fun p => hval _ _ p.1.2.2
      rw [heq]
      refine hF.comp_continuous ((continuous_fst.comp (continuous_subtype_val.comp
        continuous_subtype_val)).prodMk (continuous_iff_continuousAt.2 fun p => ?_))
        fun p => ⟨trivial, hφmem _⟩
      have hp0 : (p : Θ × ℝ).2 ≠ 0 := fun h0 =>
        p.2.2 ⟨(p : Θ × ℝ), ⟨trivial, h0⟩, rfl⟩
      have hev : φ =ᶠ[𝓝 (p : Θ × ℝ).2] fun _ => φ (p : Θ × ℝ).2 := by
        rcases hp0.lt_or_gt with h | h
        · exact Filter.eventually_of_mem (Iio_mem_nhds h) fun s hs => by
            simp [hφ, not_le.2 h, not_le.2 (show s < 0 from hs)]
        · exact Filter.eventually_of_mem (Ioi_mem_nhds h) fun s hs => by
            simp [hφ, h.le, (show 0 < s from hs).le]
      exact ContinuousAt.comp (f := fun q : f ⁻¹' (K \ C) => (q : Θ × ℝ).2)
        (continuousAt_const.congr hev.symm)
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).continuousAt
    intro x hx
    have hKO : ∀ y, y ∈ O → y ∈ K :=
      fun y hy => image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) hy
    refine ContinuousWithinAt.mono (t := (K \ C) ∪ Oᶜ) (continuousWithinAt_union.2 ⟨?_, ?_⟩)
      fun y hy => ?_
    · by_cases hxK : x ∈ K
      · exact hrK x ⟨hxK, hx⟩
      · exact continuousWithinAt_of_notMem_closure
          fun h => hxK (closure_minimal sdiff_subset hKc h)
    · by_cases hxO : x ∈ O
      · exact continuousWithinAt_of_notMem_closure
          (by rw [hO.isClosed_compl.closure_eq]; exact fun h => h hxO)
      · exact continuousWithinAt_id.congr (fun y hy => dif_neg hy) (dif_neg hxO)
    · by_cases hy' : y ∈ O
      exacts [Or.inl ⟨hKO y hy', hy⟩, Or.inr hy']
  · by_cases hx : x ∈ O
    · obtain ⟨⟨θ, t⟩, ⟨-, ht⟩, rfl⟩ := hx
      rw [hval θ t (Ioo_subset_Icc_self ht)]
      rintro ⟨⟨θ', t'⟩, ⟨-, ht1, ht2⟩, he⟩
      have h2 := (hinj θ' θ t' ⟨ht1.le, ht2.le⟩ _ (hφmem t) he).1
      simp only [hφ] at h2
      dsimp only at ht1 ht2
      split at h2 <;> linarith
    · simpa only [hr, dif_neg hx] using hx

/-- An integer function, locally constant on an open set `U`, vanishes at a point `x` when a
connected set containing `x` and a zero of it is retracted into `U`, both points fixed. -/
theorem eq_zero_of_retraction {U C : Set S} {P : S → ℤ} {r : S → S} {x w : S}
    (hP : ContinuousOn P U) (hC : IsPreconnected C) (hr : ContinuousOn r C) (hrU : MapsTo r C U)
    (hx : x ∈ C) (hw : w ∈ C) (hrx : r x = x) (hrw : r w = w) (hPw : P w = 0) : P x = 0 := by
  have := (hC.image r hr).constant (hP.mono hrU.image_subset) (mem_image_of_mem r hx)
    (mem_image_of_mem r hw)
  rwa [hrx, hrw, hPw] at this

end FloerAnalysis.HS
