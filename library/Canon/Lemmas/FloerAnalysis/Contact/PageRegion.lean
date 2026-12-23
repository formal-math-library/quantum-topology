/-
The region of a page off an arc basis and its pushed copy.
-/
import Canon.Lemmas.FloerAnalysis.Contact.StripOrientation

/-!
# The region of the basepoint on the page

A page cut along the arcs of a basis is connected.  Squeezing each half of a strip to the side of
both the arc and its push shows that the points of the page off the strips, together with the two
wide sectors of each strip, form a connected set which misses the arcs and their pushes.

## Main definitions

* `FloerAnalysis.Contact.wideSectors`: the two wide sectors of a strip.

## Main results

* `FloerAnalysis.Contact.exists_isPreconnected_wide`
-/

open Set Function Filter Metric Complex
open scoped Topology

noncomputable section

namespace FloerAnalysis.Contact

/-- The two sectors of the strip outside both the arc `u = 0` and its push `u = 2 s - 1`. -/
def wideSectors : Set ℂ :=
  {z ∈ closedStrip | z.re ∈ Ioo 0 1 ∧
    ((0 < z.im ∧ 2 * z.re - 1 < z.im) ∨ (z.im < 0 ∧ z.im < 2 * z.re - 1))}

/-- The arc and its push in a strip. -/
def arcLines : Set ℂ := {z ∈ closedStrip | z.im = 0 ∨ z.im = 2 * z.re - 1}

/-- The middle line of a strip. -/
def midLine : Set ℂ := {z ∈ closedStrip | z.im = 0}

/-- The squeeze of the two halves of a strip onto its wide sectors. -/
def squeeze (z : ℂ) : ℂ :=
  ⟨z.re, if 0 < z.im then max 0 (2 * z.re - 1) + z.im * (1 - max 0 (2 * z.re - 1))
    else min 0 (2 * z.re - 1) + z.im * (1 + min 0 (2 * z.re - 1))⟩

/-- The squeeze of a point off the middle line lies in a wide sector. -/
theorem squeeze_mem {z : ℂ} (hz : z ∈ closedStrip) (hre : z.re ∈ Ioo (0 : ℝ) 1) (him : z.im ≠ 0) :
    squeeze z ∈ wideSectors := by
  obtain ⟨h0, h1⟩ := hre
  obtain ⟨-, hl, hu⟩ := hz
  rcases lt_or_gt_of_ne him with h | h
  · set m := min 0 (2 * z.re - 1) with hm
    have hm0 : m ≤ 0 ∧ m ≤ 2 * z.re - 1 := ⟨min_le_left _ _, min_le_right _ _⟩
    have hm1 : -1 < m := lt_min (by norm_num) (by linarith)
    have hlt : m + z.im * (1 + m) < m := by nlinarith
    have hge : -1 ≤ m + z.im * (1 + m) := by nlinarith
    refine ⟨⟨⟨h0.le, h1.le⟩, ?_⟩, ⟨h0, h1⟩, Or.inr ?_⟩
    · simp only [mem_preimage, squeeze, if_neg h.not_gt, ← hm]
      constructor <;> linarith
    · simp only [squeeze, if_neg h.not_gt, ← hm]
      constructor <;> linarith
  · set m := max 0 (2 * z.re - 1) with hm
    have hm0 : 0 ≤ m ∧ 2 * z.re - 1 ≤ m := ⟨le_max_left _ _, le_max_right _ _⟩
    have hm1 : m < 1 := max_lt one_pos (by linarith)
    have hgt : m < m + z.im * (1 - m) := by nlinarith
    have hle : m + z.im * (1 - m) ≤ 1 := by nlinarith
    refine ⟨⟨⟨h0.le, h1.le⟩, ?_⟩, ⟨h0, h1⟩, Or.inl ?_⟩
    · simp only [mem_preimage, squeeze, if_pos h, ← hm]
      constructor <;> linarith
    · simp only [squeeze, if_pos h, ← hm]
      constructor <;> linarith

/-- The squeeze fixes the sides of the strip. -/
theorem squeeze_eq_self {z : ℂ} (h : z.im = 1 ∨ z.im = -1) : squeeze z = z := by
  refine Complex.ext rfl ?_
  rcases h with h | h <;> simp [squeeze, h]

/-- The squeeze is continuous off the middle line. -/
theorem continuousOn_squeeze : ContinuousOn squeeze {z | z.im ≠ 0} := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_gt_of_ne (show z.im ≠ 0 from hz) with h | h
  · have he : (fun w : ℂ => (w.re : ℂ) + ((min 0 (2 * w.re - 1) + w.im * (1 +
        min 0 (2 * w.re - 1)) : ℝ) : ℂ) * I) =ᶠ[𝓝 z] squeeze := by
      filter_upwards [continuous_im.continuousAt.eventually_mem (isOpen_Iio.mem_nhds h)] with w hw
      apply Complex.ext <;> simp [squeeze, (mem_Iio.1 hw).not_gt]
    refine ContinuousAt.congr ?_ he
    fun_prop
  · have he : (fun w : ℂ => (w.re : ℂ) + ((max 0 (2 * w.re - 1) + w.im * (1 -
        max 0 (2 * w.re - 1)) : ℝ) : ℂ) * I) =ᶠ[𝓝 z] squeeze := by
      filter_upwards [continuous_im.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds h)] with w hw
      apply Complex.ext <;> simp [squeeze, mem_Ioi.1 hw]
    refine ContinuousAt.congr ?_ he
    fun_prop

/-- Every point of a wide sector is the squeeze of a point off the middle line. -/
theorem exists_squeeze_eq {w : ℂ} (hw : w ∈ wideSectors) :
    ∃ z ∈ closedStrip, z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ≠ 0 ∧ squeeze z = w := by
  obtain ⟨⟨hre, hl, hu⟩, ⟨h0, h1⟩, h⟩ := hw
  rcases h with ⟨hp, hp'⟩ | ⟨hn, hn'⟩
  · set m := max 0 (2 * w.re - 1) with hm
    have hm1 : m < 1 := max_lt one_pos (by linarith)
    have hmw : m < w.im := max_lt hp hp'
    have hm0 : 0 ≤ m := le_max_left _ _
    have hpos : 0 < (w.im - m) / (1 - m) := div_pos (by linarith) (by linarith)
    refine ⟨⟨w.re, (w.im - m) / (1 - m)⟩, ⟨hre, ?_, ?_⟩, ⟨h0, h1⟩, hpos.ne', ?_⟩
    · simp only; linarith
    · simp only
      rw [div_le_one (by linarith)]
      linarith
    · refine Complex.ext rfl ?_
      simp only [squeeze, if_pos hpos, ← hm]
      rw [div_mul_cancel₀ _ (by linarith : (1 - m) ≠ 0)]
      ring
  · set m := min 0 (2 * w.re - 1) with hm
    have hm1 : -1 < m := lt_min (by norm_num) (by linarith)
    have hmw : w.im < m := lt_min hn hn'
    have hm0 : m ≤ 0 := min_le_left _ _
    have hneg : (w.im - m) / (1 + m) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    refine ⟨⟨w.re, (w.im - m) / (1 + m)⟩, ⟨hre, ?_, ?_⟩, ⟨h0, h1⟩, hneg.ne, ?_⟩
    · simp only
      rw [le_div_iff₀ (by linarith)]
      linarith
    · simp only; linarith
    · refine Complex.ext rfl ?_
      simp only [squeeze, if_neg hneg.not_gt, ← hm]
      rw [div_mul_cancel₀ _ (by linarith : (1 + m) ≠ 0)]
      ring

/-- The closed strip is compact. -/
theorem isCompact_closedStrip : IsCompact closedStrip :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- An inverse of an injective continuous map of the closed strip is continuous on its image. -/
theorem continuousOn_invFunOn {S : Type*} [TopologicalSpace S] [T2Space S] {G : ℂ → S}
    (hc : ContinuousOn G closedStrip) (hi : InjOn G closedStrip) :
    ContinuousOn (invFunOn G closedStrip) (G '' closedStrip) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨G '' (closedStrip ∩ t), ((isCompact_closedStrip.inter_right ht).image_of_continuousOn
    (hc.mono inter_subset_left)).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, ⟨z, hz, rfl⟩⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hz] at hx
    exact ⟨⟨z, ⟨hz, hx⟩, rfl⟩, z, hz, rfl⟩
  · rintro ⟨⟨z, ⟨hz, hzt⟩, rfl⟩, hx⟩
    exact ⟨by rwa [mem_preimage, hi.leftInvOn_invFunOn hz], hx⟩

variable {S : Type*} [TopologicalSpace S] [T2Space S] {ι : Type*} [Finite ι]

/-- **The wide sectors are joined on the page.**  If the page `P` stays preconnected when it is
cut along the middle lines of disjoint strips, then some preconnected part of `P` misses all
arcs and pushes and contains the wide sectors and all points of `P` off the strips. -/
theorem exists_isPreconnected_wide {G : ι → ℂ → S} {P : Set S}
    (hc : ∀ i, ContinuousOn (G i) closedStrip) (hi : ∀ i, InjOn (G i) closedStrip)
    (hdisj : Pairwise fun i j => Disjoint (G i '' closedStrip) (G j '' closedStrip))
    (hopen : ∀ i, IsOpen (G i '' openStrip))
    (hP : ∀ i, ∀ z ∈ closedStrip, G i z ∈ P ↔ z.re ∈ Ioo (0 : ℝ) 1)
    (hconn : IsPreconnected (P \ ⋃ i, G i '' midLine)) :
    ∃ C : Set S, IsPreconnected C ∧ C ⊆ P ∧ (∀ i, Disjoint C (G i '' arcLines)) ∧
      (∀ x ∈ P, (∀ i, x ∉ G i '' closedStrip) → x ∈ C) ∧
      ∀ i, G i '' wideSectors ⊆ C := by
  classical
  set D := P \ ⋃ i, G i '' midLine with hD
  set R : S → S := fun x => if h : ∃ i, x ∈ G i '' closedStrip then
    G h.choose (squeeze (invFunOn (G h.choose) closedStrip x)) else x with hR
  have hRG : ∀ i, ∀ z ∈ closedStrip, R (G i z) = G i (squeeze z) := by
    intro i z hz
    have h : ∃ j, G i z ∈ G j '' closedStrip := ⟨i, z, hz, rfl⟩
    have hj : h.choose = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) h.choose_spec ⟨z, hz, rfl⟩
    simp only [hR, dif_pos h]
    rw [hj, (hi i).leftInvOn_invFunOn hz]
  have hRout : ∀ x, (∀ i, x ∉ G i '' closedStrip) → R x = x := fun x hx => by
    simp only [hR, dif_neg (not_exists.2 hx)]
  have hDG : ∀ i, ∀ z ∈ closedStrip, G i z ∈ D → z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ≠ 0 :=
    fun i z hz hzD => ⟨(hP i z hz).1 hzD.1, fun h => hzD.2 (mem_iUnion.2 ⟨i, z, ⟨hz, h⟩, rfl⟩)⟩
  have hRc : ContinuousOn R D := by
    rw [continuousOn_iff_continuous_domRestrict]
    let A : Option ι → Set D := fun o => Subtype.val ⁻¹'
      o.elim (⋃ i, G i '' openStrip)ᶜ fun i => G i '' closedStrip
    refine (locallyFinite_of_finite A).continuous (iUnion_eq_univ_iff.2 fun x => ?_) ?_ ?_
    · by_cases hx : ∃ i, (x : S) ∈ G i '' closedStrip
      · exact ⟨some hx.choose, hx.choose_spec⟩
      · refine ⟨none, fun hx' => hx ?_⟩
        obtain ⟨i, hi'⟩ := mem_iUnion.1 hx'
        exact ⟨i, image_mono openStrip_subset_closedStrip hi'⟩
    · rintro (_ | i)
      · exact (isOpen_iUnion hopen).isClosed_compl.preimage continuous_subtype_val
      · exact (isCompact_closedStrip.image_of_continuousOn (hc i)).isClosed.preimage
          continuous_subtype_val
    · rintro (_ | i)
      · refine continuous_subtype_val.continuousOn.congr fun x hx => ?_
        simp only [domRestrict_apply]
        by_cases hx' : ∃ i, (x : S) ∈ G i '' closedStrip
        · obtain ⟨i, z, hz, hzx⟩ := hx'
          rw [← hzx, hRG i z hz, squeeze_eq_self]
          by_contra hne
          rw [not_or] at hne
          refine hx (mem_iUnion.2 ⟨i, z, ⟨(hDG i z hz (hzx.symm ▸ x.2)).1, ?_⟩, hzx⟩)
          exact ⟨lt_of_le_of_ne hz.2.1 (Ne.symm hne.2), lt_of_le_of_ne hz.2.2 hne.1⟩
        · exact hRout x (not_exists.1 hx')
      · have h1 : ContinuousOn (fun x => G i (squeeze (invFunOn (G i) closedStrip x)))
            (G i '' closedStrip ∩ D) := by
          refine (hc i).comp (continuousOn_squeeze.comp
            ((continuousOn_invFunOn (hc i) (hi i)).mono inter_subset_left) ?_) ?_
          · rintro _ ⟨⟨z, hz, rfl⟩, hzD⟩
            rw [(hi i).leftInvOn_invFunOn hz]
            exact (hDG i z hz hzD).2
          · rintro _ ⟨⟨z, hz, rfl⟩, hzD⟩
            change squeeze _ ∈ _
            rw [(hi i).leftInvOn_invFunOn hz]
            exact (squeeze_mem hz (hDG i z hz hzD).1 (hDG i z hz hzD).2).1
        refine (h1.comp continuous_subtype_val.continuousOn fun x hx => ⟨hx, x.2⟩).congr ?_
        rintro ⟨_, hxD⟩ ⟨z, hz, rfl⟩
        simp only [domRestrict_apply, comp_apply]
        rw [hRG i z hz, (hi i).leftInvOn_invFunOn hz]
  refine ⟨R '' D, hconn.image R hRc, ?_, fun i => ?_, ?_, fun i => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hx' : ∃ i, x ∈ G i '' closedStrip
    · obtain ⟨i, z, hz, rfl⟩ := hx'
      have hw := squeeze_mem hz (hDG i z hz hx).1 (hDG i z hz hx).2
      rw [hRG i z hz]
      exact (hP i _ hw.1).2 hw.2.1
    · rw [hRout x (not_exists.1 hx')]
      exact hx.1
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨w, hw, hwx⟩
    by_cases hx' : ∃ j, x ∈ G j '' closedStrip
    · obtain ⟨j, z, hz, rfl⟩ := hx'
      obtain ⟨hzs, hre, him⟩ := squeeze_mem hz (hDG j z hz hx).1 (hDG j z hz hx).2
      rw [hRG j z hz] at hwx
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj hne) ⟨w, hw.1, hwx⟩ ⟨_, hzs, rfl⟩
      subst hij
      obtain rfl := hi i hw.1 hzs hwx
      rcases hw.2 with h | h <;> rcases him with h' | h' <;> linarith [h'.1, h'.2]
    · rw [hRout x (not_exists.1 hx')] at hwx
      exact hx' ⟨i, w, hw.1, hwx⟩
  · intro x hx hx'
    refine ⟨x, ⟨hx, fun h => ?_⟩, hRout x hx'⟩
    obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 h
    exact hx' i ⟨z, hz.1, hzx⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, hre, him, rfl⟩ := exists_squeeze_eq hw
    refine ⟨G i z, ⟨(hP i z hz).2 hre, fun h => ?_⟩, hRG i z hz⟩
    obtain ⟨j, z', hz', hzz'⟩ := mem_iUnion.1 h
    have hij : j = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) ⟨z', hz'.1, hzz'⟩ ⟨z, hz, rfl⟩
    subst hij
    exact him (hi j hz'.1 hz hzz' ▸ hz'.2)

end FloerAnalysis.Contact
