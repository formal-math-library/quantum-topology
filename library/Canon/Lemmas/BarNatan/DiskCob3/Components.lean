/-
The components of a smoothing in the disc.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Rays
import Canon.Lemmas.Jordan.Theta
import Canon.Lemmas.TopManifold.FlatCurve

/-!
# The components of a smoothing

A smoothing in the disc consists of disjoint simple closed curves in the open disc and of disjoint
arcs, each of which joins two of the boundary points through the open disc.

## Main results

* `BarNatan.DiskCob3.isJordanCurve_or_isArc`
-/

open Set Metric Topology
open TopManifold (HasFlatChartAt)

namespace BarNatan.DiskCob3

variable {B : Set ℂ} {S : DiskCob3 B}

/-- The smoothing `S`, continued outside the disc by the rays through the boundary points. -/
def Smoothing.continued (S : Smoothing B) : Set ℂ := S.curve ∪ {z | z ∈ rays B ∧ 1 ≤ ‖z‖}

theorem mem_continued_of_le {z : ℂ} (hz : ‖z‖ ≤ 1) : z ∈ S.continued ↔ z ∈ S.curve := by
  obtain ⟨r, hr, h⟩ := exists_radial S
  exact or_iff_left_of_imp fun hz' => (h z (hr.trans_le hz'.2) hz).2 hz'.1

theorem mem_continued_of_ge {z : ℂ} (hz : 1 ≤ ‖z‖) : z ∈ S.continued ↔ z ∈ rays B := by
  obtain ⟨r, hr, h⟩ := exists_radial S
  rcases hz.eq_or_lt with hz' | hz'
  · rw [mem_continued_of_le hz'.ge, h z (hr.trans_le hz) hz'.ge]
  · refine ⟨?_, fun h => Or.inr ⟨h, hz⟩⟩
    rintro (h | h)
    · exact absurd (mem_closedBall_zero_iff.1 (S.subset_closedBall h)) (not_le.2 hz')
    · exact h.1

theorem isClosed_continued (S : DiskCob3 B) (hB : B.Finite) : IsClosed S.continued :=
  S.isCompact.isClosed.union
    ((isClosed_rays hB).inter (isClosed_le continuous_const continuous_norm))

theorem hasFlatChartAt_continued (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1) {z : ℂ}
    (hz : z ∈ S.continued) : HasFlatChartAt 2 1 S.continued z := by
  rcases lt_or_ge ‖z‖ 1 with h1 | h1
  · refine (S.isFlat z ((mem_continued_of_le h1.le).1 hz) h1).of_inter_eq (W := ball 0 1)
      isOpen_ball (mem_ball_zero_iff.2 h1) ?_
    ext w
    exact and_congr_left fun hw => (mem_continued_of_le (mem_ball_zero_iff.1 hw).le).symm
  · obtain ⟨r, hr, h⟩ := exists_radial S
    refine (hasFlatChartAt_rays hB hB1 ((mem_continued_of_ge h1).1 hz) fun h0 => ?_).of_inter_eq
      (W := {w | r < ‖w‖}) (isOpen_lt continuous_const continuous_norm) (hr.trans_le h1) ?_
    · rw [h0, norm_zero] at h1
      exact absurd h1 (by norm_num)
    · ext w
      refine and_congr_left fun hw => ?_
      rcases le_total ‖w‖ 1 with hw1 | hw1
      · rw [mem_continued_of_le hw1, h w hw hw1]
      · rw [mem_continued_of_ge hw1]

/-- The continued smoothing contains the outer ray from each of its points off the open disc. -/
theorem smul_mem_continued {z : ℂ} (hz : z ∈ S.continued) (h1 : 1 ≤ ‖z‖) {s : ℝ} (hs : 1 ≤ s) :
    s • z ∈ S.continued := by
  have hs0 : ‖s • z‖ = s * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs)]
  rw [mem_continued_of_ge (by rw [hs0]; exact one_le_mul_of_one_le_of_one_le hs h1)]
  obtain ⟨b, hb, h⟩ := (mem_continued_of_ge h1).1 hz
  refine ⟨b, hb, ?_⟩
  rw [hs0, Complex.ofReal_mul, mul_assoc, ← h, Complex.real_smul]

/-- **The components of a smoothing** are simple closed curves in the open disc and arcs that join
two boundary points through the open disc. -/
theorem isJordanCurve_or_isArc (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1) {z : ℂ}
    (hz : z ∈ S.curve) : Jordan.IsJordanCurve (connectedComponentIn S.curve z) ∧
        connectedComponentIn S.curve z ⊆ ball 0 1 ∨
      ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ Jordan.IsArc (connectedComponentIn S.curve z) p q ∧
        connectedComponentIn S.curve z ⊆ ball 0 1 ∪ {p, q} := by
  have hE := isClosed_continued S hB
  have hzE : z ∈ S.continued := Or.inl hz
  set x : S.continued := ⟨z, hzE⟩
  have hK : Subtype.val '' connectedComponent x = connectedComponentIn S.continued z :=
    (connectedComponentIn_eq_image hzE).symm
  -- the outer rays of the component
  have hray : ∀ w ∈ connectedComponentIn S.continued z, 1 ≤ ‖w‖ →
      (fun s : ℝ => s • w) '' Ici 1 ⊆ connectedComponentIn S.continued z := fun w hw h1 => by
    have hwE := connectedComponentIn_subset _ _ hw
    rw [connectedComponentIn_eq hw]
    refine (isPreconnected_Ici.image _ (by fun_prop)).subset_connectedComponentIn
      ⟨1, self_mem_Ici, one_smul _ _⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact smul_mem_continued hwE h1 hs
  have hunb : ∀ w : ℂ, 1 ≤ ‖w‖ → ¬ Bornology.IsBounded ((fun s : ℝ => s • w) '' Ici 1) :=
    fun w h1 hb => by
      obtain ⟨R, hR⟩ := hb.exists_norm_le
      have h2 := hR _ ⟨max 1 (R + 1), mem_Ici.2 (le_max_left _ _), rfl⟩
      have h3 : (0 : ℝ) ≤ max 1 (R + 1) := zero_le_one.trans (le_max_left _ _)
      rw [norm_smul, Real.norm_of_nonneg h3] at h2
      nlinarith [le_max_right 1 (R + 1)]
  have hmono : connectedComponentIn S.curve z ⊆ connectedComponentIn S.continued z :=
    connectedComponentIn_mono z subset_union_left
  rcases TopManifold.nonempty_homeomorph_real_or_circle_of_flat
    (fun w hw => hasFlatChartAt_continued hB hB1 hw) x with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  · right
    set f : ℝ → ℂ := fun t => ((φ.symm t).1 : ℂ)
    have hf : IsClosedEmbedding f := (hE.isClosedEmbedding_subtypeVal.comp
      isClosed_connectedComponent.isClosedEmbedding_subtypeVal).comp φ.symm.isClosedEmbedding
    have hfr : range f = connectedComponentIn S.continued z := by
      rw [← hK]
      ext w
      constructor
      · rintro ⟨t, rfl⟩
        exact mem_image_of_mem _ (φ.symm t).2
      · rintro ⟨y, hy, rfl⟩
        exact ⟨φ ⟨y, hy⟩, by simp [f]⟩
    have hfE : ∀ t, f t ∈ S.continued := fun t => (φ.symm t).1.2
    -- the part in the disc is a compact interval
    have hC : IsCompact (f ⁻¹' closedBall 0 1) := hf.isCompact_preimage (isCompact_closedBall _ _)
    obtain ⟨t₀, ht₀⟩ : ∃ t, ‖f t‖ < 1 := by
      obtain ⟨_, hw, hw1⟩ : ∃ w ∈ range f, ‖w‖ < 1 := by
        rw [hfr]
        rcases (mem_closedBall_zero_iff.1 (S.subset_closedBall hz)).lt_or_eq with h1 | h1
        · exact ⟨z, mem_connectedComponentIn hzE, h1⟩
        obtain ⟨r, hr, h⟩ := exists_radial S
        have hz' : ∀ s : ℝ, s ∈ Ioc (max r 0) 1 → ‖s • z‖ = s := fun s hs => by
          rw [norm_smul, h1, mul_one, Real.norm_of_nonneg ((le_max_right _ _).trans hs.1.le)]
        have hr' : max r 0 < 1 := max_lt hr one_pos
        have hs : (max r 0 + 1) / 2 ∈ Ioc (max r 0) 1 := ⟨by linarith, by linarith⟩
        refine ⟨((max r 0 + 1) / 2) • z, ?_, by rw [hz' _ hs]; linarith⟩
        refine ((isPreconnected_Ioc (a := max r 0) (b := (1 : ℝ))).image (fun s : ℝ => s • z)
          (by fun_prop)).subset_connectedComponentIn ⟨1, ⟨hr', le_rfl⟩, one_smul _ _⟩ ?_
          (mem_image_of_mem _ hs)
        rintro _ ⟨s, hs, rfl⟩
        refine Or.inl ((h _ ?_ (by rw [hz' s hs]; exact hs.2)).2 ?_)
        · rw [hz' s hs]
          exact (le_max_left _ _).trans_lt hs.1
        · obtain ⟨b, hb, hzb⟩ := (h z (hr.trans_le h1.ge) h1.le).1 hz
          rw [h1, Complex.ofReal_one, one_mul] at hzb
          exact ⟨b, hb, by rw [hz' s hs, ← hzb]; exact Complex.real_smul⟩
      obtain ⟨t, rfl⟩ := hw
      exact ⟨t, hw1⟩
    have hne : (f ⁻¹' closedBall 0 1).Nonempty := ⟨t₀, mem_closedBall_zero_iff.2 ht₀.le⟩
    obtain ⟨a, haC, ha⟩ := hC.exists_isLeast hne
    obtain ⟨b, hbC, hb⟩ := hC.exists_isGreatest hne
    have hO : IsOpen {t | ‖f t‖ < 1} := isOpen_lt hf.continuous.norm continuous_const
    have hCle : ∀ {t}, ‖f t‖ ≤ 1 → a ≤ t ∧ t ≤ b := fun ht =>
      ⟨ha (mem_closedBall_zero_iff.2 ht), hb (mem_closedBall_zero_iff.2 ht)⟩
    have ha1 : ‖f a‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 haC) (not_lt.1 fun h => ?_)
      obtain ⟨u, hu, hua⟩ := ((Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (hO.mem_nhds h)).and (self_mem_nhdsWithin (s := Iio a))).exists
      exact hua.not_ge (hCle (le_of_lt hu)).1
    have hb1 : ‖f b‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 hbC) (not_lt.1 fun h => ?_)
      obtain ⟨u, hu, hub⟩ := ((Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (hO.mem_nhds h)).and (self_mem_nhdsWithin (s := Ioi b))).exists
      exact hub.not_ge (hCle (le_of_lt hu)).2
    have hab : a < b := by
      refine lt_of_lt_of_le (lt_of_le_of_ne (hCle ht₀.le).1 ?_) (hCle ht₀.le).2
      rintro rfl
      exact ht₀.ne ha1
    have hin : ∀ t ∈ Ioo a b, ‖f t‖ < 1 := fun t ht => not_le.1 fun h => by
      set R := (fun s : ℝ => s • f t) '' Ici 1
      have hR : R ⊆ range f := by
        rw [hfr]
        exact hray _ (hfr ▸ mem_range_self t) h
      have hP : OrdConnected (f ⁻¹' R) := (IsPreconnected.preimage_of_isClosedMap
        (isPreconnected_Ici.image _ (by fun_prop)) hf.injective hf.isClosedMap hR).ordConnected
      have htP : t ∈ f ⁻¹' R := ⟨1, self_mem_Ici, one_smul _ _⟩
      -- the ray does not return to the circle
      have hend : ∀ c, ‖f c‖ = 1 → c ≠ t → c ∉ f ⁻¹' R := by
        rintro c hc hct ⟨s, hs, hsc⟩
        have h1 := congrArg norm hsc
        have hs' : (1 : ℝ) ≤ s := hs
        simp only [norm_smul, hc, Real.norm_of_nonneg (zero_le_one.trans hs')] at h1
        obtain rfl : s = 1 := by nlinarith
        exact hct (hf.injective (hsc.symm.trans (one_smul _ _)))
      refine hunb (f t) h ((isCompact_Icc.image hf.continuous).isBounded.subset
        (?_ : R ⊆ f '' Icc a b))
      rw [← image_preimage_eq_of_subset hR]
      refine image_mono fun u hu => ⟨not_lt.1 fun h' => ?_, not_lt.1 fun h' => ?_⟩
      · exact hend a ha1 ht.1.ne (hP.out hu htP ⟨h'.le, ht.1.le⟩)
      · exact hend b hb1 ht.2.ne' (hP.out htP hu ⟨ht.2.le, h'.le⟩)
    have hle : ∀ t ∈ Icc a b, ‖f t‖ ≤ 1 := fun t ht => by
      rcases ht.1.eq_or_lt with rfl | hta
      · exact ha1.le
      rcases ht.2.eq_or_lt with rfl | htb
      · exact hb1.le
      exact (hin t ⟨hta, htb⟩).le
    have hcomp : connectedComponentIn S.curve z = f '' Icc a b := by
      have hle1 : ∀ w ∈ S.curve, ‖w‖ ≤ 1 := fun w hw =>
        mem_closedBall_zero_iff.1 (S.subset_closedBall hw)
      refine Subset.antisymm (fun w hw => ?_)
        ((isPreconnected_Icc.image _ hf.continuous.continuousOn).subset_connectedComponentIn ?_ ?_)
      · obtain ⟨t, rfl⟩ := hfr.superset (hmono hw)
        exact ⟨t, hCle (hle1 _ (connectedComponentIn_subset _ _ hw)), rfl⟩
      · obtain ⟨t, ht⟩ := hfr.superset (mem_connectedComponentIn hzE)
        exact ⟨t, hCle (ht ▸ hle1 _ hz), ht⟩
      · rintro _ ⟨t, ht, rfl⟩
        exact (mem_continued_of_le (hle t ht)).1 (hfE t)
    have hB' : ∀ t, ‖f t‖ = 1 → f t ∈ B := fun t ht => by
      obtain ⟨p, hp, h⟩ := (mem_continued_of_ge ht.ge).1 (hfE t)
      rw [ht, Complex.ofReal_one, one_mul] at h
      exact h ▸ hp
    refine ⟨f a, hB' a ha1, f b, hB' b hb1, hf.injective.ne hab.ne, ?_, ?_⟩
    · rw [hcomp]
      exact .of_Icc hab hf.continuous.continuousOn hf.injective.injOn
    · rw [hcomp]
      rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_ne t a with rfl | hta
      · exact Or.inr (Or.inl rfl)
      rcases eq_or_ne t b with rfl | htb
      · exact Or.inr (Or.inr rfl)
      exact Or.inl (mem_ball_zero_iff.2
        (hin t ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩))
  · left
    have hcpt : IsCompact (connectedComponentIn S.continued z) := by
      have : CompactSpace (connectedComponent x) := φ.symm.compactSpace
      rw [← hK]
      exact (isCompact_iff_compactSpace.2 this).image continuous_subtype_val
    have hin : connectedComponentIn S.continued z ⊆ ball 0 1 := fun w hw =>
      mem_ball_zero_iff.2 (not_le.1 fun h1 => hunb w h1 (hcpt.isBounded.subset (hray w hw h1)))
    have hcomp : connectedComponentIn S.curve z = connectedComponentIn S.continued z := by
      refine hmono.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hzE) fun w hw => ?_)
      exact (mem_continued_of_le (mem_ball_zero_iff.1 (hin hw)).le).1
        (connectedComponentIn_subset _ _ hw)
    rw [hcomp]
    refine ⟨⟨fun ζ => ((φ.symm ζ).1 : ℂ), by fun_prop, fun ζ ζ' h =>
      φ.symm.injective (Subtype.ext (Subtype.ext h)), ?_⟩, hin⟩
    rw [← hK]
    ext w
    constructor
    · rintro ⟨ζ, rfl⟩
      exact mem_image_of_mem _ (φ.symm ζ).2
    · rintro ⟨y, hy, rfl⟩
      exact ⟨φ ⟨y, hy⟩, by simp⟩

end BarNatan.DiskCob3
