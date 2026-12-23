/-
The crossings of the slid family with small translates of the cores.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideFamilies

/-!
# The crossings of the slid family with the translates

For a small `η`, zero included, each circle of the slid family of a base of the model meets the
translate with the same index in two points and misses the others: in a band two different waves
meet at two opposite angles, and on the pants the diameters of the circles with the same index
interlace while those of the others are nested or apart.

## Main results

* `FloerAnalysis.Isotopy.IsBandFamily.ncard_bandCurve_inter`: two waves.
* `FloerAnalysis.HS.SlideBase.slidFamily_translate_paired`: the slid family and translates.
-/

noncomputable section

open Set Function
open scoped Manifold Real

namespace FloerAnalysis

namespace Isotopy

/-- Two different small waves meet in two points of each band. -/
theorem IsBandFamily.ncard_bandCurve_inter {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {n : Type*} {K : Set S} {G : n → ℝ × ℝ → S} (hG : IsBandFamily K G) {v v' : ℝ × ℝ}
    (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v') (i : n) :
    (range (bandCurve G v i) ∩ range (bandCurve G v' i)).ncard = 2 := by
  obtain ⟨φ, hφ⟩ := hG.exists_crossings hv hv' hne
  have hb : ∀ t, |wave v t| < 1 := fun t => (abs_wave_le v t).trans_lt hv
  rw [show range (bandCurve G v i) ∩ range (bandCurve G v' i) =
    {G i (φ, wave v φ), G i (φ + π, wave v (φ + π))} from ?_]
  · refine ncard_pair fun he => ?_
    obtain ⟨-, k, hk⟩ := (hG.isBand i).injective (φ, wave v φ) (φ + π, wave v (φ + π)) (hb φ)
      (hb _) he
    have h1 : (2 * (k : ℝ) + 1) * π = 0 := by simp only at hk; linarith
    rcases mul_eq_zero.1 h1 with h | h
    · have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h
      omega
    · exact Real.pi_ne_zero h
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    obtain ⟨j, t, ht, rfl⟩ := (hφ x).1 ⟨mem_iUnion.2 ⟨i, hx⟩, mem_iUnion.2 ⟨i, hx'⟩⟩
    rw [hG.range_bandCurve] at hx
    obtain ⟨s, hs⟩ := hx
    obtain rfl := hG.eq_of_apply_eq i j (s, wave v s) (t, wave v t) (hb s) (hb t) hs
    rcases ht with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have mem : ∀ t ∈ ({φ, φ + π} : Set ℝ),
        G i (t, wave v t) ∈ range (bandCurve G v i) ∩ range (bandCurve G v' i) := fun t ht => by
      obtain ⟨hx, hx'⟩ := (hφ (G i (t, wave v t))).2 ⟨i, t, ht, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
      rw [hG.range_bandCurve] at hj
      obtain ⟨s, hs⟩ := hj
      obtain rfl := hG.eq_of_apply_eq j i (s, wave v' s) (t, wave v t)
        ((abs_wave_le v' s).trans_lt hv') (hb t) hs
      rw [hG.range_bandCurve, hG.range_bandCurve]
      exact ⟨⟨t, rfl⟩, s, hs⟩
    rintro (rfl | rfl)
    · exact mem _ (Or.inl rfl)
    · exact mem _ (Or.inr rfl)

/-- Small waves in different bands are disjoint. -/
theorem IsBandFamily.disjoint_bandCurve {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {n : Type*} {K : Set S} {G : n → ℝ × ℝ → S} (hG : IsBandFamily K G) {v v' : ℝ × ℝ}
    (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) {i j : n} (hij : i ≠ j) :
    Disjoint (range (bandCurve G v i)) (range (bandCurve G v' j)) := by
  rw [hG.range_bandCurve, hG.range_bandCurve, disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  exact hij (hG.eq_of_apply_eq j i (t, wave v' t) (s, wave v s)
    ((abs_wave_le v' t).trans_lt hv') ((abs_wave_le v s).trans_lt hv) ht).symm

end Isotopy

namespace HS.SlideBase

open Isotopy

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- The slid family in a band off the pants. -/
theorem slidFamily_of_ne {l : Fin D.d} (hk : l ≠ B.kept) (hs : l ≠ B.slid) :
    B.slidFamily l = bandCurve B.band (1 / 8, 0) l := by
  rw [slidFamily, movingFamily, if_neg (not_or.2 ⟨hk, hs⟩), Real.smoothTransition.one, one_mul]

/-- The slid family at the kept circle. -/
theorem slidFamily_kept : B.slidFamily B.kept =
    B.chart ∘ roundCurve (B.shape.keptLeft + B.δ / 8) (B.shape.keptRight + B.δ / 8) := by
  simp [slidFamily, movingFamily, movingLeft, movingRight, Real.smoothTransition.one]

/-- The slid family at the slid circle. -/
theorem slidFamily_slid : B.slidFamily B.slid =
    B.chart ∘ roundCurve (B.shape.oldLeft + B.δ / 8) (B.shape.outRight - B.δ / 8) := by
  simp [slidFamily, movingFamily, movingLeft, movingRight, Real.smoothTransition.one,
    B.kept_ne.symm]

/-- The ends of a circle about a small translate of a centre lie near those of the core. -/
theorem exists_translate_ends {l : Fin D.d} {a b o : ℝ} (hab : a < b) (ho : 0 ≤ o)
    (ho' : o ≤ (b - a) / 2) {η : ℝ} (hη : η ∈ Icc 0 (1 / 32))
    (hl : range (B.translateCurve η l) = B.chart '' roundCircle
      ((a + b) / 2 + η * B.δ -
        Real.sqrt (((b - a) / 2) ^ 2 + 2 * o * (η * B.δ) + (η * B.δ) ^ 2))
      ((a + b) / 2 + η * B.δ +
        Real.sqrt (((b - a) / 2) ^ 2 + 2 * o * (η * B.δ) + (η * B.δ) ^ 2))) :
    ∃ a' b', a - B.δ / 16 ≤ a' ∧ a' ≤ a + B.δ / 16 ∧ b - B.δ / 16 ≤ b' ∧ b' ≤ b + B.δ / 16 ∧
      a' < b' ∧ range (B.translateCurve η l) = B.chart '' range (roundCurve a' b') := by
  have hδ := B.δ_pos
  have hR : 0 < (b - a) / 2 := div_pos (sub_pos.2 hab) zero_lt_two
  have he0 : 0 ≤ η * B.δ := mul_nonneg hη.1 hδ.le
  have he1 : η * B.δ ≤ B.δ / 32 :=
    (mul_le_mul_of_nonneg_right hη.2 hδ.le).trans_eq (by ring)
  set e := η * B.δ
  set r := Real.sqrt (((b - a) / 2) ^ 2 + 2 * o * e + e ^ 2) with hr
  have hr1 : (b - a) / 2 ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
  have hr2 : r ≤ (b - a) / 2 + e := by
    rw [hr, Real.sqrt_le_iff]
    refine ⟨add_nonneg (div_nonneg (sub_nonneg.2 hab.le) zero_le_two) he0, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right ho' he0]
  refine ⟨(a + b) / 2 + e - r, (a + b) / 2 + e + r, by linarith, by linarith, by linarith,
    by linarith, by linarith, ?_⟩
  rw [range_roundCurve (by linarith), hl]

/-- Two round circles of the window with interlaced diameters meet in two points of the surface. -/
theorem ncard_round_inter {a b c d : ℝ} (h1 : a < c) (h2 : c < b) (h3 : b < d)
    (hsub : range (roundCurve a b) ⊆ B.window) (hsub' : range (roundCurve c d) ⊆ B.window) :
    (B.chart '' range (roundCurve a b) ∩ B.chart '' range (roundCurve c d)).ncard = 2 := by
  have hinj := B.isDisc.injOn.mono B.window_subset
  obtain ⟨x, y, hy, hx, hx', he⟩ := exists_comp_roundCurve_meet hinj h1 h2 h3 hsub hsub'
  rw [range_comp, range_comp] at he
  rw [he]
  refine ncard_pair fun h => ?_
  have := congrArg Complex.im (hinj hx hx' h)
  simp only at this
  exact hy.not_ge (this.trans_le (neg_nonpos.2 hy.le))

/-- Images of disjoint circles of the window are disjoint. -/
theorem disjoint_round {a b c d : ℝ} (h : Disjoint (range (roundCurve a b)) (range (roundCurve c d)))
    (hsub : range (roundCurve a b) ⊆ B.window) (hsub' : range (roundCurve c d) ⊆ B.window) :
    Disjoint (B.chart '' range (roundCurve a b)) (B.chart '' range (roundCurve c d)) :=
  disjoint_iff_inter_eq_empty.2 (by
    rw [← (B.isDisc.injOn.mono B.window_subset).image_inter hsub hsub',
      disjoint_iff_inter_eq_empty.1 h, image_empty])

/-- **The slid family and a small translate** meet in pairs. -/
theorem slidFamily_translate_paired {η : ℝ} (hη : η ∈ Icc 0 (1 / 32)) :
    (∀ i, (range (B.slidFamily i) ∩ range (B.translateCurve η i)).ncard = 2) ∧
      ∀ i j, i ≠ j → Disjoint (range (B.slidFamily i)) (range (B.translateCurve η j)) := by
  have hδ := B.δ_pos
  obtain ⟨hη0, hη1⟩ := hη
  obtain ⟨-, s1, s2, s3, s4, s5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt
  have hη : |η| ≤ 1 := by rw [abs_of_nonneg hη0]; linarith
  obtain ⟨ak, bk, k1, k2, k3, k4, k5, hk⟩ :=
    B.exists_translate_ends (o := 0) B.shape.kept_lt le_rfl (by linarith) ⟨hη0, hη1⟩
      (by simpa using B.range_translateCurve_kept hη)
  obtain ⟨ao, bo, o1, o2, o3, o4, o5, ho⟩ :=
    B.exists_translate_ends (o := B.offset) B.shape.old_lt
      (by rw [offset]; linarith) (by rw [offset]; linarith) ⟨hη0, hη1⟩
      (B.range_translateCurve_slid hη)
  have hwin : ∀ a b, a < b →
      (a ∈ Icc (B.shape.oldLeft - B.δ) (B.shape.oldLeft + B.δ) ∨
        a ∈ Icc (B.shape.keptLeft - B.δ) (B.shape.keptLeft + B.δ)) →
      (b ∈ Icc (B.shape.oldRight - B.δ) (B.shape.oldRight + B.δ) ∨
        b ∈ Icc (B.shape.keptRight - B.δ) (B.shape.keptRight + B.δ) ∨
        b ∈ Icc (B.shape.outRight - B.δ) (B.shape.outRight + B.δ)) →
      range (roundCurve a b) ⊆ B.window := by
    intro a b hab ha hb
    refine B.range_roundCurve_subset_window hab ?_ ?_
    · rcases ha with ⟨p, q⟩ | ⟨p, q⟩
      · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
      · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    · rcases hb with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
      · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
  have hwk := hwin ak bk k5 (Or.inr ⟨by linarith, by linarith⟩)
    (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
  have hwo := hwin ao bo o5 (Or.inl
      ⟨(sub_le_sub le_rfl (div_le_self hδ.le (by norm_num))).trans o1, by linarith⟩)
    (Or.inl ⟨by linarith, by linarith⟩)
  have hsk := hwin (B.shape.keptLeft + B.δ / 8) (B.shape.keptRight + B.δ / 8) (by linarith)
    (Or.inr ⟨by linarith, add_le_add le_rfl (div_le_self hδ.le (by norm_num))⟩)
        (Or.inr (Or.inl ⟨by linarith, add_le_add le_rfl
        (div_le_self hδ.le (by norm_num))⟩))
  have hss := hwin (B.shape.oldLeft + B.δ / 8) (B.shape.outRight - B.δ / 8) (by linarith)
    (Or.inl ⟨by linarith, add_le_add le_rfl (div_le_self hδ.le (by norm_num))⟩) (Or.inr (Or.inr
        ⟨sub_le_sub le_rfl (div_le_self hδ.le (by norm_num)), by linarith⟩))
  have esk : range (B.slidFamily B.kept) =
      B.chart '' range (roundCurve (B.shape.keptLeft + B.δ / 8) (B.shape.keptRight + B.δ / 8)) := by
    rw [B.slidFamily_kept, range_comp]
  have ess : range (B.slidFamily B.slid) =
      B.chart '' range (roundCurve (B.shape.oldLeft + B.δ / 8) (B.shape.outRight - B.δ / 8)) := by
    rw [B.slidFamily_slid, range_comp]
  have hv : |((1 / 8 : ℝ), (0 : ℝ)).1| + |((1 / 8 : ℝ), (0 : ℝ)).2| < 1 := by norm_num
  have hv' : |((0 : ℝ), η).1| + |((0 : ℝ), η).2| < 1 := by
    simp only [abs_zero, zero_add, abs_of_nonneg hη0]
    exact hη1.trans_lt (by norm_num)
  have hslid : ∀ i, (i = B.kept ∨ i = B.slid) → range (B.slidFamily i) ⊆ B.chart '' B.window := by
    rintro i (rfl | rfl)
    · exact esk.trans_subset (image_mono hsk)
    · exact ess.trans_subset (image_mono hss)
  have htr : ∀ j, (j = B.kept ∨ j = B.slid) →
      range (B.translateCurve η j) ⊆ B.chart '' B.window := by
    rintro j (rfl | rfl)
    · exact hk.trans_subset (image_mono hwk)
    · exact ho.trans_subset (image_mono hwo)
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · by_cases h1 : i = B.kept
    · subst h1
      rw [esk, hk, inter_comm]
      exact B.ncard_round_inter (by linarith) (by linarith) (by linarith) hwk hsk
    by_cases h2 : i = B.slid
    · subst h2
      rw [ess, ho, inter_comm]
      exact B.ncard_round_inter (by linarith) (by linarith) (by linarith) hwo hss
    rw [B.slidFamily_of_ne h1 h2]
    exact B.isBandFamily.ncard_bandCurve_inter hv hv' (by simp [Prod.ext_iff]) i
  · by_cases hi : i = B.kept ∨ i = B.slid
    · by_cases hj : j = B.kept ∨ j = B.slid
      · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact absurd rfl hij
        · rw [esk, ho]
          exact (B.disjoint_round (disjoint_roundCurve_of_lt o5 (by linarith) (by linarith))
            hwo hsk).symm
        · rw [ess, hk]
          exact (B.disjoint_round (disjoint_roundCurve (by linarith) k5 (by linarith))
            hwk hss).symm
        · exact absurd rfl hij
      · exact Disjoint.mono_left (hslid i hi)
          (B.disjoint_bandCurve_window hv' (not_or.1 hj).1 (not_or.1 hj).2).symm
    · rw [B.slidFamily_of_ne (not_or.1 hi).1 (not_or.1 hi).2]
      by_cases hj : j = B.kept ∨ j = B.slid
      · exact Disjoint.mono_right (htr j hj)
          (B.disjoint_bandCurve_window hv (not_or.1 hi).1 (not_or.1 hi).2)
      · exact B.isBandFamily.disjoint_bandCurve hv hv' hij

end HS.SlideBase

end FloerAnalysis

end
