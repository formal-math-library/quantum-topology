import Canon.Lemmas.Checks.PlaneMap.Turn

/-!
# Cutting the disc along a chord

A chord of the unit disc is a simple curve between two points of the unit circle that otherwise
runs in the open disc.  It cuts the disc in two, and each part is the image of the disc under a map
that follows the boundary at constant speed.

## Main results

* `Checks.PlaneMap.exists_chord_map`: the map onto the part behind a chord.
* `Checks.PlaneMap.isCut_chord`: the chord as a crosscut of the unit circle.
-/

open Set Metric Topology Jordan

namespace Checks.PlaneMap

/-- The image of an interval under `turn` is an arc of the circle. -/
theorem isArc_turn {a b : ℝ} (hab : a < b) (hba : b < a + 1) :
    IsArc (turn '' Icc a b) (turn a) (turn b) :=
  IsArc.of_Icc hab continuous_turn.continuousOn
    ((injOn_turn a).mono (Icc_subset_Ico_right hba))

/-- Let the curve `c` be a chord from the end to the start of an arc of the circle.  Some map of the
disc onto the part which they bound follows first the arc and then the chord. -/
theorem exists_chord_map {a k n : ℝ} (hk : 0 < k) (hkn : k < n) {c : ℝ → ℂ}
    (hc : ContinuousOn c (Icc 0 1)) (hinj : InjOn c (Icc 0 1)) (h0 : c 0 = turn (a + k / n))
    (h1 : c 1 = turn a) (hball : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ ball (0 : ℂ) 1) :
    ∃ H : ℂ → ℂ, ContinuousOn H (closedBall 0 1) ∧ InjOn H (closedBall 0 1) ∧
      H '' ball 0 1 = inside (turn '' Icc a (a + k / n) ∪ c '' Icc 0 1) ∧
      (∀ s ∈ Icc 0 k, H (turn (s / (k + 1))) = turn (a + s / n)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, H (turn ((k + t) / (k + 1))) = c t := by
  have hn : 0 < n := hk.trans hkn
  have hk1 : 0 < k + 1 := by linarith
  set g : ℝ → ℂ := fun s => if s * (k + 1) ≤ k then turn (a + s * (k + 1) / n)
    else c (s * (k + 1) - k) with hg
  have hg1 : ∀ s, s * (k + 1) ≤ k → g s = turn (a + s * (k + 1) / n) := fun s hs => if_pos hs
  have hg2 : ∀ s, k ≤ s * (k + 1) → g s = c (s * (k + 1) - k) := fun s hs => by
    rcases hs.eq_or_lt with h | h
    · rw [hg1 s h.ge, ← h, sub_self, h0]
    · exact if_neg (not_le.2 h)
  have hgc : ContinuousOn g (Icc 0 1) := by
    have hcover : Icc (0 : ℝ) 1 = Icc 0 (k / (k + 1)) ∪ Icc (k / (k + 1)) 1 := by
      rw [Icc_union_Icc_eq_Icc (by positivity) ((div_le_one hk1).2 (by linarith))]
    rw [hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine ContinuousOn.congr (f := fun s => turn (a + s * (k + 1) / n)) ?_ fun s hs =>
        hg1 s ((le_div_iff₀ hk1).1 hs.2)
      exact (continuous_turn.comp (by fun_prop)).continuousOn
    · refine ContinuousOn.congr (f := fun s => c (s * (k + 1) - k)) ?_ fun s hs =>
        hg2 s ((div_le_iff₀ hk1).1 hs.1)
      refine hc.comp (by fun_prop) fun s hs => ⟨?_, ?_⟩
      · linarith [(div_le_iff₀ hk1).1 hs.1]
      · nlinarith [hs.2]
  have hg01 : g 0 = g 1 := by
    rw [hg1 0 (by simpa using hk.le), hg2 1 (by linarith)]
    simp [h1]
  have hc' : ∀ s, k < s * (k + 1) → s < 1 → c (s * (k + 1) - k) ∈ ball (0 : ℂ) 1 :=
    fun s hs hs1 => hball _ ⟨by linarith, by nlinarith⟩
  have hne : ∀ s t, s * (k + 1) ≤ k → k < t * (k + 1) → t < 1 → g s ≠ g t := by
    intro s t hs ht ht1 hst
    rw [hg1 s hs, hg2 t ht.le] at hst
    have h := hc' t ht ht1
    rw [← hst, mem_ball_zero_iff, norm_turn] at h
    exact lt_irrefl _ h
  have hginj : InjOn g (Ico 0 1) := by
    intro s hs t ht hst
    rcases le_or_gt (s * (k + 1)) k with hs1 | hs1 <;>
      rcases le_or_gt (t * (k + 1)) k with ht1 | ht1
    · rw [hg1 s hs1, hg1 t ht1] at hst
      have hmem : ∀ s ∈ Ico (0 : ℝ) 1, s * (k + 1) ≤ k → a + s * (k + 1) / n ∈ Ico a (a + 1) := by
        intro s hs hs1
        have h2 : s * (k + 1) / n < 1 := (div_lt_one hn).2 (hs1.trans_lt hkn)
        have h3 : 0 ≤ s * (k + 1) / n := div_nonneg (mul_nonneg hs.1 hk1.le) hn.le
        exact ⟨by linarith, by linarith⟩
      have h := injOn_turn a (hmem s hs hs1) (hmem t ht ht1) hst
      have h2 : s * (k + 1) / n = t * (k + 1) / n := by linarith
      exact mul_right_cancel₀ hk1.ne' ((div_left_inj' hn.ne').1 h2)
    · exact absurd hst (hne s t hs1 ht1 ht.2)
    · exact absurd hst.symm (hne t s ht1 hs1 hs.2)
    · rw [hg2 s hs1.le, hg2 t ht1.le] at hst
      have h := hinj ⟨by linarith, by nlinarith [hs.2]⟩ ⟨by linarith, by nlinarith [ht.2]⟩ hst
      exact mul_right_cancel₀ hk1.ne' (by linarith : s * (k + 1) = t * (k + 1))
  have hk' : ∀ s ∈ Icc 0 k, s / (k + 1) ∈ Icc (0 : ℝ) 1 ∧ s / (k + 1) * (k + 1) = s := by
    intro s hs
    exact ⟨⟨div_nonneg hs.1 hk1.le, (div_le_one hk1).2 (by linarith [hs.2])⟩,
      div_mul_cancel₀ _ hk1.ne'⟩
  have ht' : ∀ t ∈ Icc (0 : ℝ) 1, (k + t) / (k + 1) ∈ Icc (0 : ℝ) 1 ∧
      (k + t) / (k + 1) * (k + 1) = k + t := by
    intro t ht
    exact ⟨⟨div_nonneg (by linarith [ht.1]) hk1.le, (div_le_one hk1).2 (by linarith [ht.2])⟩,
      div_mul_cancel₀ _ hk1.ne'⟩
  have hval1 : ∀ s ∈ Icc 0 k, g (s / (k + 1)) = turn (a + s / n) := by
    intro s hs
    rw [hg1 _ ((hk' s hs).2.trans_le hs.2), (hk' s hs).2]
  have hval2 : ∀ t ∈ Icc (0 : ℝ) 1, g ((k + t) / (k + 1)) = c t := by
    intro t ht
    rw [hg2 _ (by rw [(ht' t ht).2]; linarith [ht.1]), (ht' t ht).2, add_sub_cancel_left]
  have himg : g '' Icc 0 1 = turn '' Icc a (a + k / n) ∪ c '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases le_or_gt (s * (k + 1)) k with hs1 | hs1
      · refine Or.inl ⟨_, ⟨?_, ?_⟩, (hg1 s hs1).symm⟩
        · linarith [div_nonneg (mul_nonneg hs.1 hk1.le) hn.le]
        · linarith [div_le_div_of_nonneg_right hs1 hn.le]
      · exact Or.inr ⟨_, ⟨by linarith, by nlinarith [hs.2]⟩, (hg2 s hs1.le).symm⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
      · have hs' : (s - a) * n ∈ Icc 0 k :=
          ⟨mul_nonneg (by linarith [hs.1]) hn.le, (le_div_iff₀ hn).1 (by linarith [hs.2])⟩
        refine ⟨(s - a) * n / (k + 1), (hk' _ hs').1, ?_⟩
        rw [hval1 _ hs', mul_div_cancel_right₀ _ hn.ne', add_sub_cancel]
      · exact ⟨_, (ht' t ht).1, hval2 t ht⟩
  obtain ⟨H, hH, hHinj, hHimg, hHg⟩ := exists_disc_map hgc hg01 hginj
  refine ⟨H, hH, hHinj, by rw [hHimg, himg], fun s hs => ?_, fun t ht => ?_⟩
  · rw [hHg _ (hk' s hs).1, hval1 s hs]
  · rw [hHg _ (ht' t ht).1, hval2 t ht]

/-- A chord between two points of the circle is a crosscut of the circle. -/
theorem isCut_chord {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {c : ℝ → ℂ}
    (hc : ContinuousOn c (Icc 0 1)) (hinj : InjOn c (Icc 0 1)) (h0 : c 0 = turn r)
    (h1 : c 1 = 1) (hball : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ ball (0 : ℂ) 1) :
    IsCut (sphere 0 1) (turn '' Icc 0 r) (turn '' Icc r 1) (c '' Icc 0 1) 1 (turn r) := by
  have harc := isArc_turn (a := r) (b := 1) hr1 (by linarith)
  refine ⟨isJordanCurve_sphere one_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using isArc_turn (a := 0) (b := r) hr (by linarith)
  · simpa using harc.symm
  · rw [← image_union, Icc_union_Icc_eq_Icc hr.le hr1.le]
    ext z
    refine ⟨fun ⟨s, _, hs⟩ => hs ▸ turn_mem_sphere s, fun hz => ?_⟩
    obtain ⟨s, hs, rfl⟩ := exists_turn_eq 0 hz
    exact ⟨s, by simpa using Ico_subset_Icc_self hs, rfl⟩
  · ext z
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, t, ht, hst⟩
      rcases ht.2.eq_or_lt with rfl | ht1
      · exact Or.inl (by rw [← hst, turn_one])
      · have h := injOn_turn 0 ⟨by linarith [ht.1], by linarith⟩ ⟨hs.1, by linarith [hs.2]⟩ hst
        have h2 : s = r := le_antisymm hs.2 (h ▸ ht.1)
        exact Or.inr (by rw [h2, mem_singleton_iff])
    · rintro (rfl | rfl)
      · exact ⟨⟨0, ⟨le_rfl, hr.le⟩, turn_zero⟩, 1, ⟨hr1.le, le_rfl⟩, turn_one⟩
      · exact ⟨⟨r, ⟨hr.le, le_rfl⟩, rfl⟩, r, ⟨le_rfl, hr1.le⟩, rfl⟩
  · rw [← h0, ← h1]
    exact IsArc.symm ⟨c, hc, hinj, rfl, rfl, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [inside_sphere one_pos]
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact Or.inr (Or.inr h0)
    rcases ht.2.eq_or_lt with rfl | ht1
    · exact Or.inr (Or.inl h1)
    · exact Or.inl (hball t ⟨ht0, ht1⟩)

end Checks.PlaneMap
