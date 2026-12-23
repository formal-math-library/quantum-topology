/-
The direction of a straightened zigzag along its levels.
-/
import Canon.Lemmas.DefectTQFT.Gray.ZigzagPlane
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Where a straightened zigzag runs backwards

A map of the plane that carries slanted lines to the levels of a zigzag, rising along the two
outer legs and falling along the middle one, is monotone in the last coordinate on every piece of
a level on which that coordinate is affine, and it rises there exactly when the middle of the
piece does not land inside the middle leg.

## Main results

* `DefectTQFT.eq_of_zigzagHeight_one`, `DefectTQFT.eq_of_zigzagHeight_two`,
  `DefectTQFT.lt_of_zigzagHeight_middle`: where a level crosses from one leg to the next.
* `DefectTQFT.zigzag_direction`: the direction along a piece of a level.
* `DefectTQFT.zigzag_direction_line`: the same along a slanted line continued upright outside the
  rectangle, where no piece has its middle at a crossing.
-/

open Set Filter Topology

namespace DefectTQFT

variable {w r X Z : ℝ}

/-- The three pieces of the level with the middle layer collapsed. -/
theorem zigzagLevel_cases (hw : 0 ≤ w) (Z : ℝ) :
    Z ≤ 1 ∧ zigzagLevel w Z = Z ∨ 1 ≤ Z ∧ Z ≤ 1 + w ∧ zigzagLevel w Z = 1 ∨
      1 + w ≤ Z ∧ zigzagLevel w Z = Z - w := by
  simp only [zigzagLevel]
  grind

/-- Between the ends of the levels a level meets the first cut at its own height. -/
theorem eq_of_zigzagHeight_one (hw : 0 ≤ w) (hr : r ∈ Ioo (0 : ℝ) 1)
    (h : zigzagHeight w 1 Z = r) : Z = r := by
  obtain ⟨h0, h1⟩ := hr
  rw [zigzagHeight] at h
  rcases zigzagLevel_cases hw Z with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [e] at h <;> grind

/-- Between the ends of the levels a level meets the second cut above the middle layer. -/
theorem eq_of_zigzagHeight_two (hw : 0 ≤ w) (hr : r ∈ Ioo (0 : ℝ) 1)
    (h : zigzagHeight w 2 Z = r) : Z = 1 + w + r := by
  obtain ⟨h0, h1⟩ := hr
  rw [zigzagHeight] at h
  rcases zigzagLevel_cases hw Z with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [e] at h <;> grind

/-- Inside the middle leg a level stays strictly between its two crossings. -/
theorem lt_of_zigzagHeight_middle (hw : 0 ≤ w) (hr : r ∈ Ioo (0 : ℝ) 1) (hX : X ∈ Ioo (1 : ℝ) 2)
    (h : zigzagHeight w X Z = r) : r < Z ∧ Z < 1 + w + r := by
  obtain ⟨h0, h1⟩ := hr
  obtain ⟨h2, h3⟩ := hX
  rw [zigzagHeight] at h
  rcases zigzagLevel_cases hw Z with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [e] at h <;>
    constructor <;> grind

/-- Left of the second cut a level does not go below the first crossing. -/
theorem zigzagHeight_lt (hw : 0 ≤ w) (hr : r < 1) (hr₀ : 0 < r) (hX : X < 2) (hZ : Z < r) :
    zigzagHeight w X Z < r := by
  rcases zigzagLevel_cases hw Z with ⟨_, e⟩ | ⟨h, _, e⟩ | ⟨h, e⟩
  · rw [zigzagHeight, e, max_eq_left (show Z - 1 ≤ 0 by linarith), add_zero]
    exact max_lt ((min_le_right _ _).trans_lt (by linarith [abs_nonneg (X - 1)])) (by linarith)
  all_goals linarith

/-- Right of the first cut a level does not go above the second crossing. -/
theorem lt_zigzagHeight (hw : 0 ≤ w) (hr : r < 1) (hr₀ : 0 < r) (hX : 1 < X)
    (hZ : 1 + w + r < Z) : r < zigzagHeight w X Z := by
  rcases zigzagLevel_cases hw Z with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, e⟩
  · linarith
  · linarith
  rw [zigzagHeight, e, abs_of_pos (sub_pos.2 hX)]
  rcases le_or_gt X 2 with h2 | h2
  · exact (lt_min (by linarith) (by linarith)).trans_le (le_max_left _ _)
  · exact lt_max_of_lt_right (by linarith [le_max_right (0 : ℝ) (Z - w - 1)])

/-- A horizontal line meets each level finitely often. -/
theorem finite_zigzagHeight (hr : r ∈ Ioo (0 : ℝ) 1) :
    {X | zigzagHeight w X Z = r}.Finite := by
  obtain ⟨h0, h1⟩ := hr
  refine (({r, zigzagLevel w Z + 1 - r, r + 1 - zigzagLevel w Z,
    r + 2 - max 0 (zigzagLevel w Z - 1)} : Set ℝ).toFinite).subset fun X hX => ?_
  simp only [mem_ofPred_eq, zigzagHeight] at hX
  simp only [mem_insert_iff, mem_singleton_iff]
  grind

/-- The direction along a piece of a level: the last coordinate does not stand still, and it rises
exactly where the middle of the piece is outside the open middle leg. -/
theorem zigzag_direction {δ σ : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w) {P : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hlev : ∀ p : ℝ × ℝ, p.2 ∈ Icc 0 (2 + w) →
      max δ (min (1 - δ) (zigzagHeight w (P p).1 (P p).2)) =
        max δ (min (1 - δ) (p.1 - 2 + σ * p.2)))
    (hdir : ∀ p p' : ℝ × ℝ, p.2 ∈ Icc 0 (2 + w) → p'.2 ∈ Icc 0 (2 + w) →
      ∀ r ∈ Ioo δ (1 - δ), p.1 - 2 + σ * p.2 = r → p'.1 - 2 + σ * p'.2 = r →
        (P p).2 < (P p').2 →
          ((P p).1 ≤ 1 ∧ (P p').1 ≤ 1 ∨ 2 ≤ (P p).1 ∧ 2 ≤ (P p').1 → p.2 < p'.2) ∧
            ((P p).1 ∈ Icc 1 2 → (P p').1 ∈ Icc 1 2 → p'.2 < p.2))
    {y : ℝ} (hy : y ∈ Ioo δ (1 - δ)) {z z' : ℝ} (hz : 0 ≤ z) (hzz : z < z') (hz' : z' ≤ 2 + w)
    (haff : ∀ t ∈ Icc (0 : ℝ) 1,
      (P (y + 2 - σ * ((1 - t) * z + t * z'), (1 - t) * z + t * z')).2 =
        (1 - t) * (P (y + 2 - σ * z, z)).2 + t * (P (y + 2 - σ * z', z')).2) :
    (P (y + 2 - σ * z, z)).2 ≠ (P (y + 2 - σ * z', z')).2 ∧
      ((P (y + 2 - σ * z, z)).2 < (P (y + 2 - σ * z', z')).2 ↔
        (P (y + 2 - σ * ((z + z') / 2), (z + z') / 2)).1 ∉ Ioo 1 2) := by
  set line : ℝ → ℝ × ℝ := fun s => (y + 2 - σ * s, s) with hline
  set a := (P (line z)).2
  set b := (P (line z')).2
  set m := (z + z') / 2 with hm
  have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hδ.trans hy.1, hy.2.trans (by linarith)⟩
  have hmem : ∀ s ∈ Icc z z', s ∈ Icc 0 (2 + w) := fun s hs =>
    ⟨hz.trans hs.1, hs.2.trans hz'⟩
  have height : ∀ s ∈ Icc z z', zigzagHeight w (P (line s)).1 (P (line s)).2 = y := fun s hs => by
    have h := hlev (line s) (hmem s hs)
    rw [show (line s).1 - 2 + σ * (line s).2 = y by simp [hline]; ring,
      min_eq_right hy.2.le, max_eq_right hy.1.le] at h
    rcases le_or_gt (zigzagHeight w (P (line s)).1 (P (line s)).2) δ with h1 | h1
    · rw [max_eq_left ((min_le_right _ _).trans h1)] at h
      exact absurd h hy.1.ne
    rcases le_or_gt (1 - δ) (zigzagHeight w (P (line s)).1 (P (line s)).2) with h2 | h2
    · rw [min_eq_left h2, max_eq_right (by linarith [hy.1, hy.2])] at h
      exact absurd h hy.2.ne'
    · rwa [min_eq_right h2.le, max_eq_right h1.le] at h
  have val : ∀ s ∈ Icc z z', (P (line s)).2 = a + (s - z) / (z' - z) * (b - a) := fun s hs => by
    have hpos : 0 < z' - z := sub_pos.2 hzz
    have h := haff ((s - z) / (z' - z))
      ⟨div_nonneg (sub_nonneg.2 hs.1) hpos.le, (div_le_one hpos).2 (by linarith [hs.2])⟩
    have e : (1 - (s - z) / (z' - z)) * z + (s - z) / (z' - z) * z' = s := by field_simp; ring
    rw [e] at h
    exact h.trans (by ring)
  have pair : ∀ s ∈ Icc z z', ∀ s' ∈ Icc z z', (P (line s)).2 < (P (line s')).2 →
      ((P (line s)).1 ≤ 1 ∧ (P (line s')).1 ≤ 1 ∨ 2 ≤ (P (line s)).1 ∧ 2 ≤ (P (line s')).1 →
        s < s') ∧
        ((P (line s)).1 ∈ Icc 1 2 → (P (line s')).1 ∈ Icc 1 2 → s' < s) := fun s hs s' hs' h =>
    hdir (line s) (line s') (hmem s hs) (hmem s' hs') y hy (by simp [hline]; ring)
      (by simp [hline]; ring) h
  have hcont : Continuous fun s => (P (line s)).1 :=
    continuous_fst.comp (P.continuous.comp (by fun_prop))
  have hne : a ≠ b := by
    intro e
    have hc : ∀ s ∈ Icc z z', (P (line s)).2 = a := fun s hs => by rw [val s hs, e]; ring
    have hsub : ((fun s => (P (line s)).1) '' Icc z z').Subsingleton := by
      refine not_nontrivial_iff.1 fun h => IsPreconnected.infinite_of_nontrivial
        (isPreconnected_Icc.image _ hcont.continuousOn) h
        ((finite_zigzagHeight (w := w) (Z := a) hy').subset ?_)
      rintro _ ⟨s, hs, rfl⟩
      simpa [hc s hs] using height s hs
    have h1 := hsub ⟨z, left_mem_Icc.2 hzz.le, rfl⟩ ⟨z', right_mem_Icc.2 hzz.le, rfl⟩
    exact hzz.ne (congrArg Prod.snd (P.injective (a₁ := line z) (a₂ := line z') (Prod.ext h1 e)))
  have hm₀ : m ∈ Icc z z' := ⟨by linarith, by linarith⟩
  have near : ∀ {U : Set ℝ}, IsOpen U → (P (line m)).1 ∈ U →
      ∃ s ∈ Icc z z', ∃ s' ∈ Icc z z', s < m ∧ m < s' ∧ (P (line s)).1 ∈ U ∧
        (P (line s')).1 ∈ U := fun {U} hU hx => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hcont) m hx
    set e := min (ε / 2) ((z' - z) / 4) with he
    have he0 : 0 < e := lt_min (half_pos hε) (by linarith)
    have he1 : e ≤ (z' - z) / 4 := min_le_right _ _
    have he2 : e < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    exact ⟨m - e, ⟨by linarith, by linarith⟩, m + e, ⟨by linarith, by linarith⟩, by linarith,
      by linarith, hball (by simpa [Real.dist_eq, abs_of_pos he0] using he2),
      hball (by simpa [Real.dist_eq, abs_of_pos he0] using he2)⟩
  have mono : ∀ s ∈ Icc z z', ∀ s' ∈ Icc z z', s < s' →
      (a < b → (P (line s)).2 < (P (line s')).2) ∧ (b < a → (P (line s')).2 < (P (line s)).2) :=
    fun s hs s' hs' h => by
      rw [val s hs, val s' hs']
      have : (s - z) / (z' - z) < (s' - z) / (z' - z) :=
        div_lt_div_of_pos_right (by linarith) (sub_pos.2 hzz)
      constructor <;> intro <;> nlinarith
  refine ⟨hne, fun hab hX => ?_, fun hX => ?_⟩
  · obtain ⟨s, hs, s', hs', h1, h2, hU, hU'⟩ := near isOpen_Ioo hX
    exact lt_asymm (h1.trans h2) ((pair s hs s' hs' ((mono s hs s' hs' (h1.trans h2)).1 hab)).2
      (Ioo_subset_Icc_self hU) (Ioo_subset_Icc_self hU'))
  · refine (lt_or_gt_of_ne hne).resolve_right fun hba => ?_
    rcases lt_trichotomy (P (line m)).1 1 with hX1 | hX1 | hX1
    · obtain ⟨s, hs, s', hs', h1, h2, hU, hU'⟩ := near isOpen_Iio hX1
      exact lt_asymm (h1.trans h2) ((pair s' hs' s hs ((mono s hs s' hs' (h1.trans h2)).2 hba)).1
        (.inl ⟨le_of_lt hU', le_of_lt hU⟩))
    · have hcross := eq_of_zigzagHeight_one hw hy' (hX1 ▸ height m hm₀)
      obtain ⟨-, -, s', hs', -, h2, -, hU'⟩ := near isOpen_Iio
        (show (P (line m)).1 ∈ Iio 2 by rw [hX1]; norm_num)
      have hlt := (mono m hm₀ s' hs' h2).2 hba
      have : (P (line s')).1 ≤ 1 := not_lt.1 fun h =>
        absurd (lt_of_zigzagHeight_middle hw hy' ⟨h, hU'⟩ (height s' hs')).1
          (by linarith)
      exact lt_asymm h2 ((pair s' hs' m hm₀ hlt).1 (.inl ⟨this, hX1.le⟩))
    rcases lt_trichotomy (P (line m)).1 2 with hX2 | hX2 | hX2
    · exact hX ⟨hX1, hX2⟩
    · have hcross := eq_of_zigzagHeight_two hw hy' (hX2 ▸ height m hm₀)
      obtain ⟨s, hs, -, -, h1, -, hU, -⟩ := near isOpen_Ioi
        (show (P (line m)).1 ∈ Ioi 1 by rw [hX2]; norm_num)
      have hlt := (mono s hs m hm₀ h1).2 hba
      have : 2 ≤ (P (line s)).1 := not_lt.1 fun h =>
        absurd (lt_of_zigzagHeight_middle hw hy' ⟨hU, h⟩ (height s hs)).2
          (by linarith)
      exact lt_asymm h1 ((pair m hm₀ s hs hlt).1 (.inr ⟨hX2.ge, this⟩))
    · obtain ⟨s, hs, s', hs', h1, h2, hU, hU'⟩ := near isOpen_Ioi hX2
      exact lt_asymm (h1.trans h2) ((pair s' hs' s hs ((mono s hs s' hs' (h1.trans h2)).2 hba)).1
        (.inr ⟨le_of_lt hU', le_of_lt hU⟩))

/-- Along slanted lines continued upright below and above the rectangle, outside which the map
moves nothing, the same holds on every piece, and no middle of a piece lands on a crossing. -/
theorem zigzag_direction_line {δ : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w) {P : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hfix : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 3 ∨ p.2 ∉ Ioo 0 (2 + w) → P p = p)
    (hlev : ∀ p : ℝ × ℝ, p.2 ∈ Icc 0 (2 + w) →
      max δ (min (1 - δ) (zigzagHeight w (P p).1 (P p).2)) =
        max δ (min (1 - δ) (p.1 - 2 + 2 / (2 + w) * p.2)))
    (hdir : ∀ p p' : ℝ × ℝ, p.2 ∈ Icc 0 (2 + w) → p'.2 ∈ Icc 0 (2 + w) →
      ∀ r ∈ Ioo δ (1 - δ), p.1 - 2 + 2 / (2 + w) * p.2 = r →
        p'.1 - 2 + 2 / (2 + w) * p'.2 = r → (P p).2 < (P p').2 →
          ((P p).1 ≤ 1 ∧ (P p').1 ≤ 1 ∨ 2 ≤ (P p).1 ∧ 2 ≤ (P p').1 → p.2 < p'.2) ∧
            ((P p).1 ∈ Icc 1 2 → (P p').1 ∈ Icc 1 2 → p'.2 < p.2))
    {y : ℝ} (hy : y ∈ Ioo δ (1 - δ)) {z z' : ℝ} (hzz : z < z') {line : ℝ → ℝ × ℝ}
    (hline : ∀ s, line s = (y + 2 - 2 / (2 + w) * max 0 (min (2 + w) s), s))
    (haff : ∀ t ∈ Icc (0 : ℝ) 1, (P (line ((1 - t) * z + t * z'))).2 =
        (1 - t) * (P (line z)).2 + t * (P (line z')).2) :
    (P (line z)).2 ≠ (P (line z')).2 ∧
      ((P (line z)).2 < (P (line z')).2 ↔ (P (line ((z + z') / 2))).1 ∉ Ioo 1 2) ∧
      (P (line ((z + z') / 2))).1 ≠ 1 ∧ (P (line ((z + z') / 2))).1 ≠ 2 := by
  set a := (P (line z)).2 with ha
  set b := (P (line z')).2 with hb
  set m := (z + z') / 2 with hm
  have hpos : (0 : ℝ) < z' - z := sub_pos.2 hzz
  have val : ∀ s ∈ Icc z z', (P (line s)).2 = a + (s - z) / (z' - z) * (b - a) := fun s hs => by
    have h := haff ((s - z) / (z' - z))
      ⟨div_nonneg (sub_nonneg.2 hs.1) hpos.le, (div_le_one hpos).2 (by linarith [hs.2])⟩
    rw [show (1 - (s - z) / (z' - z)) * z + (s - z) / (z' - z) * z' = s by field_simp; ring] at h
    exact h.trans (by ring)
  have out : ∀ s, s ∉ Ioo 0 (2 + w) → P (line s) = line s := fun s hs =>
    hfix _ (.inr (by rwa [hline]))
  have hσ : 2 / (2 + w) * (2 + w) = 2 := div_mul_cancel₀ _ (by linarith)
  by_cases hmid : m ∈ Ioo 0 (2 + w)
  swap
  · -- the middle is outside the rectangle
    have hvm := val m ⟨by linarith, by linarith⟩
    rw [show (m - z) / (z' - z) = 1 / 2 by field_simp; linarith, out m hmid, hline] at hvm
    simp only at hvm
    obtain ⟨hlt, hX⟩ : a < b ∧ ((P (line m)).1 = y + 2 ∨ (P (line m)).1 = y) := by
      rw [out m hmid, hline]
      simp only [mem_Ioo, not_and_or, not_lt] at hmid
      rcases hmid with h | h
      · refine ⟨?_, .inl (by rw [max_eq_left ((min_le_right _ _).trans h), mul_zero, sub_zero])⟩
        have : a = z := by
          rw [ha, out z fun h' => by linarith [h'.1], hline]
        linarith
      · refine ⟨?_, .inr (by
          rw [min_eq_left h, max_eq_right (by linarith), hσ, add_sub_cancel_right])⟩
        have : b = z' := by
          rw [hb, out z' fun h' => by linarith [h'.2], hline]
        linarith
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨hlt.ne, iff_of_true hlt fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      rcases hX with e | e <;> rw [e] at h
    exacts [by linarith [h.2], by linarith [h.1], by linarith, by linarith, by
      linarith, by linarith]
  -- a piece inside the rectangle around the middle
  set d := min (min m (2 + w - m)) ((z' - z) / 2) with hd
  have hd0 : 0 < d := lt_min (lt_min hmid.1 (sub_pos.2 hmid.2)) (by linarith)
  have hd1 : d ≤ m := (min_le_left _ _).trans (min_le_left _ _)
  have hd2 : d ≤ 2 + w - m := (min_le_left _ _).trans (min_le_right _ _)
  have hd3 : d ≤ (z' - z) / 2 := min_le_right _ _
  have inside : ∀ s, s ∈ Icc (m - d) (m + d) →
      line s = (y + 2 - 2 / (2 + w) * s, s) := fun s hs => by
    rw [hline, min_eq_right (by linarith [hs.2]), max_eq_right (by linarith [hs.1])]
  have sub : ∀ s ∈ Icc (m - d) (m + d), s ∈ Icc z z' := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have key := zigzag_direction hδ hw hlev hdir hy (z := m - d) (z' := m + d) (by linarith)
    (by linarith) (by linarith) fun t ht => by
      have hs : (1 - t) * (m - d) + t * (m + d) ∈ Icc (m - d) (m + d) :=
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      rw [← inside _ hs, ← inside _ (left_mem_Icc.2 (by linarith)),
        ← inside _ (right_mem_Icc.2 (by linarith)), val _ (sub _ hs),
        val _ (sub _ (left_mem_Icc.2 (by linarith))), val _ (sub _ (right_mem_Icc.2 (by linarith)))]
      ring
  rw [← inside _ (left_mem_Icc.2 (by linarith)), ← inside _ (right_mem_Icc.2 (by linarith)),
    show (m - d + (m + d)) / 2 = m by ring, ← inside m ⟨by linarith, by linarith⟩,
    val _ (sub _ (left_mem_Icc.2 (by linarith))),
    val _ (sub _ (right_mem_Icc.2 (by linarith)))] at key
  obtain ⟨k1, k2⟩ := key
  have hab : a ≠ b := fun e => k1 (by rw [e]; ring)
  have hdiv : (m - d - z) / (z' - z) < (m + d - z) / (z' - z) :=
    div_lt_div_of_pos_right (by linarith) hpos
  refine ⟨hab, Iff.trans ⟨fun h => by nlinarith, fun h => by
    rcases lt_or_gt_of_ne hab with h' | h'
    · exact h'
    · nlinarith⟩ k2, ?_⟩
  -- at a crossing the level turns
  have height : ∀ s ∈ Icc (m - d) (m + d),
      zigzagHeight w (P (line s)).1 (P (line s)).2 = y := fun s hs => by
    have hs' := hlev (line s) (by
      rw [hline]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    rw [inside s hs] at hs' ⊢
    obtain ⟨h0, h1⟩ := hy
    simp only [show y + 2 - 2 / (2 + w) * s - 2 + 2 / (2 + w) * s = y by ring] at hs'
    grind
  have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hδ.trans hy.1, hy.2.trans (by linarith)⟩
  have hcont : Continuous fun s => (P (line s)).1 :=
    continuous_fst.comp (P.continuous.comp (by simp only [funext hline]; fun_prop))
  have side : ∀ {U : Set ℝ}, IsOpen U → (P (line m)).1 ∈ U → ∀ up : Bool,
      ∃ s ∈ Icc (m - d) (m + d), (P (line s)).1 ∈ U ∧
        if up then (P (line m)).2 < (P (line s)).2 else (P (line s)).2 < (P (line m)).2 := by
    intro U hU hx up
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hcont) m hx
    set e := min (ε / 2) d with he
    have he0 : 0 < e := lt_min (half_pos hε) hd0
    have he1 : e < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have he2 : e ≤ d := min_le_right _ _
    have hmem : ∀ s, |s - m| ≤ e → s ∈ Icc (m - d) (m + d) ∧ (P (line s)).1 ∈ U := fun s hs =>
      ⟨⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩,
        hball (by simpa [Real.dist_eq] using hs.trans_lt he1)⟩
    have lin : (P (line (m + e))).2 - (P (line m)).2 = e / (z' - z) * (b - a) ∧
        (P (line (m - e))).2 - (P (line m)).2 = -(e / (z' - z) * (b - a)) := by
      constructor <;> rw [val _ (sub _ (hmem _ (by simp [abs_of_pos he0])).1),
        val _ (sub _ ⟨by linarith, by linarith⟩)] <;> ring
    have hq : 0 < e / (z' - z) := div_pos he0 hpos
    rcases lt_or_gt_of_ne hab with h | h <;> cases up
    · exact ⟨m - e, (hmem _ (by simp [abs_of_pos he0])).1, (hmem _ (by simp [abs_of_pos he0])).2,
        by simp; nlinarith [lin.2]⟩
    · exact ⟨m + e, (hmem _ (by simp [abs_of_pos he0])).1, (hmem _ (by simp [abs_of_pos he0])).2,
        by simp; nlinarith [lin.1]⟩
    · exact ⟨m + e, (hmem _ (by simp [abs_of_pos he0])).1, (hmem _ (by simp [abs_of_pos he0])).2,
        by simp; nlinarith [lin.1]⟩
    · exact ⟨m - e, (hmem _ (by simp [abs_of_pos he0])).1, (hmem _ (by simp [abs_of_pos he0])).2,
        by simp; nlinarith [lin.2]⟩
  have hm' := height m ⟨by linarith, by linarith⟩
  constructor <;> intro e
  · have hc := eq_of_zigzagHeight_one hw hy' (e ▸ hm')
    obtain ⟨s, hs, hU, hlt⟩ := side isOpen_Iio
      (show (P (line m)).1 ∈ Iio 2 by rw [e]; norm_num) false
    have h := height s hs
    obtain ⟨h0, h1⟩ := hy'
    simp only [Bool.false_eq_true, if_false] at hlt
    exact (zigzagHeight_lt hw h1 h0 hU (hlt.trans_eq hc)).ne h
  · have hc := eq_of_zigzagHeight_two hw hy' (e ▸ hm')
    obtain ⟨s, hs, hU, hlt⟩ := side isOpen_Ioi
      (show (P (line m)).1 ∈ Ioi 1 by rw [e]; norm_num) true
    have h := height s hs
    obtain ⟨h0, h1⟩ := hy'
    simp only [if_true] at hlt
    exact (lt_zigzagHeight hw h1 h0 hU (hc.symm.trans_lt hlt)).ne' h

end DefectTQFT
