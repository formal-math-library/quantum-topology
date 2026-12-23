/-
Lines through the gaps between finitely many levels.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.Lines

/-!
# Gaps between levels

Finitely many levels `c`, each with the band `|v - c| < w` taken out, leave gaps of heights; the
outermost ones are capped at `±100`.  The line through a gap comes in from depth on the lower copy,
climbs the segment at depth zero and leaves on the upper copy; at a cap it goes straight on.

## Main definitions

* `Sutured.GoodSurface.gapDepth`, `Sutured.GoodSurface.gapRise`: the line through a gap.

## Main results

* `Sutured.GoodSurface.exists_gaps`: the gaps.
* `Sutured.GoodSurface.gap_annulus_iff`, `Sutured.GoodSurface.gap_plus_iff`,
  `Sutured.GoodSurface.gap_minus_iff`: what the line meets, in the parameter.
-/

open Set Function

noncomputable section

namespace Sutured.GoodSurface

/-- The depth along the line through a gap of length `L` with copies at the real ends. -/
def gapDepth (L : ℝ) (low high : Bool) (s : ℝ) : ℝ :=
  (if low then max (-s) 0 else 0) + (if high then max (s - L) 0 else 0)

/-- The height above the lower end along the line through a gap. -/
def gapRise (L : ℝ) (low high : Bool) (s : ℝ) : ℝ :=
  s + (if low then max (-s) 0 else 0) - (if high then max (s - L) 0 else 0)

theorem continuous_gapDepth (L : ℝ) (low high : Bool) : Continuous (gapDepth L low high) := by
  unfold gapDepth
  cases low <;> cases high <;> simp <;> fun_prop

theorem continuous_gapRise (L : ℝ) (low high : Bool) : Continuous (gapRise L low high) := by
  unfold gapRise
  cases low <;> cases high <;> simp <;> fun_prop

variable {L : ℝ} (low high : Bool) (hL : 0 < L) (s : ℝ)
include hL

/-- A line is on the segment or on one of its copies. -/
theorem gap_cases :
    (gapDepth L low high s = 0 ∧ gapRise L low high s = s ∧ (low = true → 0 ≤ s) ∧
        (high = true → s ≤ L)) ∨
      (low = true ∧ s < 0 ∧ gapDepth L low high s = -s ∧ gapRise L low high s = 0) ∨
      (high = true ∧ L < s ∧ gapDepth L low high s = s - L ∧ gapRise L low high s = L) := by
  unfold gapDepth gapRise
  rcases lt_or_ge s 0 with h₀ | h₀
  · have e₁ : max (-s) 0 = -s := max_eq_left (by linarith)
    have e₂ : max (s - L) 0 = 0 := max_eq_right (by linarith)
    cases low
    · exact Or.inl ⟨by simp [e₂], by simp [e₂], by simp, fun _ => by linarith⟩
    · exact Or.inr (Or.inl ⟨rfl, h₀, by simp [e₁, e₂], by simp [e₁, e₂]⟩)
  rcases le_or_gt s L with h₁ | h₁
  · have e₁ : max (-s) 0 = 0 := max_eq_right (by linarith)
    have e₂ : max (s - L) 0 = 0 := max_eq_right (by linarith)
    exact Or.inl ⟨by simp [e₁, e₂], by simp [e₁, e₂], fun _ => h₀, fun _ => h₁⟩
  · have e₁ : max (-s) 0 = 0 := max_eq_right (by linarith)
    have e₂ : max (s - L) 0 = s - L := max_eq_left (by linarith)
    cases high
    · exact Or.inl ⟨by simp [e₁], by simp [e₁], fun _ => h₀, by simp⟩
    · exact Or.inr (Or.inr ⟨rfl, h₁, by simp [e₁, e₂], by simp [e₁, e₂]⟩)

theorem gapDepth_nonneg : 0 ≤ gapDepth L low high s := by
  rcases gap_cases low high hL s with ⟨h, -⟩ | ⟨-, h', h, -⟩ | ⟨-, h', h, -⟩ <;> rw [h] <;> linarith

theorem le_gapRise (hlow : low = true) : 0 ≤ gapRise L low high s := by
  rcases gap_cases low high hL s with ⟨-, e, h, -⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> rw [e]
  exacts [h hlow, hL.le]

theorem gapRise_le (hhigh : high = true) : gapRise L low high s ≤ L := by
  rcases gap_cases low high hL s with ⟨-, e, -, h⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> rw [e]
  exacts [h hhigh, hL.le]

omit s in
/-- The parameter is read off from depth and height. -/
theorem gap_injective : Injective fun s => (gapDepth L low high s, gapRise L low high s) := by
  intro s t h
  obtain ⟨hd, hr⟩ := Prod.ext_iff.1 h
  simp only at hd hr
  rcases gap_cases low high hL s with ⟨e, e', -, -⟩ | ⟨-, k, e, e'⟩ | ⟨-, k, e, e'⟩ <;>
    rcases gap_cases low high hL t with ⟨f, f', -, -⟩ | ⟨-, k', f, f'⟩ | ⟨-, k', f, f'⟩ <;>
      rw [e, f] at hd <;> rw [e', f'] at hr <;> linarith

/-- The annulus on the line. -/
theorem gap_annulus_iff {α : ℝ} (hlow : low = false → 2 < α) (hhigh : high = false → α < L) :
    (gapDepth L low high s = 0 ∧ gapRise L low high s ∈ Icc (α - 2) α) ↔
      s ∈ Icc 0 L ∧ s ∈ Icc (α - 2) α := by
  rcases gap_cases low high hL s with ⟨e, e', h₀, h₁⟩ | ⟨-, k, e, -⟩ | ⟨-, k, e, -⟩ <;> rw [e]
  · rw [e', and_iff_right rfl]
    refine ⟨fun h => ⟨⟨?_, ?_⟩, h⟩, fun h => h.2⟩
    · cases low
      exacts [by linarith [hlow rfl, h.1], h₀ rfl]
    · cases high
      exacts [by linarith [hhigh rfl, h.2], h₁ rfl]
  · exact iff_of_false (fun h => by linarith [h.1]) fun h => h.1.1.not_gt k
  · exact iff_of_false (fun h => by linarith [h.1]) fun h => h.1.2.not_gt k

/-- The part above on the line. -/
theorem gap_plus_iff {α : ℝ} (hlow : low = false → 2 < α) (hhigh : high = false → α < L) :
    ((gapDepth L low high s = 0 ∧ α ≤ gapRise L low high s) ∨
        (high = true ∧ gapRise L low high s = L)) ↔ upperEnd L α ≤ s := by
  have hk : upperEnd L α ≤ s ↔ 0 ≤ s ∧ (L ≤ s ∨ α ≤ s) := by
    rw [upperEnd, max_le_iff, min_le_iff]
  rw [hk]
  rcases gap_cases low high hL s with ⟨e, e', h₀, h₁⟩ | ⟨-, k, e, e'⟩ | ⟨hh, k, e, e'⟩ <;> rw [e, e']
  · constructor
    · rintro (⟨-, h⟩ | ⟨-, h⟩)
      · refine ⟨?_, Or.inr h⟩
        cases low
        exacts [by linarith [hlow rfl], h₀ rfl]
      · exact ⟨h ▸ hL.le, Or.inl h.ge⟩
    · rintro ⟨-, h | h⟩
      · cases high
        · exact Or.inl ⟨rfl, by linarith [hhigh rfl]⟩
        · exact Or.inr ⟨rfl, le_antisymm (h₁ rfl) h⟩
      · exact Or.inl ⟨rfl, h⟩
  · refine iff_of_false ?_ fun h => h.1.not_gt k
    rintro (⟨h, -⟩ | ⟨-, h⟩) <;> linarith
  · exact iff_of_true (Or.inr ⟨hh, rfl⟩) ⟨by linarith, Or.inl k.le⟩

/-- The part below on the line. -/
theorem gap_minus_iff {α : ℝ} (hlow : low = false → 2 < α) (hhigh : high = false → α < L) :
    ((gapDepth L low high s = 0 ∧ gapRise L low high s ≤ α - 2) ∨
        (low = true ∧ gapRise L low high s = 0)) ↔ s ≤ lowerEnd L α := by
  have hk : s ≤ lowerEnd L α ↔ s ≤ 0 ∨ (s ≤ L ∧ s ≤ α - 2) := by
    rw [lowerEnd, le_max_iff, le_min_iff]
  rw [hk]
  rcases gap_cases low high hL s with ⟨e, e', h₀, h₁⟩ | ⟨hl, k, e, e'⟩ | ⟨-, k, e, e'⟩ <;> rw [e, e']
  · constructor
    · rintro (⟨-, h⟩ | ⟨-, h⟩)
      · refine Or.inr ⟨?_, h⟩
        cases high
        exacts [by linarith [hhigh rfl], h₁ rfl]
      · exact Or.inl h.le
    · rintro (h | ⟨-, h⟩)
      · cases low
        · exact Or.inl ⟨rfl, by linarith [hlow rfl]⟩
        · exact Or.inr ⟨rfl, le_antisymm h (h₀ rfl)⟩
      · exact Or.inl ⟨rfl, h⟩
  · exact iff_of_true (Or.inr ⟨hl, rfl⟩) (Or.inl k.le)
  · refine iff_of_false ?_ ?_
    · rintro (⟨h, -⟩ | ⟨-, h⟩) <;> linarith
    · rintro (h | ⟨h, -⟩) <;> linarith

omit hL s in
/-- **The gaps** between levels in `[-3, 3]` that are further apart than four widths. -/
theorem exists_gaps (levels : Finset ℝ) {w : ℝ} (hw : 0 < w) (hw1 : ∀ c ∈ levels, w < 1)
    (hbd : ∀ c ∈ levels, |c| ≤ 3) (hsep : ∀ c ∈ levels, ∀ c' ∈ levels, c ≠ c' → 4 * w < |c - c'|) :
    ∃ (J : Type) (_ : Finite J) (lo hi : J → ℝ), (∀ j, lo j < hi j) ∧
      (∀ j, (lo j = -100 ∨ ∃ c ∈ levels, lo j = c + w) ∧
        (hi j = 100 ∨ ∃ c ∈ levels, hi j = c - w)) ∧
      (∀ j, ∀ c ∈ levels, c + w ≤ lo j ∨ hi j ≤ c - w) ∧
      (∀ i j, i ≠ j → (hi i < lo j ∧ lo j ≠ -100 ∧ hi i ≠ 100) ∨
        (hi j < lo i ∧ lo i ≠ -100 ∧ hi j ≠ 100)) ∧
      ∀ v, (∀ c ∈ levels, w ≤ |v - c|) →
        ∃ j, (lo j ≤ v ∨ lo j = -100) ∧ (v ≤ hi j ∨ hi j = 100) := by
  classical
  let lows := insert (-100 : ℝ) (levels.image (· + w))
  have hlow : ∀ l ∈ lows, (l = -100 ∨ ∃ c ∈ levels, l = c + w) ∧ l < 100 := by
    intro l hl
    rcases Finset.mem_insert.1 hl with rfl | h
    · exact ⟨Or.inl rfl, by norm_num⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
      exact ⟨Or.inr ⟨c, hc, rfl⟩, by linarith [(abs_le.1 (hbd c hc)).2, hw1 c hc]⟩
  have hnext : ∀ l : ↥lows, ∃ h, (l : ℝ) < h ∧ (h = 100 ∨ ∃ c ∈ levels, h = c - w) ∧
      ∀ c ∈ levels, c + w ≤ l ∨ h ≤ c - w := by
    rintro ⟨l, hl⟩
    obtain ⟨hl', hl100⟩ := hlow l hl
    let highs := (insert (100 : ℝ) (levels.image (· - w))).filter (l < ·)
    have hne : highs.Nonempty :=
      ⟨100, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hl100⟩⟩
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 (highs.min'_mem hne)
    refine ⟨highs.min' hne, h₂, ?_, fun c hc => or_iff_not_imp_left.2 fun h => ?_⟩
    · rcases Finset.mem_insert.1 h₁ with h | h
      · exact Or.inl h
      · obtain ⟨c, hc, e⟩ := Finset.mem_image.1 h
        exact Or.inr ⟨c, hc, e.symm⟩
    · refine highs.min'_le _ (Finset.mem_filter.2
        ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc), ?_⟩)
      rcases hl' with rfl | ⟨c₀, hc₀, rfl⟩
      · linarith [(abs_le.1 (hbd c hc)).1, hw1 c hc]
      · have hne' : c₀ ≠ c := fun e => h (show c + w ≤ c₀ + w by rw [e])
        rcases abs_cases (c₀ - c) with ⟨e, -⟩ | ⟨e, -⟩ <;> have := hsep c₀ hc₀ c hc hne' <;>
          linarith [not_le.1 h]
  choose hi hhi hhi' hfree using hnext
  refine ⟨↥lows, inferInstance, Subtype.val, hi, hhi, fun j => ⟨(hlow j j.2).1, hhi' j⟩, hfree,
    ?_, fun v hv => ?_⟩
  · suffices ∀ i j : ↥lows, (i : ℝ) < j → hi i < j ∧ (j : ℝ) ≠ -100 ∧ hi i ≠ 100 by
      intro i j hij
      rcases lt_or_gt_of_ne (fun e => hij (Subtype.ext e)) with h | h
      exacts [Or.inl (this i j h), Or.inr (this j i h)]
    intro i j hij
    rcases (hlow j j.2).1 with e | ⟨c, hc, e⟩
    · rcases (hlow i i.2).1 with e' | ⟨c', hc', e'⟩
      · linarith
      · linarith [(abs_le.1 (hbd c' hc')).1, hw1 c' hc']
    · have h := (hfree i c hc).resolve_left fun h => by linarith
      have := abs_le.1 (hbd c hc)
      have := hw1 c hc
      exact ⟨by linarith, fun h' => by linarith, fun h' => by linarith⟩
  · let below := lows.filter (fun l => l ≤ v ∨ l = -100)
    have hne : below.Nonempty :=
      ⟨-100, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, Or.inr rfl⟩⟩
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 (below.max'_mem hne)
    refine ⟨⟨_, h₁⟩, h₂, or_iff_not_imp_right.2 fun h100 => ?_⟩
    obtain ⟨c, hc, e⟩ := (hhi' ⟨_, h₁⟩).resolve_left h100
    by_contra hcon
    have hlt := hhi ⟨_, h₁⟩
    have hcw : c + w ≤ v := by
      rcases abs_cases (v - c) with ⟨e', -⟩ | ⟨e', -⟩ <;> have := hv c hc <;> linarith [not_le.1 hcon]
    have := below.le_max' (c + w) (Finset.mem_filter.2
      ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc), Or.inl hcw⟩)
    simp only at hlt e
    linarith

end Sutured.GoodSurface
