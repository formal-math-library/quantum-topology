/-
The middle column of two rectangles side by side, pinched into tubes about two segments.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.BlockExtend

/-!
# The pinched middle column

A holed rectangle with the spare hole number `g₁` is moved by a shear and squeeze of space so
that it keeps its first and last columns, and between them lies in thin tubes about two segments,
one on the axis and one parallel to it, and in a small ball about the middle.

## Main results

* `FieldTheoryResults.Orbifold.sub_single_mem_holedRect`: the last columns.
* `FieldTheoryResults.Orbifold.exists_pinch`: **the pinch**.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The last columns of the rectangle are the rectangle of the holes in them. -/
theorem sub_single_mem_holedRect {g₁ g₂ : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ holedRect (g₁ + 1 + g₂))
    (h0 : (g₁ : ℝ) + 1 / 2 ≤ x 0) :
    x - EuclideanSpace.single 0 ((g₁ : ℝ) + 1) ∈ holedRect g₂ := by
  obtain ⟨h1, ⟨-, h0'⟩, h2, hi⟩ := hx
  push_cast at h0'
  refine ⟨by simp [h1], ?_, by simpa using h2, fun i => ?_⟩
  · simp only [PiLp.sub_apply, PiLp.single_apply, if_true, mem_Icc]
    constructor <;> linarith
  · have h := hi (Fin.natAdd (g₁ + 1) i)
    simp only [Fin.val_natAdd, Nat.cast_add, Nat.cast_one] at h
    simp
    linear_combination h

/-- **The pinch.**  Outside the middle column the identity; in the middle column into the margins,
a ball about the centre, or the tubes about the two segments. -/
theorem exists_pinch (g₁ g₂ : ℕ) {η ρ ε v w : ℝ} (hη : 0 < η) (hηρ : η ≤ ρ) (hρ : ρ ≤ 1 / 8)
    (hε : 0 < ε) (hεη : 8 * ε ≤ η) (hv : |v| < η / 8) (hw : |w| < η / 8) :
    ∃ σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ σ ∧ Injective σ ∧
      (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ σ x ∧
        (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) σ x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), (x 0 < g₁ - 1 / 2 + η / 2 ∨ g₁ + 1 / 2 - η / 2 < x 0) → σ x =
          x) ∧
      (∀ x ∈ holedRect (g₁ + 1 + g₂), x 0 ≤ g₁ →
        σ x ∈ thickening (2 * η) (holedRect g₁) ∨ σ x ∈ ball !₂[(g₁ : ℝ), 0, 0] ρ ∨
          σ x ∈ thickening ε ((fun t : ℝ => !₂[t, 0, 0]) '' Icc ((g₁ : ℝ) - 1 / 2) g₁)) ∧
      (∀ x ∈ holedRect (g₁ + 1 + g₂), (g₁ : ℝ) ≤ x 0 →
        σ x - EuclideanSpace.single 0 ((g₁ : ℝ) + 1) ∈ thickening (2 * η) (holedRect g₂) ∨
          σ x ∈ ball !₂[(g₁ : ℝ), 0, 0] ρ ∨
          σ x ∈ thickening ε ((fun t : ℝ => !₂[t, v, w]) '' Icc (g₁ : ℝ) (g₁ + 1 / 2))) ∧
      ∀ x ∈ holedRect (g₁ + 1 + g₂), x 0 = g₁ → σ x ∈ ball !₂[(g₁ : ℝ), 0, 0] ρ := by
  set m : ℝ := (g₁ : ℝ) with hm
  have hm0 : (0 : ℝ) ≤ m := g₁.cast_nonneg
  set κ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t - m) / (ρ / 4)) * Real.smoothTransition
        ((m + 1 / 2 - η / 2 - t) / (η / 2)) with hκ
  set μ : ℝ → ℝ := fun t => ε + (1 - ε) *
    (Real.smoothTransition ((m - 1 / 2 + η - t) / (η / 2)) + Real.smoothTransition
        ((t - (m + 1 / 2 - η)) / (η / 2))) with hμ
  have hκ01 : ∀ t, 0 ≤ κ t ∧ κ t ≤ 1 := fun t =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hz : ∀ {a b : ℝ}, a ≤ 0 → 0 ≤ b → Real.smoothTransition (a / b) = 0 := fun ha hb =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ha hb)
  have ho : ∀ {a b : ℝ}, 0 < b → b ≤ a → Real.smoothTransition (a / b) = 1 := fun hb hab =>
    Real.smoothTransition.one_of_one_le ((one_le_div hb).2 hab)
  have hμl : ∀ t, t ≤ m + 1 / 2 - η →
      μ t = ε + (1 - ε) * Real.smoothTransition ((m - 1 / 2 + η - t) / (η / 2)) := fun t ht => by
    simp only [hμ, hz (sub_nonpos.2 ht) (half_pos hη).le, add_zero]
  have hμr : ∀ t, m - 1 / 2 + η ≤ t →
      μ t = ε + (1 - ε) * Real.smoothTransition ((t - (m + 1 / 2 - η)) / (η / 2)) := fun t ht => by
    simp only [hμ, hz (sub_nonpos.2 ht) (half_pos hη).le, zero_add]
  have hμ01 : ∀ t, ε ≤ μ t ∧ μ t ≤ 1 := fun t => by
    have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ε ≤ ε + (1 - ε) * s ∧ ε + (1 - ε) * s ≤ 1 :=
      fun s hs hs' => ⟨by nlinarith, by nlinarith⟩
    rcases le_or_gt t (m + 1 / 2 - η) with ht | ht
    · rw [hμl t ht]
      exact key _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    · rw [hμr t (by linarith)]
      exact key _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  have hμmid : ∀ t ∈ Icc (m - 1 / 2 + η) (m + 1 / 2 - η), μ t = ε := fun t ht => by
    rw [hμl t ht.2, hz (sub_nonpos.2 ht.1) (half_pos hη).le, mul_zero, add_zero]
  have hκl : ∀ t ≤ m, κ t = 0 := fun t ht => by
    simp only [hκ, hz (sub_nonpos.2 ht) (by linarith : (0 : ℝ) ≤ ρ / 4), zero_mul]
  have hs : ContDiff ℝ ∞ (Real.smoothTransition : ℝ → ℝ) := Real.smoothTransition.contDiff
  have hκs : ContDiff ℝ ∞ κ := (hs.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (hs.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hμs : ContDiff ℝ ∞ μ := contDiff_const.add (contDiff_const.mul
    ((hs.comp ((contDiff_const.sub contDiff_id).div_const _)).add
      (hs.comp ((contDiff_id.sub contDiff_const).div_const _))))
  obtain ⟨hσs, hσi, hσl⟩ := blockShear_spec (φ := id) (α := fun t => κ t * v)
    (β := fun t => κ t * w) (μ := μ) contDiff_id (hκs.mul contDiff_const)
    (hκs.mul contDiff_const) hμs (fun t => by simp) fun t => hε.trans_le (hμ01 t).1
  set σ := blockShear id (fun t => κ t * v) (fun t => κ t * w) μ with hσ
  have hσap : ∀ x, σ x 0 = x 0 ∧ σ x 1 = κ (x 0) * v + μ (x 0) * x 1 ∧
      σ x 2 = κ (x 0) * w + μ (x 0) * x 2 := fun x => blockShear_apply _ _ _ _ x
  have hσid : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0 < m - 1 / 2 + η / 2 ∨ m + 1 / 2 - η / 2 < x 0) →
      σ x = x := by
    intro x hx
    obtain ⟨k, u⟩ : κ (x 0) = 0 ∧ μ (x 0) = 1 := by
      rcases hx with hx | hx
      · refine ⟨hκl _ (by linarith), ?_⟩
        rw [hμl _ (by linarith), ho (half_pos hη) (by linarith)]
        ring
      · constructor
        · simp only [hκ, hz (by linarith : m + 1 / 2 - η / 2 - x 0 ≤ 0) (half_pos hη).le, mul_zero]
        · rw [hμr _ (by linarith), ho (half_pos hη) (by linarith)]
          ring
    ext j
    fin_cases j <;> simp [hσ, blockShear, k, u]
  have hbd : ∀ x ∈ holedRect (g₁ + 1 + g₂), x 1 = 0 ∧ |x 2| ≤ 1 / 2 ∧
      μ (x 0) * x 2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ |ε * x 2| ≤ ε / 2 ∧
      |κ (x 0) * v| ≤ η / 8 ∧ |κ (x 0) * w| ≤ η / 8 := fun x hx => by
    obtain ⟨hk, hk'⟩ := hκ01 (x 0)
    obtain ⟨hu, hu'⟩ := hμ01 (x 0)
    have h2 : |x 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hx.2.2.1.1], hx.2.2.1.2⟩
    have h3 : |μ (x 0) * x 2| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (hε.trans_le hu)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu').trans h2
    obtain ⟨ha, hb⟩ := abs_le.1 h3
    refine ⟨hx.1, h2, ⟨by linarith, hb⟩, ?_, ?_, ?_⟩ <;> rw [abs_mul]
    · rw [abs_of_pos hε, div_eq_mul_one_div ε]
      exact mul_le_mul_of_nonneg_left h2 hε.le
    · rw [abs_of_nonneg hk]
      exact (mul_le_of_le_one_left (abs_nonneg _) hk').trans hv.le
    · rw [abs_of_nonneg hk]
      exact (mul_le_of_le_one_left (abs_nonneg _) hk').trans hw.le
  refine ⟨σ, hσs, hσi, hσl, hσid, fun x hx hxm => ?_, fun x hx hxm => ?_, fun x hx hxm => ?_⟩
  · obtain ⟨x1, x2, hu, hsm, -, -⟩ := hbd x hx
    obtain ⟨s0, s1, s2⟩ := hσap x
    rw [hκl _ hxm] at s1 s2
    rcases le_or_gt (x 0) (m - 1 / 2) with h | h
    · rw [hσid x (Or.inl (by linarith))]
      rcases holedRect_cases (by omega : g₁ ≤ g₁ + 1 + g₂) hx with h' | ⟨h', -⟩
      · exact Or.inl (self_subset_thickening (by linarith) _ h')
      · linarith
    rcases le_or_gt (x 0) (m - 1 / 2 + η) with h' | h'
    · refine Or.inl (mem_thickening_of_sum_abs_lt _ (mem_holedRect_right g₁ hu) ?_)
      simp only [s0, s1, s2, x1, ← hm]
      simp
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hμe := hμmid (x 0) ⟨h'.le, by linarith⟩
    rw [hμe] at s1 s2
    rcases le_or_gt (m - ρ / 2) (x 0) with h'' | h''
    · refine Or.inr (Or.inl ?_)
      rw [← thickening_singleton]
      refine mem_thickening_of_sum_abs_lt _ (mem_singleton _) ?_
      simp only [s0, s1, s2, x1]
      simp
      rw [abs_of_pos hε, abs_of_nonpos (by linarith)]
      rw [abs_mul, abs_of_pos hε] at hsm
      linarith
    · refine Or.inr (Or.inr (mem_thickening_of_sum_abs_lt _
        (mem_image_of_mem _ (show x 0 ∈ Icc (m - 1 / 2) m from ⟨h.le, hxm⟩)) ?_))
      simp only [s0, s1, s2, x1]
      simp
      rw [abs_of_pos hε]
      rw [abs_mul, abs_of_pos hε] at hsm
      linarith
  · obtain ⟨x1, x2, hu, hsm, hkv, hkw⟩ := hbd x hx
    obtain ⟨s0, s1, s2⟩ := hσap x
    rcases le_or_gt (m + 1 / 2) (x 0) with h | h
    · rw [hσid x (Or.inr (by linarith))]
      exact Or.inl (self_subset_thickening (by linarith) _ (sub_single_mem_holedRect hx h))
    rcases le_or_gt (m + 1 / 2 - η) (x 0) with h' | h'
    · refine Or.inl (mem_thickening_of_sum_abs_lt _ (mem_holedRect_left g₂ hu) ?_)
      simp only [PiLp.sub_apply, s0, s1, s2, x1]
      simp
      have h0 : |x 0 - (m + 1) - -1 / 2| ≤ η := abs_le.2 ⟨by linarith, by linarith⟩
      rw [abs_mul] at hkv hkw
      linarith
    have hμe := hμmid (x 0) ⟨by linarith, h'.le⟩
    rw [hμe] at s1 s2
    rcases le_or_gt (x 0) (m + ρ / 2) with h'' | h''
    · refine Or.inr (Or.inl ?_)
      rw [← thickening_singleton]
      refine mem_thickening_of_sum_abs_lt _ (mem_singleton _) ?_
      simp only [s0, s1, s2, x1, mul_zero, add_zero]
      simp
      rw [abs_of_nonneg (sub_nonneg.2 hxm)]
      rw [abs_mul] at hkv
      linarith [abs_add_le (κ (x 0) * w) (ε * x 2)]
    · have hk : κ (x 0) = 1 := by
        simp only [hκ]
        rw [ho (by linarith) (by linarith), ho (half_pos hη) (by linarith), one_mul]
      refine Or.inr (Or.inr (mem_thickening_of_sum_abs_lt _
        (mem_image_of_mem _ (show x 0 ∈ Icc m (m + 1 / 2) from ⟨hxm, h.le⟩)) ?_))
      simp only [s0, s1, s2, x1, hk]
      simp
      rw [abs_of_pos hε]
      rw [abs_mul, abs_of_pos hε] at hsm
      linarith
  · obtain ⟨x1, x2, -, hsm, -, -⟩ := hbd x hx
    obtain ⟨s0, s1, s2⟩ := hσap x
    rw [hκl _ hxm.le, hμmid (x 0) ⟨by linarith, by linarith⟩] at s1 s2
    rw [← thickening_singleton]
    refine mem_thickening_of_sum_abs_lt _ (mem_singleton _) ?_
    simp only [s0, s1, s2, x1, hxm]
    simp
    rw [abs_of_pos hε]
    rw [abs_mul, abs_of_pos hε] at hsm
    linarith

end FieldTheoryResults.Orbifold

end
