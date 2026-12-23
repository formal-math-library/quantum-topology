/-
The disc between an interval and a graph over it.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Norm

/-!
# The disc under an arc

The closed disc is mapped injectively onto the region between an interval of the axis and the
graph of a function over it which vanishes exactly at the ends: the upper half circle to the
interval and the lower one to the graph.

## Main results

* `FloerAnalysis.Surgery.exists_lensDisc`.
-/

open Set Filter Function Metric
open scoped Topology

noncomputable section

namespace FloerAnalysis.Surgery

/-- **The disc between an interval and a graph.** -/
theorem exists_lensDisc {l r : ℝ} (hlr : l < r) {g : ℝ → ℝ} (hg : Continuous g) (hl : g l = 0)
    (hr : g r = 0) (hne : ∀ a ∈ Ioo l r, g a ≠ 0) :
    ∃ D : closedBall (0 : ℂ) 1 → ℝ × ℝ, Continuous D ∧ Injective D ∧
      (∀ x, (D x).1 ∈ Icc l r ∧ ∃ u ∈ Icc (0 : ℝ) 1, (D x).2 = u * g (D x).1) ∧
      (∀ x, (D x).2 = 0 ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ x, (D x).2 = g (D x).1 ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      ∀ a ∈ Icc l r, ∃ x, D x = (a, g a) := by
  set A : ℂ → ℝ := fun x => (l + r) / 2 + (r - l) / 2 * x.re with hA
  set h : ℂ → ℝ := fun x => √(1 - x.re ^ 2) with hh
  set U : ℂ → ℝ := fun x => (1 - x.im / h x) / 2 with hU
  have hre : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 ≤ 1 := fun x => by
    have h1 : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at h2
    nlinarith
  have hAmem : ∀ x : closedBall (0 : ℂ) 1, A x ∈ Icc l r := fun x => by
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_le_of_sq_le_sq (b := 1) (a := (x : ℂ).re)
      (by nlinarith [hre x, sq_nonneg (x : ℂ).im]) zero_le_one)
    constructor <;> simp only [hA] <;> nlinarith
  have hUmem : ∀ x : closedBall (0 : ℂ) 1, U x ∈ Icc (0 : ℝ) 1 := fun x => by
    have h1 : |(x : ℂ).im| ≤ h x := by
      rw [hh, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [hre x])
    rcases (Real.sqrt_nonneg (1 - (x : ℂ).re ^ 2)).eq_or_lt with h0 | h0
    · simp only [hU, hh, ← h0, div_zero, sub_zero, mem_Icc]
      norm_num
    · obtain ⟨h2, h3⟩ := abs_le.1 ((abs_div _ _).trans_le
        ((div_le_one (show 0 < |h x| from abs_pos.2 h0.ne')).2 (h1.trans (le_abs_self _))))
      constructor <;> simp only [hU] <;> linarith
  have hend : ∀ x : closedBall (0 : ℂ) 1, h x = 0 → g (A x) = 0 ∧ (x : ℂ).im = 0 ∧
      ((x : ℂ).re = 1 ∨ (x : ℂ).re = -1) := fun x hx => by
    rw [hh, Real.sqrt_eq_zero'] at hx
    have h1 : (x : ℂ).re ^ 2 = 1 := by nlinarith [hre x, sq_nonneg (x : ℂ).im]
    have h2 : (x : ℂ).im = 0 := by nlinarith [hre x]
    rcases sq_eq_one_iff.1 h1 with e | e
    · exact ⟨by simp only [hA, e]; ring_nf; exact hr, h2, Or.inl e⟩
    · exact ⟨by simp only [hA, e]; ring_nf; exact hl, h2, Or.inr e⟩
  have hopen : ∀ x : closedBall (0 : ℂ) 1, h x ≠ 0 → A x ∈ Ioo l r := fun x hx => by
    rw [hh, Real.sqrt_ne_zero'] at hx
    obtain ⟨h1, h2⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq (a := (x : ℂ).re) (b := 1) (by linarith)
      zero_le_one)
    constructor <;> simp only [hA] <;> nlinarith
  set D : closedBall (0 : ℂ) 1 → ℝ × ℝ := fun x => (A x, U x * g (A x)) with hD
  refine ⟨D, ?_, fun x y e => ?_, fun x => ⟨hAmem x, U x, hUmem x, rfl⟩, fun x => ?_, fun x => ?_,
    fun a ha => ?_⟩
  · have hAc : Continuous fun x : closedBall (0 : ℂ) 1 => A x := by fun_prop
    refine hAc.prodMk (continuous_iff_continuousAt.2 fun x => ?_)
    by_cases hx : h x = 0
    · rw [ContinuousAt, (hend x hx).1, mul_zero]
      refine squeeze_zero_norm (fun y => ?_)
        (((hg.comp hAc).norm.tendsto' x 0 (by simp [(hend x hx).1])))
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hUmem y).1]
      exact (hUmem y).2
    · exact ((continuousAt_const.sub ((Complex.continuous_im.comp
        continuous_subtype_val).continuousAt.div (by fun_prop) hx)).div_const _).mul
        (hg.comp hAc).continuousAt
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have hre' : (x : ℂ).re = (y : ℂ).re := by
      have : (r - l) / 2 * (x : ℂ).re = (r - l) / 2 * (y : ℂ).re := by
        simp only [hD, hA] at e1
        linarith
      exact mul_left_cancel₀ (by linarith) this
    have hheq : h x = h y := by simp only [hh, hre']
    refine Subtype.ext (Complex.ext hre' ?_)
    by_cases hx : h x = 0
    · rw [(hend x hx).2.1, (hend y (hheq ▸ hx)).2.1]
    · simp only [hD] at e1 e2
      rw [← e1] at e2
      have hu := mul_right_cancel₀ (hne _ (hopen x hx)) e2
      simp only [hU, ← hheq] at hu
      field_simp at hu
      linarith
  · have hn : ‖(x : ℂ)‖ = 1 ↔ (x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
      constructor <;> intro <;> linarith
    rw [hn]
    by_cases hx : h x = 0
    · obtain ⟨h1, h2, h3⟩ := hend x hx
      refine iff_of_true (by simp [hD, h1]) ⟨?_, h2.ge⟩
      rcases h3 with e | e <;> simp [e, h2]
    · have hp : 0 < h x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hx)
      have hsq : h x ^ 2 = 1 - (x : ℂ).re ^ 2 :=
        Real.sq_sqrt (by nlinarith [hre x, sq_nonneg (x : ℂ).im])
      simp only [hD, mul_eq_zero, hne _ (hopen x hx), or_false, hU]
      rw [div_eq_zero_iff, sub_eq_zero, eq_comm (a := (1 : ℝ)), div_eq_one_iff_eq hx]
      constructor
      · rintro (e | e)
        · exact ⟨by rw [e, hsq]; ring, e ▸ hp.le⟩
        · norm_num at e
      · rintro ⟨e, he⟩
        refine Or.inl ((pow_left_inj₀ he hp.le two_ne_zero).1 ?_)
        linarith
  · have hn : ‖(x : ℂ)‖ = 1 ↔ (x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
      constructor <;> intro <;> linarith
    rw [hn]
    by_cases hx : h x = 0
    · obtain ⟨h1, h2, h3⟩ := hend x hx
      refine iff_of_true (by simp [hD, h1]) ⟨?_, h2.le⟩
      rcases h3 with e | e <;> simp [e, h2]
    · have hp : 0 < h x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hx)
      have hsq : h x ^ 2 = 1 - (x : ℂ).re ^ 2 :=
        Real.sq_sqrt (by nlinarith [hre x, sq_nonneg (x : ℂ).im])
      simp only [hD, mul_eq_right₀ (hne _ (hopen x hx)), hU]
      rw [div_eq_one_iff_eq two_ne_zero, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_comm,
        show (1 : ℝ) - 2 = -1 by norm_num, div_eq_iff hx, neg_one_mul]
      constructor
      · intro e
        exact ⟨by rw [e, neg_sq, hsq]; ring, by linarith⟩
      · rintro ⟨e, he⟩
        have h2 : -(x : ℂ).im = h x :=
          (pow_left_inj₀ (neg_nonneg.2 he) hp.le two_ne_zero).1 (by rw [neg_sq]; linarith)
        linarith
  · set z : ℝ := (2 * a - (l + r)) / (r - l) with hz
    have hd : r - l ≠ 0 := by linarith
    have hz1 : z ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, hz, abs_div, abs_of_pos (sub_pos.2 hlr),
        div_le_one (sub_pos.2 hlr), abs_le]
      constructor <;> linarith [ha.1, ha.2]
    set x : ℂ := ⟨z, -√(1 - z ^ 2)⟩ with hxd
    have hxm : x ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply]
      simp only [hxd]
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 - z ^ 2 by linarith)]
    have hAx : A x = a := by
      simp only [hA, hxd, hz]
      field_simp
      ring
    refine ⟨⟨x, hxm⟩, Prod.ext hAx ?_⟩
    show U x * g (A x) = g a
    rw [hAx]
    by_cases hx : h x = 0
    · rw [← hAx, (hend ⟨x, hxm⟩ hx).1, mul_zero]
    · simp only [hU, hxd, hh] at hx ⊢
      rw [neg_div, div_self hx]
      norm_num

end FloerAnalysis.Surgery

end
