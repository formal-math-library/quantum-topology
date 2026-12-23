/-
Two curves that agree near their ends make one closed curve.
-/
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Closing a curve by another one

The middle part of an arc, at the times from `δ / 2` to `1 - δ / 2`, and a second curve, at the
times from `1 - 2 * δ` to `1 + 2 * δ`, make one closed curve if they agree where both are defined,
the times being read modulo `1`.

## Main results

* `Diagram.Layout.exists_closed_curve`: the closed curve.
-/

open Set Filter Topology
open scoped ContDiff

namespace Diagram.Layout

/-- **Closing a curve.**  Two smooth curves that agree on the two intervals which their times have
in common modulo `1` make one closed smooth curve, of period `2π`. -/
theorem exists_closed_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    {δ : ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (h1 : ∀ t ∈ Ioo (1 - 2 * δ) (1 - δ / 2), f t = g t)
    (h2 : ∀ t ∈ Ioo (δ / 2) (2 * δ), g (t + 1) = f t) :
    ∃ p : ℝ → E, ContDiff ℝ ∞ p ∧ Function.Periodic p (2 * Real.pi) ∧
      (∀ t ∈ Ioo (δ / 2) (1 - δ / 2), p (2 * Real.pi * t) = f t) ∧
        ∀ t ∈ Ioo (1 - 2 * δ) (1 + 2 * δ), p (2 * Real.pi * t) = g t := by
  have hpi := Real.two_pi_pos
  -- the curve of period `1`
  set h : ℝ → E := fun r => if r < 1 - δ then f r else g r with hh
  set P : ℝ → E := fun t => h (toIcoMod one_pos δ t) with hP
  have hper : ∀ (n : ℤ) t, P (t + n) = P t := fun n t => by
    simp only [hP]
    rw [← mul_one (n : ℝ), ← zsmul_eq_mul, toIcoMod_add_zsmul]
  have hself : ∀ t ∈ Ico δ (1 + δ), P t = h t := fun t ht => by
    simp only [hP]
    rw [(toIcoMod_eq_self one_pos).2 (by rwa [add_comm δ 1])]
  have hA : ∀ t ∈ Ioo (δ / 2) (1 - δ / 2), P t = f t := by
    intro t ht
    rcases lt_or_ge t δ with c | c
    · rw [← hper 1 t, Int.cast_one, hself _ ⟨by linarith [ht.1], by linarith⟩, hh]
      simp only
      rw [if_neg (by linarith [ht.1]), h2 t ⟨ht.1, by linarith⟩]
    · rw [hself t ⟨c, by linarith [ht.2]⟩, hh]
      simp only
      split_ifs with c'
      · rfl
      · exact (h1 t ⟨by linarith, ht.2⟩).symm
  have hB : ∀ t ∈ Ioo (1 - 2 * δ) (1 + 2 * δ), P t = g t := by
    intro t ht
    rcases lt_or_ge t (1 + δ) with c | c
    · rw [hself t ⟨by linarith [ht.1], c⟩, hh]
      simp only
      split_ifs with c'
      · exact h1 t ⟨ht.1, by linarith⟩
      · rfl
    · have e := hper (-1) t
      rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] at e
      rw [← e, hself _ ⟨by linarith, by linarith [ht.2]⟩, hh]
      simp only
      rw [if_pos (by linarith [ht.2]), ← h2 (t - 1) ⟨by linarith, by linarith [ht.2]⟩,
        sub_add_cancel]
  have hsmooth : ContDiff ℝ ∞ P := contDiff_iff_contDiffAt.2 fun t => by
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos t δ
    rw [zsmul_one, add_comm δ 1] at hn
    have hev : ∀ {a b : ℝ} {u : ℝ → E}, t + n ∈ Ioo a b → (∀ t ∈ Ioo a b, P t = u t) →
        P =ᶠ[𝓝 t] fun s => u (s + n) := fun {a b u} hm hu => by
      filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually
        (isOpen_Ioo.mem_nhds hm)] with s hs
      rw [← hper n s]
      exact hu _ hs
    rcases lt_or_ge (t + n) (1 - δ / 2) with c | c
    · exact (hf.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
        (hev ⟨by linarith [hn.1], c⟩ hA)
    · exact (hg.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
        (hev ⟨by linarith, by linarith [hn.2]⟩ hB)
  have hdiv : ∀ t : ℝ, 2 * Real.pi * t / (2 * Real.pi) = t := fun t =>
    mul_div_cancel_left₀ t hpi.ne'
  refine ⟨fun u => P (u / (2 * Real.pi)), hsmooth.comp (contDiff_id.div_const _), fun u => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · simp only
    rw [add_div, div_self hpi.ne', ← Int.cast_one, hper]
  · simp only [hdiv]
    exact hA t ht
  · simp only [hdiv]
    exact hB t ht

end Diagram.Layout
