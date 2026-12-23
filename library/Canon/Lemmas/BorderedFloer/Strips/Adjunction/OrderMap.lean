/-
Linear maps keep the order of a zero.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder

/-!
# Linear maps keep the order of a zero

The image of a function under linear maps which keep the orientation has zeros of the same orders.

* `BorderedFloer.Strips.Adjunction.HasOrder.clm_map`: the order of the image.
-/

open scoped Topology

namespace BorderedFloer.Strips

namespace Adjunction

open HeegaardFloer.ModelDisk in
/-- **Linear maps keep orders.**  The image of a function under linear maps that at the point keep
the orientation and depend continuously on it has the order of the function. -/
theorem HasOrder.clm_map {G F : ℂ → ℂ} {a : ℂ} {m : ℤ} (hG : HasOrder G a m)
    {T : ℂ → ℂ →L[ℝ] ℂ} (hT : ContinuousAt T a) (hdet : 0 < (T a).det)
    (hF : ∀ᶠ z in 𝓝[≠] a, ContinuousAt F z) (he : ∀ᶠ z in 𝓝[≠] a, F z = T z (G z)) :
    HasOrder F a m := by
  rw [clm_det, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hdet
  set α := clmHol (T a)
  set β := clmAnti (T a)
  have hαβ : ‖β‖ < ‖α‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have hα : α ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hαβ)
  refine (hG.const_mul hα).of_re_div_pos hF ?_
  have hnear : ∀ᶠ z in 𝓝 a, ‖T z - T a‖ < ‖α‖ - ‖β‖ :=
    (hT.sub continuousAt_const).norm.eventually_lt continuousAt_const (by simpa using hαβ)
  filter_upwards [nhdsWithin_le_nhds hnear, he, hG.eventually_ne_zero] with z hz hze hz0
  have hlt : ‖F z - α * G z‖ < ‖α * G z‖ := by
    rw [norm_mul, hze, show T z (G z) - α * G z = (T z - T a) (G z) + β * starRingEnd ℂ (G z) by
      rw [sub_apply, HeegaardFloer.ModelDisk.clm_apply (T a) (G z)]; ring]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, RCLike.norm_conj]
    refine (add_le_add ((T z - T a).le_opNorm (G z)) le_rfl).trans_lt ?_
    rw [← add_mul]
    exact mul_lt_mul_of_pos_right (by linarith) (norm_pos_iff.2 hz0)
  have hne : α * G z ≠ 0 := mul_ne_zero hα hz0
  have h3 : ‖F z / (α * G z) - 1‖ < 1 := by
    rw [div_sub_one hne, norm_div, div_lt_one (norm_pos_iff.2 hne)]
    exact hlt
  have h4 := (Complex.abs_re_le_norm _).trans_lt h3
  rw [Complex.sub_re, Complex.one_re] at h4
  linarith [(abs_lt.1 h4).1]

end Adjunction

end BorderedFloer.Strips
