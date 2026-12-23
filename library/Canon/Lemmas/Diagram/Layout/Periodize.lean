/-
Repeating a function supported in one period.
-/
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Repeating a function supported in one period

`Diagram.Layout.repeatCircle a f` takes at `t` the value of `f` at the representative of `t` in
`[a, a + 2π)`.  It is periodic, and smooth when `f` is smooth and vanishes near and outside the
ends of that period, also with a further parameter.
-/

open scoped ContDiff Topology

noncomputable section

namespace Diagram.Layout

variable {E : Type*}

/-- The function `f` on `[a, a + 2π)`, repeated with period `2π`. -/
def repeatCircle (a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  f (toIcoMod Real.two_pi_pos a t)

/-- The repetition of a function along the circle is periodic. -/
theorem periodic_repeatCircle (a : ℝ) (f : ℝ → E) :
    Function.Periodic (repeatCircle a f) (2 * Real.pi) := fun t => by
  simp [repeatCircle]

/-- On its period the repeated function is the function. -/
theorem repeatCircle_of_mem {a : ℝ} {f : ℝ → E} {t : ℝ} (h : t ∈ Set.Ico a (a + 2 * Real.pi)) :
    repeatCircle a f t = f t := by
  rw [repeatCircle, (toIcoMod_eq_self Real.two_pi_pos).2 h]

/-- The repetition is computed at the translate lying in the base period. -/
theorem repeatCircle_add_int {a : ℝ} {f : ℝ → E} {t : ℝ} (n : ℤ)
    (h : t + n * (2 * Real.pi) ∈ Set.Ico a (a + 2 * Real.pi)) :
    repeatCircle a f t = f (t + n * (2 * Real.pi)) := by
  rw [← repeatCircle_of_mem (f := f) h]
  exact ((periodic_repeatCircle a f).int_mul n t).symm

variable [NormedAddCommGroup E]

/-- Outside the translates of the support the repeated function vanishes. -/
theorem repeatCircle_eq_zero {a u v : ℝ} {f : ℝ → E} (hf : ∀ t, t ∉ Set.Icc u v → f t = 0) {t : ℝ}
    (h : ∀ n : ℤ, t + n * (2 * Real.pi) ∉ Set.Icc u v) : repeatCircle a f t = 0 := by
  refine hf _ ?_
  have e : toIcoMod Real.two_pi_pos a t =
      t + ((-toIcoDiv Real.two_pi_pos a t : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring
  rw [e]
  exact h _

variable [NormedSpace ℝ E]

/-- With a parameter: the repeated family of a smooth family supported inside a period is
smooth. -/
theorem contDiff_repeatCircle {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → ℝ → E} (hf : ContDiff ℝ ∞ fun x : P × ℝ => f x.1 x.2) {a u v : ℝ} (hau : a < u)
    (huv : u ≤ v) (hv : v < a + 2 * Real.pi) (h0 : ∀ s t, t ∉ Set.Icc u v → f s t = 0) :
    ContDiff ℝ ∞ fun x : P × ℝ => repeatCircle a (f x.1) x.2 := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x.2 + m * (2 * Real.pi) ∈ Set.Ico a (a + 2 * Real.pi) := by
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x.2 a
    exact ⟨m, by simpa [zsmul_eq_mul] using hm⟩
  have hshift : ContDiff ℝ ∞ fun y : P × ℝ => f y.1 (y.2 + m * (2 * Real.pi)) :=
    hf.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
  rcases hm.1.eq_or_lt with he | hlt
  · -- near the ends of the period the family vanishes
    have hev : ∀ᶠ y : P × ℝ in 𝓝 x, y.2 + m * (2 * Real.pi) ∈
        Set.Ioo (v - 2 * Real.pi) u := by
      refine (continuous_snd.add continuous_const).continuousAt.eventually_mem ?_
      refine isOpen_Ioo.mem_nhds ⟨?_, ?_⟩ <;> simp only [Pi.add_apply] <;> linarith [hm.1]
    refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    rcases lt_or_ge (y.2 + m * (2 * Real.pi)) a with h | h
    · by_cases h2 : a ≤ y.2 + m * (2 * Real.pi) + 2 * Real.pi
      · rw [repeatCircle_add_int (m + 1) (by push_cast; constructor <;> linarith)]
        exact h0 _ _ fun hmem => by
          have := hmem.2
          push_cast at this
          linarith [hy.1]
      · refine repeatCircle_eq_zero (h0 _) fun n hn => ?_
        linarith [hy.1, hau, huv]
    · rw [repeatCircle_add_int m ⟨h, hy.2.trans_le (huv.trans hv.le)⟩]
      exact h0 _ _ fun hmem => hmem.1.not_gt hy.2
  · have hev : ∀ᶠ y : P × ℝ in 𝓝 x, y.2 + m * (2 * Real.pi) ∈ Set.Ioo a (a + 2 * Real.pi) :=
      (continuous_snd.add continuous_const).continuousAt.eventually_mem
        (isOpen_Ioo.mem_nhds ⟨hlt, hm.2⟩)
    refine hshift.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    exact repeatCircle_add_int m ⟨hy.1.le, hy.2⟩

end Diagram.Layout
