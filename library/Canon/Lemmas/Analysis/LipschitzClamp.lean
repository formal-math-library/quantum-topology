/-
A smooth Lipschitz function into an interval that is the identity on a smaller one.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth Lipschitz clamp

A field given near a slab is made constant far from it by composing it with a map that moves the
points far from the slab into a neighbourhood of it.  For the new field to have a smooth flow, this
map must be Lipschitz.

## Main result

* `SmoothReparam.exists_lipschitz_clamp`: such a map of the line.
-/

open Set Filter Topology
open scoped ContDiff NNReal

namespace SmoothReparam

/-- There is a smooth Lipschitz function into `[-1, 2]` that is the identity on `[-1/2, 3/2]` and
keeps the rest of the line outside. -/
theorem exists_lipschitz_clamp : ∃ (γ : ℝ → ℝ) (K : ℝ≥0), ContDiff ℝ ∞ γ ∧ LipschitzWith K γ ∧
    (∀ t, γ t ∈ Icc (-1 : ℝ) 2) ∧ (∀ t ∈ Icc (-1 / 2 : ℝ) (3 / 2), γ t = t) ∧
    (∀ t ≤ -1 / 2, γ t ≤ -1 / 2) ∧ ∀ t ≥ 3 / 2, 3 / 2 ≤ γ t := by
  let p : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 3)
  let q : ℝ → ℝ := fun t => Real.smoothTransition (-2 * t - 1)
  have hp0 : ∀ t ≤ 3 / 2, p t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hp1 : ∀ t ≥ 2, p t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  have hq0 : ∀ t ≥ -1 / 2, q t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hq1 : ∀ t ≤ -1, q t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  have hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hq : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let γ : ℝ → ℝ := fun t => t + p t * (2 - t) + q t * (-1 - t)
  have hs : ∀ c d : ℝ, ContDiff ℝ ∞ fun t => Real.smoothTransition (c * t - d) := fun c d =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hγ : ContDiff ℝ ∞ γ :=
    (contDiff_id.add ((hs 2 3).mul (contDiff_const.sub contDiff_id))).add
      ((hs (-2) 1).mul (contDiff_const.sub contDiff_id))
  have hlow : ∀ t ≤ -1 / 2, -1 ≤ γ t ∧ γ t ≤ -1 / 2 := fun t ht => by
    simp only [γ, hp0 t (by linarith)]
    rcases le_total t (-1) with h | h
    · rw [hq1 t h]
      constructor <;> linarith
    · constructor <;> nlinarith [hq t]
  have hhigh : ∀ t ≥ 3 / 2, 3 / 2 ≤ γ t ∧ γ t ≤ 2 := fun t ht => by
    simp only [γ, hq0 t (by linarith)]
    rcases le_total 2 t with h | h
    · rw [hp1 t h]
      constructor <;> linarith
    · constructor <;> nlinarith [hp t]
  have hid : ∀ t ∈ Icc (-1 / 2 : ℝ) (3 / 2), γ t = t := fun t ht => by
    simp [γ, hp0 t ht.2, hq0 t ht.1]
  have hs : HasCompactSupport (deriv γ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 2)) fun t ht => ?_
    rcases lt_or_ge t (-1) with h | h
    · have h1 : γ =ᶠ[𝓝 t] fun _ => -1 := by
        filter_upwards [Iio_mem_nhds h] with s hs
        simp [γ, hp0 s (by linarith [mem_Iio.1 hs]), hq1 s (le_of_lt hs)]
      rw [h1.deriv_eq, deriv_const]
    · have h2 : 2 < t := by
        by_contra hn
        exact ht ⟨h, not_lt.1 hn⟩
      have h1 : γ =ᶠ[𝓝 t] fun _ => 2 := by
        filter_upwards [Ioi_mem_nhds h2] with s hs
        simp [γ, hq0 s (by linarith [mem_Ioi.1 hs]), hp1 s (le_of_lt hs)]
      rw [h1.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous (hγ.continuous_deriv (by simp))
  refine ⟨γ, C.toNNReal, hγ, lipschitzWith_of_nnnorm_deriv_le (hγ.differentiable (by simp))
    fun t => NNReal.coe_le_coe.1 ((hC t).trans (Real.le_coe_toNNReal C)), fun t => ?_, hid,
    fun t ht => (hlow t ht).2, fun t ht => (hhigh t ht).1⟩
  rcases le_total t (-1 / 2) with h | h
  · exact ⟨(hlow t h).1, (hlow t h).2.trans (by norm_num)⟩
  · rcases le_total t (3 / 2) with h' | h'
    · rw [hid t ⟨h, h'⟩]
      constructor <;> linarith
    · exact ⟨le_trans (by norm_num) (hhigh t h').1, (hhigh t h').2⟩

end SmoothReparam
