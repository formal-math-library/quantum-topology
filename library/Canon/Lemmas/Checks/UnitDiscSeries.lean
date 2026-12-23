/-
Convergence of a series in powers of q in the punctured unit disc.
-/
import Canon.GukovManolescu.QSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Convergence in the punctured unit disc

By Abel's lemma a Laurent series, times a power of `q`, that converges at every complex number of
absolute value between `0` and `1` converges absolutely there.

## Main results

* `Checks.UnitDiscSeries.convergesInUnitDisc_iff`: the two kinds of convergence agree.
-/

open Filter Topology GukovManolescu

namespace Checks.UnitDiscSeries

/-- A series `q ^ Δ * ∑ a n * q ^ n`, with `Δ` any rational number, converges in the unit disc
exactly when its partial sums have a limit at every point of the punctured disc. -/
theorem convergesInUnitDisc_iff {f : HahnSeries ℚ ℚ} {Δ : ℚ} {a : ℕ → ℚ}
    (hf : ∀ n : ℕ, f.coeff (Δ + n) = a n) (hΔ : ∀ e, f.coeff e ≠ 0 → ∃ n : ℕ, Δ + n = e) :
    ConvergesInUnitDisc f ↔ ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
      ∃ l, Tendsto (fun N => ∑ n ∈ Finset.range N, (a n : ℂ) * z ^ n) atTop (𝓝 l) := by
  have hinj : Function.Injective fun n : ℕ => Δ + n := fun m n h => by simpa using h
  have key : ∀ r : ℝ, 0 < r → ((Summable fun e : ℚ => (f.coeff e : ℝ) * r ^ (e : ℝ)) ↔
      Summable fun n : ℕ => (a n : ℝ) * r ^ n) := by
    intro r hr
    rw [← hinj.summable_iff fun e he => by
      rw [not_imp_comm.1 (hΔ e) he, Rat.cast_zero, zero_mul]]
    refine Iff.trans (summable_congr fun n => ?_)
      (summable_mul_left_iff (Real.rpow_pos_of_pos hr Δ).ne')
    simp only [Function.comp_apply, hf, Rat.cast_add, Rat.cast_natCast, Real.rpow_add hr,
      Real.rpow_natCast]
    ring
  constructor
  · intro h z hz hz1
    have hr := norm_pos_iff.2 hz
    have hs : Summable fun n : ℕ => (a n : ℂ) * z ^ n := by
      refine Summable.of_norm ((summable_congr fun n => ?_).1
        (Summable.abs ((key _ hr).1 (h ‖z‖ ⟨hr, hz1⟩))))
      simp
    exact ⟨_, hs.hasSum.tendsto_sum_nat⟩
  · rintro h r ⟨hr, hr1⟩
    obtain ⟨ρ, hρ, hρ1⟩ := exists_between hr1
    have hρ0 : 0 < ρ := hr.trans hρ
    have hn : ‖(ρ : ℂ)‖ = ρ := by simp [abs_of_pos hρ0]
    obtain ⟨l, hl⟩ := h ρ (by exact_mod_cast hρ0.ne') (hn.symm ▸ hρ1)
    have ht : Tendsto (fun n => (a n : ℂ) * (ρ : ℂ) ^ n) atTop (𝓝 0) := by
      have := (hl.comp (tendsto_add_atTop_nat 1)).sub hl
      simpa [Finset.sum_range_succ] using this
    obtain ⟨C, hC⟩ := ht.norm.bddAbove_range
    refine (key r hr).2 (Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hρ0).2 hρ)).mul_left C)
      fun n => ?_)
    have hb : |(a n : ℝ)| * ρ ^ n ≤ C := by
      have := hC ⟨n, rfl⟩
      simpa [abs_of_pos hρ0] using this
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hr.le, Real.norm_eq_abs, div_pow, mul_div_assoc',
      le_div_iff₀ (by positivity)]
    calc |(a n : ℝ)| * r ^ n * ρ ^ n = |(a n : ℝ)| * ρ ^ n * r ^ n := by ring
      _ ≤ C * r ^ n := by gcongr

end Checks.UnitDiscSeries
