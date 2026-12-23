/-
Scaling by the inverse square root of a weight into the weighted `L^p` space.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DensityMultiplication

/-!
# Scaling into a weighted `L^p` space

For a weight `w ≥ 1` and `2 ≤ p < ∞` the map `g ↦ w^{-1/2} g` is bounded from `L^p(μ)` to
`L^p(w μ)` and has dense range: so a functional on the weighted space that vanishes on the scaled
maps vanishes.  This is how functionals on the equation of a polygon, recorded in the cylindrical
metric, become functionals on `L^p` of the strip.

## Main results

* `FloerAnalysis.exists_scaleMul`: the bounded map with dense range.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace FloerAnalysis

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {w : α → ℝ} {p : ℝ≥0∞}

/-- **Scaling into the weighted space.**  For a weight `w ≥ 1` and `2 ≤ p < ∞` the map
`g ↦ w^{-1/2} g` is a bounded map `L^p(μ) → L^p(w μ)` with dense range. -/
theorem exists_scaleMul [Fact (1 ≤ p)] (hw : Measurable w) (h1 : ∀ x, 1 ≤ w x) (hp : 2 ≤ p)
    (hp' : p ≠ ∞) :
    ∃ M : Lp E p μ →L[ℝ] Lp E p (μ.withDensity fun x => ENNReal.ofReal (w x)),
      DenseRange M ∧
      ∀ g, M g =ᵐ[μ.withDensity fun x => ENNReal.ofReal (w x)] fun x => (√(w x))⁻¹ • g x := by
  have h0 : ∀ x, 0 < w x := fun x => zero_lt_one.trans_le (h1 x)
  have h := exists_mul_withDensity (F := E) (μ := μ) (p := p) (m := fun x => (√(w x))⁻¹)
    (u := fun _ => (1 : ℝ)) (v := w) hp' (Real.continuous_sqrt.measurable.comp hw).inv
    measurable_const hw (fun _ => one_pos) h0 (C := 1) (.of_forall fun x => ?_)
  · rw [show μ.withDensity (fun _ => ENNReal.ofReal 1) = μ by simp [withDensity_const]] at h
    obtain ⟨M, hM, hd⟩ := h
    exact ⟨M, hd (.of_forall fun x => (inv_pos.2 (Real.sqrt_pos.2 (h0 x))).ne'), hM⟩
  · have hs : 0 < (√(w x))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (h0 x))
    have hr : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
    rw [abs_of_pos hs, one_mul]
    calc (√(w x))⁻¹ ^ p.toReal * w x ≤ (√(w x))⁻¹ ^ (2 : ℝ) * w x :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hs
            (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (h1 x))) hr) (h0 x).le
      _ = 1 := by
          rw [Real.rpow_two, inv_pow, Real.sq_sqrt (h0 x).le, inv_mul_cancel₀ (h0 x).ne']

end FloerAnalysis
