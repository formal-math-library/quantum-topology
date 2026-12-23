/-
The region outside the circle with a kink at its top.
-/
import Canon.BarNatan.PlaneRecord
import Canon.Lemmas.Diagram.WitnessKink
import Canon.Lemmas.Schoenflies.Sides
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The outside of the kinked circle

The circle with a kink at its top passes its crossing at the parameters `π / 6` and `5π / 6`.
Along the passage at `5π / 6`, in either direction, the points just to the right of the curve lie
in the unbounded component of the plane without the curve: a horizontal half line from such a
point away from the crossing misses the curve.

## Main results

* `Diagram.Witness.exists_int_param_of_kinkDiagram_eq`: the parameters of the crossing.
* `Diagram.Witness.eventually_right_unbounded`: the region to the right of the passage at
  `5π / 6`.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Diagram.Witness

variable {r₁ r₂ : Bool}

/-- The parameters at which the kinked circle passes its crossing. -/
theorem exists_int_param_of_kinkDiagram_eq {i : Fin 1} {t : ℝ}
    (h : kinkDiagram true false r₁ r₂ i t = !₂[0, 1 / 2]) :
    ∃ k : ℤ, t = Real.pi / 6 + k * (2 * Real.pi) ∨ t = 5 * Real.pi / 6 + k * (2 * Real.pi) := by
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  rw [kinkDiagram_apply] at h1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.1 (Real.sin_pi_div_six.trans h1.symm)
  · exact ⟨k, .inl (by linarith)⟩
  · exact ⟨k, .inr (by linarith)⟩

/-- The square of the abscissa of the kinked circle at height `y > 2/5`, as a function of `y`. -/
private def sqWidth (y : ℝ) : ℝ := (1 - y ^ 2) * (1 - 2 * y) ^ 2

private theorem sqWidth_le {y y' : ℝ} (h : y ∈ Ioo (2 / 5 : ℝ) (3 / 5))
    (h' : y ≤ y' ∧ y' ≤ 1 / 2 ∨ 1 / 2 ≤ y' ∧ y' ≤ y) : sqWidth y' ≤ sqWidth y := by
  unfold sqWidth
  obtain ⟨h1, h2⟩ := h
  rcases h' with ⟨a, b⟩ | ⟨a, b⟩
  · exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      (by positivity) (by nlinarith)
  · have key : 0 ≤ (y - y') * ((2 * y' - 1 + (2 * y - 1)) *
        (3 - 2 * (2 * y' - 1 + (2 * y - 1)) - ((2 * y' - 1) ^ 2 + (2 * y - 1) ^ 2))) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by nlinarith))
    nlinarith [mul_nonneg (sub_nonneg.2 b) (mul_nonneg (sub_nonneg.2 a)
      (show (0 : ℝ) ≤ 2 * y - 1 by linarith))]

/-- A point above the height `2/5` that is farther from the axis than the curve is off it. -/
private theorem notMem_range_of_sqWidth_lt {x y : ℝ} (hy : y ∈ Ioo (2 / 5 : ℝ) (3 / 5))
    (h : sqWidth y < x ^ 2) : !₂[x, y] ∉ ⋃ i, range (kinkDiagram true false r₁ r₂ i) := by
  simp only [mem_iUnion, mem_range, not_exists]
  intro i u hu
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hu
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hu
  rw [kinkDiagram_apply] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  have hf : kinkProfile true false (Real.sin u) = 1 - 2 * Real.sin u := by
    simp [kinkProfile, kinkFactor_of_ge (h1 ▸ hy.1.le)]
  rw [hf, h1] at h0
  have hc : Real.cos u ^ 2 = 1 - y ^ 2 := by rw [← h1]; linarith [Real.sin_sq_add_cos_sq u]
  rw [← h0, mul_pow, hc] at h
  exact lt_irrefl _ h

/-- A point far from the origin is off the curve. -/
private theorem notMem_range_of_two_lt {x : EuclideanSpace ℝ (Fin 2)} (hx : 2 < ‖x‖) :
    x ∉ ⋃ i, range (kinkDiagram true false r₁ r₂ i) := by
  simp only [mem_iUnion, mem_range, not_exists]
  rintro i u rfl
  have ha := abs_kinkProfile_le_one true false (w := Real.sin u)
    ⟨Real.neg_one_le_sin u, Real.sin_le_one u⟩
  have hc : (Real.cos u * kinkProfile true false (Real.sin u)) ^ 2 ≤ 1 := by
    rw [← sq_abs, abs_mul]
    exact pow_le_one₀ (by positivity)
      (mul_le_one₀ (Real.abs_cos_le_one u) (abs_nonneg _) ha)
  have hn : ‖kinkDiagram true false r₁ r₂ i u‖ ^ 2 ≤ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, kinkDiagram_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [Real.sin_sq_le_one u]
  nlinarith

/-- The velocity of the kinked circle above the height `2/5`. -/
private theorem deriv_kinkDiagram_of_ge {i : Fin 1} {t : ℝ} (h : 2 / 5 < Real.sin t) :
    deriv (kinkDiagram true false r₁ r₂ i) t =
      !₂[-Real.sin t * (1 - 2 * Real.sin t) + Real.cos t * (-2 * Real.cos t), Real.cos t] := by
  have hφ : HasDerivAt (kinkProfile true false) (-2) (Real.sin t) := by
    refine HasDerivAt.congr_of_eventuallyEq ?_
      (eventually_of_mem (Ioi_mem_nhds h) fun w (hw : 2 / 5 < w) =>
        show kinkProfile true false w = 1 - 2 * w by simp [kinkProfile, kinkFactor_of_ge hw.le])
    simpa using ((hasDerivAt_id' (Real.sin t)).const_mul 2).const_sub 1
  have hd := (hasDerivAt_profCurve hφ).deriv
  rw [show kinkProfile true false (Real.sin t) = 1 - 2 * Real.sin t by
    simp [kinkProfile, kinkFactor_of_ge h.le]] at hd
  exact hd

/-- Shortly after the passage at `5π / 6`, in the direction of the sign `s`, the height of the
curve is on the side of `1/2` of the sign `-s`. -/
private theorem eventually_after {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℤ) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      let t := 5 * Real.pi / 6 + k * (2 * Real.pi) + s * θ
      Real.sin t ∈ Ioo (2 / 5 : ℝ) (3 / 5) ∧ Real.cos t < 0 ∧ 0 < s * (1 / 2 - Real.sin t) := by
  have hp := Real.pi_pos
  have hsin : ∀ θ, Real.sin (5 * Real.pi / 6 + k * (2 * Real.pi) + s * θ) =
      Real.sin (Real.pi / 6 - s * θ) := fun θ => by
    rw [show 5 * Real.pi / 6 + k * (2 * Real.pi) + s * θ =
      (Real.pi - (Real.pi / 6 - s * θ)) + k * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
  have hcos : ∀ θ, Real.cos (5 * Real.pi / 6 + k * (2 * Real.pi) + s * θ) =
      -Real.cos (Real.pi / 6 - s * θ) := fun θ => by
    rw [show 5 * Real.pi / 6 + k * (2 * Real.pi) + s * θ =
      (Real.pi - (Real.pi / 6 - s * θ)) + k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
  have hnear : ∀ᶠ θ in 𝓝 (0 : ℝ), Real.sin (Real.pi / 6 - s * θ) ∈ Ioo (2 / 5 : ℝ) (3 / 5) :=
    (show Continuous fun θ => Real.sin (Real.pi / 6 - s * θ) by fun_prop).continuousAt
      (Ioo_mem_nhds (by simp; norm_num) (by simp; norm_num))
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 6 by positivity)] with θ hθ hθ'
  intro t
  rw [hsin, hcos, neg_lt_zero]
  obtain ⟨h1, h2⟩ := hθ'
  refine ⟨hθ, Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩, ?_⟩ <;> rcases hs with rfl | rfl <;>
    simp only [one_mul, neg_mul, sub_neg_eq_add, neg_pos, sub_pos, sub_neg]
  any_goals linarith
  · exact Real.sin_pi_div_six ▸
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  · exact Real.sin_pi_div_six ▸
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- Just to the right of the passage at `5π / 6` in the direction of the sign `s` one is in the
component of the plane without the curve that holds every point far from the origin. -/
theorem eventually_right_unbounded (i : Fin 1) {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℤ) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let D := kinkDiagram true false r₁ r₂
      let t := 5 * Real.pi / 6 + k * (2 * Real.pi) + s * θ
      let O := (⋃ j, range (D j))ᶜ
      let q := D i t - ε • Knot.Frame.leftOf (s • deriv (D i) t)
      q ∈ O ∧ ∀ x, 2 < ‖x‖ → x ∈ connectedComponentIn O q := by
  filter_upwards [eventually_after hs k] with θ hθ
  set t := 5 * Real.pi / 6 + k * (2 * Real.pi) + s * θ
  obtain ⟨hy, hc, hside⟩ := hθ
  set y := Real.sin t
  set v := -y * (1 - 2 * y) + Real.cos t * (-2 * Real.cos t) with hvdef
  have hv : v < 0 := by
    have := Real.sin_sq_add_cos_sq t
    rw [hvdef]
    nlinarith [hy.1, hy.2]
  have hb : 0 < s * (1 / 2 - y) / (-v) := div_pos hside (neg_pos.2 hv)
  filter_upwards [Ioo_mem_nhdsGT hb] with ε hε
  intro D t' O q
  have hq : q = !₂[Real.cos t * (1 - 2 * y) + ε * (s * Real.cos t), y - ε * (s * v)] := by
    have hf : kinkProfile true false y = 1 - 2 * y := by
      simp [kinkProfile, kinkFactor_of_ge hy.1.le]
    have hd := deriv_kinkDiagram_of_ge (r₁ := r₁) (r₂ := r₂) (i := i) hy.1
    ext j
    fin_cases j <;> simp [q, D, t', Knot.Frame.leftOf, hd, kinkDiagram_apply, t, y, v]
    simp_all [t, y, v]
  set x' := Real.cos t * (1 - 2 * y) + ε * (s * Real.cos t) with hxdef
  set y' := y - ε * (s * v) with hydef
  have hbound : ε * -v < s * (1 / 2 - y) := (lt_div_iff₀ (neg_pos.2 hv)).1 hε.2
  have hεv : 0 < ε * -v := mul_pos hε.1 (neg_pos.2 hv)
  have hεc : 0 < ε * -Real.cos t := mul_pos hε.1 (neg_pos.2 hc)
  have hsq : Real.cos t ^ 2 = 1 - y ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  have hy' : y' ∈ Ioo (2 / 5 : ℝ) (3 / 5) := by
    rcases hs with rfl | rfl <;> constructor <;> rw [hydef] <;> linarith [hy.1, hy.2]
  have hwidth : sqWidth y' < x' ^ 2 := by
    refine lt_of_le_of_lt (sqWidth_le hy ?_) ?_
    · rcases hs with rfl | rfl
      · exact .inl ⟨by rw [hydef]; linarith, by rw [hydef]; linarith⟩
      · exact .inr ⟨by rw [hydef]; linarith, by rw [hydef]; linarith⟩
    · rw [sqWidth, ← hsq, ← mul_pow, hxdef]
      rcases hs with rfl | rfl
      · have : Real.cos t * (1 - 2 * y) < 0 := mul_neg_of_neg_of_pos hc (by linarith)
        nlinarith
      · have : 0 < Real.cos t * (1 - 2 * y) := mul_pos_of_neg_of_neg hc (by linarith)
        nlinarith
  have hx' : x' ≠ 0 := fun h => by
    rw [h] at hwidth
    nlinarith [show 0 ≤ sqWidth y' from mul_nonneg (by nlinarith [hy'.1, hy'.2]) (sq_nonneg _)]
  let ray : ℝ → EuclideanSpace ℝ (Fin 2) := fun l => !₂[l * x', y']
  have hray : ray '' Ici 1 ⊆ O := by
    rintro _ ⟨l, hl, rfl⟩
    refine notMem_range_of_sqWidth_lt hy' (hwidth.trans_le ?_)
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hl)
  have hqray : q ∈ ray '' Ici 1 := ⟨1, self_mem_Ici, by simp [ray, hq]⟩
  have hrayc : IsPreconnected (ray '' Ici 1) :=
    isPreconnected_Ici.image _ (by fun_prop)
  obtain ⟨l, hl, hl'⟩ : ∃ l ∈ Ici (1 : ℝ), 2 < ‖ray l‖ := by
    refine ⟨max 1 (3 / |x'|), mem_Ici.2 (le_max_left _ _), lt_of_lt_of_le ?_
      (PiLp.norm_apply_le (ray _) 0)⟩
    show 2 < ‖max 1 (3 / |x'|) * x'‖
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))]
    calc (2 : ℝ) < 3 / |x'| * |x'| := by rw [div_mul_cancel₀ _ (abs_ne_zero.2 hx')]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  have hfar : IsPreconnected {x : EuclideanSpace ℝ (Fin 2) | 2 < ‖x‖} :=
    Schoenflies.isPreconnected_norm_gt
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) zero_le_two
  have hall := (hrayc.union (ray l) (mem_image_of_mem _ hl) hl' hfar).subset_connectedComponentIn
    (Or.inl hqray) (union_subset hray fun x hx => notMem_range_of_two_lt hx)
  exact ⟨hray hqray, fun x hx => hall (Or.inr hx)⟩

end Diagram.Witness

end
