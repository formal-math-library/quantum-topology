/-
The readings of a rectangle with a vertex on top, in the coordinates of its ends.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndSets
import Canon.Lemmas.FloerAnalysis.TRI.VertexCoordinates

/-!
# Vertices of rectangles on top

The reading with the vertex `-i`, `-1` or the moving vertex of a rectangle on top differs, deep in
the end there, from the end of the strip turned downwards, turned by `-i`, or translated to the
moving vertex, by the reflection `s ↦ 1 - s` and a translation in time up to an error that tends
to zero uniformly, also when the height converges to a positive one.  In the half plane the three
readings send `E` to `1 - (1 - a)/E`, `a (1 - E)/(a - E)` and `a/(1 - E)`, where `a = e^{-πh}`.

## Main results

* `FloerAnalysis.exists_reflectedCoordinate_seq`: reflected coordinates for converging data.
* `FloerAnalysis.exists_rectangleReading_bottom`, `…_side`, `…_moving`: the three vertices.
-/

open Complex Set Filter Topology HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis

open StripDisc (halfPlanePoint_ne_zero)
open GLUB (stripPointIn)

/-- Reflected coordinates whose exponential downwards is `α n (1 - ν n / E)`, for data that
converge to positive numbers. -/
theorem exists_reflectedCoordinate_seq {α ν : ℕ → ℝ} {α₀ ν₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀))
    (hα₀ : 0 < α₀) (hν : Tendsto ν atTop (𝓝 ν₀)) (hν₀ : 0 < ν₀) :
    ∃ (η : ℕ → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) (c T₀ : ℝ),
      (∀ ε > 0, ∃ T, ∀ᶠ n in atTop, ∀ s t, T ≤ t →
        dist (η n (s, t)).1 (unitInterval.symm s) ≤ ε ∧ |(η n (s, t)).2 - (t + c)| ≤ ε) ∧
      ∀ᶠ n in atTop, ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), T₀ ≤ t →
        cexp (π * I * (((η n (s, t)).1 : ℝ) + (-1 * (η n (s, t)).2 : ℝ) * I)) =
          (α n : ℂ) * (1 - (ν n : ℂ) / cexp (π * I * ((s : ℝ) + t * I))) := by
  obtain ⟨η, T₀, hη, he⟩ := exists_reflectedCoordinate one_pos
  simp only [Real.log_one, zero_div, add_zero] at hη
  have hlν : Tendsto (fun n => Real.log (ν n) / π) atTop (𝓝 (Real.log ν₀ / π)) :=
    (((Real.continuousAt_log hν₀.ne').tendsto.comp hν)).div_const π
  have hlα : Tendsto (fun n => Real.log (α n) / π) atTop (𝓝 (Real.log α₀ / π)) :=
    (((Real.continuousAt_log hα₀.ne').tendsto.comp hα)).div_const π
  refine ⟨fun n p => ((η (p.1, p.2 + Real.log (ν n) / π)).1,
      (η (p.1, p.2 + Real.log (ν n) / π)).2 + Real.log (α n) / π),
    Real.log ν₀ / π + Real.log α₀ / π, T₀ - Real.log ν₀ / π + 1, fun ε hε => ?_, ?_⟩
  · obtain ⟨T, hT⟩ := hη (ε / 2) (half_pos hε)
    refine ⟨T - Real.log ν₀ / π + ε, ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 hlν (ε / 4) (by linarith),
      Metric.tendsto_nhds.1 hlα (ε / 4) (by linarith)] with n h1 h2 s t ht
    rw [Real.dist_eq] at h1 h2
    obtain ⟨h1l, h1r⟩ := abs_lt.1 h1
    obtain ⟨h2l, h2r⟩ := abs_lt.1 h2
    obtain ⟨e1, e2⟩ := hT s (t + Real.log (ν n) / π) (by linarith)
    obtain ⟨e2l, e2r⟩ := abs_le.1 e2
    exact ⟨e1.trans (by linarith), abs_le.2 ⟨by linarith, by linarith⟩⟩
  · filter_upwards [Metric.tendsto_nhds.1 hlν 1 one_pos, hν.eventually_const_lt hν₀,
      hα.eventually_const_lt hα₀] with n h1 hνn hαn s t ht
    rw [Real.dist_eq] at h1
    obtain ⟨h1l, -⟩ := abs_lt.1 h1
    have h := he s (t + Real.log (ν n) / π) (by linarith)
    set p := η (s, t + Real.log (ν n) / π)
    have e1 : cexp (π * I * ((p.1 : ℝ) + (-1 * (p.2 + Real.log (α n) / π) : ℝ) * I)) =
        (α n : ℂ) * cexp (π * I * ((p.1 : ℝ) + (-1 * p.2 : ℝ) * I)) := by
      rw [← Real.exp_log hαn, ofReal_exp, ← Complex.exp_add, Real.log_exp]
      congr 1
      push_cast
      field_simp
      linear_combination (-(Real.log (α n) : ℂ)) * I_mul_I
    have e2 : cexp (π * I * ((s : ℝ) + ((t + Real.log (ν n) / π : ℝ) : ℂ) * I)) =
        cexp (π * I * ((s : ℝ) + t * I)) / (ν n : ℂ) := by
      rw [← Real.exp_log hνn, ofReal_exp, ← Complex.exp_sub, Real.log_exp]
      congr 1
      push_cast
      field_simp
      linear_combination ((Real.log (ν n) : ℂ)) * I_mul_I
    rw [e1, h, e2, ofReal_one, one_div_div]

/-- A point of an end as a point of the strip. -/
theorem coe_endPoint_eq_stripMap (r : Circle) (σ : ℝ) (p : Icc (0 : ℝ) 1 × ℝ) :
    (endPoint r σ p : ℂ) = r * stripMap ((p.1 : ℝ) + (σ * p.2 : ℝ) * I) :=
  rfl

/-- The half plane point of the disc turned by `-i`. -/
theorem halfPlanePoint_negI_mul_stripMap {w : ℂ} (hE : cexp (π * I * w) + I ≠ 0)
    (h1 : cexp (π * I * w) + 1 ≠ 0) :
    -I * stripMap w ≠ -I ∧
      halfPlanePoint (-I * stripMap w) = (cexp (π * I * w) - 1) / (cexp (π * I * w) + 1) := by
  have hd : stripMap w * (cexp (π * I * w) + I) = -I * (cexp (π * I * w) - I) := by
    rw [stripMap, div_mul_cancel₀ _ hE]
  generalize cexp (π * I * w) = E at hE h1 hd
  generalize stripMap w = y at hd
  have hy : y ≠ 1 := fun e => h1 (mul_left_cancel₀ (show (1 : ℂ) + I ≠ 0 from fun h => by
    simpa using congrArg Complex.re h) (by rw [e] at hd; linear_combination hd + I_mul_I))
  refine ⟨fun e => hy (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) (e.trans (mul_one _).symm)), ?_⟩
  have hy1 : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
  have e1 : (1 : ℂ) + I * (-I * y) = 1 + y := by linear_combination (-y) * I_mul_I
  have e2 : (1 : ℂ) - I * (-I * y) = 1 - y := by linear_combination y * I_mul_I
  rw [halfPlanePoint, e1, e2, div_eq_div_iff hy1 h1]
  linear_combination (I + 1) * hd + (I + 1 - y - E) * I_mul_I

/-- Points deep in the strip in the half plane. -/
theorem halfPlanePoint_stripPointIn (s : Icc (0 : ℝ) 1) (t : ℝ) :
    (stripPointIn s t : ℂ) ≠ -I ∧ (stripPointIn s t : ℂ) ≠ I ∧
      halfPlanePoint (stripPointIn s t) = cexp (π * I * ((s : ℝ) + t * I)) := by
  have hre : ((s : ℝ) + t * I : ℂ).re ∈ Icc (0 : ℝ) 1 := by simp
  have hE := exp_pi_I_mul_add_I_ne_zero hre.1 hre.2
  rw [show (stripPointIn s t : ℂ) = stripMap ((s : ℝ) + t * I) from rfl]
  exact ⟨stripMap_ne_neg_I hE, stripMap_ne_I hre, halfPlanePoint_stripMap hE⟩

/-- A turn in the half plane. -/
theorem halfPlanePoint_turnMap (k : ℝ) {z : Metric.closedBall (0 : ℂ) 1} {H : ℂ}
    (h : (z : ℂ) ≠ -I ∧ halfPlanePoint z = H) (hH : H ≠ 0) :
    (turnMap k z : ℂ) ≠ -I ∧
      halfPlanePoint (turnMap k z) = 1 - (Real.exp (-(π * k)) : ℂ) / H := by
  obtain ⟨h1, rfl⟩ := h
  refine halfPlanePoint_rectangleTurn k (mem_closedBall_zero_iff.1 z.2) h1 fun e => hH ?_
  simp [halfPlanePoint, e]

/-- A translation in the half plane. -/
theorem halfPlanePoint_diskShift (c : ℝ) {z : Metric.closedBall (0 : ℂ) 1} {H : ℂ}
    (h : (z : ℂ) ≠ -I ∧ halfPlanePoint z = H) :
    (diskShift c z : ℂ) ≠ -I ∧
      halfPlanePoint (diskShift c z) = (Real.exp (-(π * c)) : ℂ) * H := by
  obtain ⟨h1, rfl⟩ := h
  have hz := mem_closedBall_zero_iff.1 z.2
  rw [show (diskShift c z : ℂ) = stripShift c z from rfl]
  refine ⟨fun e => h1 ?_, halfPlanePoint_stripShift c hz⟩
  rw [← stripShift_neg_stripShift c hz, e, stripShift_neg_I]

variable {h : ℕ → ℝ} {h₀ : ℝ}

/-- `e^{-πh}` converges to a number below one. -/
theorem tendsto_exp_neg_height (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => Real.exp (-(π * h n))) atTop (𝓝 (Real.exp (-(π * h₀)))) :=
  (Real.continuous_exp.tendsto _).comp ((hh.const_mul π).neg)

/-- Deep in the strip the exponential is below any positive number. -/
theorem exists_norm_exp_lt {r : ℝ} (hr : 0 < r) :
    ∃ T, ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), T ≤ t → ‖cexp (π * I * ((s : ℝ) + t * I))‖ < r := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop Real.pi_pos)).eventually (eventually_lt_nhds hr))
  refine ⟨T, fun s t ht => lt_of_eq_of_lt ?_ (hT t ht)⟩
  simp [Complex.norm_exp]

/-- **The vertex `-i` on top.** -/
theorem exists_rectangleReading_bottom (hh : Tendsto h atTop (𝓝 h₀)) (hh₀ : 0 < h₀) :
    ∃ (η : ℕ → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) (c T₀ : ℝ),
      (∀ ε > 0, ∃ T, ∀ᶠ n in atTop, ∀ s t, T ≤ t →
        dist (η n (s, t)).1 (unitInterval.symm s) ≤ ε ∧ |(η n (s, t)).2 - (t + c)| ≤ ε) ∧
      ∀ᶠ n in atTop, ∀ s t, T₀ ≤ t →
        rectangleReading 0 (h n) s t = endPoint 1 (-1) (η n (s, t)) := by
  obtain ⟨η, c, T₀, hη, he⟩ := exists_reflectedCoordinate_seq (α := fun _ => 1)
    tendsto_const_nhds one_pos ((tendsto_exp_neg_height hh).const_sub 1)
    (sub_pos.2 (exp_neg_pi_mul_lt_one hh₀))
  refine ⟨η, c, T₀, hη, ?_⟩
  filter_upwards [he, hh.eventually_const_lt hh₀] with n hn hpos s t ht
  obtain ⟨a1, a2, a3⟩ := halfPlanePoint_stripPointIn s t
  have e := hn s t ht
  have hp := exp_pi_I_mul_add_I_ne_zero
    (w := (((η n (s, t)).1 : ℝ) : ℂ) + (-1 * (η n (s, t)).2 : ℝ) * I)
    (by simpa using (η n (s, t)).1.2.1) (by simpa using (η n (s, t)).1.2.2)
  obtain ⟨b1, b2⟩ := halfPlanePoint_turnMap (dualHeight (h n)) ⟨a1, a3⟩ (Complex.exp_ne_zero _)
  have hcoe := coe_endPoint_eq_stripMap 1 (-1) (η n (s, t))
  rw [Circle.coe_one, one_mul] at hcoe
  refine Subtype.ext (eq_of_halfPlanePoint_eq b1 (hcoe ▸ stripMap_ne_neg_I hp) ?_)
  refine b2.trans (Eq.trans ?_ ((congrArg halfPlanePoint hcoe).trans
    ((halfPlanePoint_stripMap hp).trans e)).symm)
  rw [exp_neg_dualHeight hpos, ofReal_one, one_mul]

/-- **The vertex `-1` on top.** -/
theorem exists_rectangleReading_side (hh : Tendsto h atTop (𝓝 h₀)) (hh₀ : 0 < h₀) :
    ∃ (η : ℕ → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) (c T₀ : ℝ),
      (∀ ε > 0, ∃ T, ∀ᶠ n in atTop, ∀ s t, T ≤ t →
        dist (η n (s, t)).1 (unitInterval.symm s) ≤ ε ∧ |(η n (s, t)).2 - (t + c)| ≤ ε) ∧
      ∀ᶠ n in atTop, ∀ s t, T₀ ≤ t →
        rectangleReading 1 (h n) s t = endPoint circleNegI (-1) (η n (s, t)) := by
  set a₀ := Real.exp (-(π * h₀)) with ha₀
  have hlt : a₀ < 1 := exp_neg_pi_mul_lt_one hh₀
  have hpos₀ : 0 < a₀ := Real.exp_pos _
  have ha := tendsto_exp_neg_height hh
  obtain ⟨η, c, T₀, hη, he⟩ := exists_reflectedCoordinate_seq
    ((ha.const_add 1).div (ha.const_sub 1) (sub_pos.2 hlt).ne')
    (div_pos (by linarith) (sub_pos.2 hlt))
    ((ha.const_mul 2).div (ha.const_add 1) (by linarith : (1 + a₀) ≠ 0))
    (by positivity)
  obtain ⟨T₁, hT₁⟩ := exists_norm_exp_lt (half_pos hpos₀)
  refine ⟨η, c, max T₀ T₁, hη, ?_⟩
  filter_upwards [he, hh.eventually_const_lt hh₀, ha.eventually_const_lt (half_lt_self hpos₀)]
    with n hn hpos han s t ht
  have e := hn s t ((le_max_left _ _).trans ht)
  have hsmall := hT₁ s t ((le_max_right _ _).trans ht)
  obtain ⟨a1, a2, a3⟩ := halfPlanePoint_stripPointIn s t
  set E := cexp (π * I * ((s : ℝ) + t * I)) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  set a : ℝ := Real.exp (-(π * h n)) with haa
  have ha1 : a < 1 := exp_neg_pi_mul_lt_one hpos
  have hEa : E - (a : ℂ) ≠ 0 := sub_ne_zero.2 fun h => by
    rw [h, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hsmall
    linarith
  obtain ⟨b1, b2⟩ := halfPlanePoint_turnMap (h n) ⟨a1, a3⟩ hE0
  have hH : (1 : ℂ) - (a : ℂ) / E ≠ 0 := by
    rw [one_sub_div hE0]
    exact div_ne_zero hEa hE0
  obtain ⟨c1, c2⟩ := halfPlanePoint_turnMap (dualHeight (h n)) ⟨b1, b2⟩ hH
  rw [exp_neg_dualHeight hpos] at c2
  set p := η n (s, t) with hp'
  have hp := exp_pi_I_mul_add_I_ne_zero (w := ((p.1 : ℝ) : ℂ) + (-1 * p.2 : ℝ) * I)
    (by simpa using p.1.2.1) (by simpa using p.1.2.2)
  have hcoe := coe_endPoint_eq_stripMap circleNegI (-1) p
  rw [show ((circleNegI : Circle) : ℂ) = -I by simp [circleNegI]] at hcoe
  have h1a : (1 : ℂ) - a ≠ 0 := by exact_mod_cast (sub_pos.2 ha1).ne'
  have h1a' : (1 : ℂ) + a ≠ 0 := by
    exact_mod_cast (by linarith [Real.exp_pos (-(π * h n))] : (0 : ℝ) < 1 + a).ne'
  have e' : cexp (π * I * ((p.1 : ℝ) + (-1 * p.2 : ℝ) * I)) =
      (1 + a) / (1 - a) * (1 - 2 * a / (1 + a) / E) :=
    e.trans (by simp only [Pi.div_apply, ← haa]; push_cast; rfl)
  have hE' : cexp (π * I * ((p.1 : ℝ) + (-1 * p.2 : ℝ) * I)) + 1 =
      2 * (E - a) / ((1 - a) * E) := by
    rw [e']
    field_simp
    ring
  have hp1 : cexp (π * I * ((p.1 : ℝ) + (-1 * p.2 : ℝ) * I)) + 1 ≠ 0 := by
    rw [hE']
    exact div_ne_zero (mul_ne_zero two_ne_zero hEa) (mul_ne_zero h1a hE0)
  obtain ⟨d1, d2⟩ := halfPlanePoint_negI_mul_stripMap hp hp1
  refine Subtype.ext (eq_of_halfPlanePoint_eq c1 (hcoe ▸ d1) ?_)
  refine c2.trans (Eq.trans ?_ ((congrArg halfPlanePoint hcoe).trans d2).symm)
  rw [hE', e', ← haa]
  push_cast
  field_simp
  ring

/-- **The moving vertex on top.** -/
theorem exists_rectangleReading_moving (hh : Tendsto h atTop (𝓝 h₀)) (hh₀ : 0 < h₀) :
    ∃ (η : ℕ → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) (c T₀ : ℝ),
      (∀ ε > 0, ∃ T, ∀ᶠ n in atTop, ∀ s t, T ≤ t →
        dist (η n (s, t)).1 (unitInterval.symm s) ≤ ε ∧ |(η n (s, t)).2 - (t + c)| ≤ ε) ∧
      ∀ᶠ n in atTop, ∀ s t, T₀ ≤ t →
        rectangleReading 2 (h n) s t = diskShift (h n) (endPoint circleNegI (-1) (η n (s, t))) := by
  obtain ⟨η, c, T₀, hη, he⟩ := exists_reflectedCoordinate_seq (α := fun _ => 1) (ν := fun _ => 2)
    tendsto_const_nhds one_pos tendsto_const_nhds two_pos
  set a₀ := Real.exp (-(π * h₀)) with ha₀
  have hlt : a₀ < 1 := exp_neg_pi_mul_lt_one hh₀
  have hpos₀ : 0 < a₀ := Real.exp_pos _
  obtain ⟨T₁, hT₁⟩ := exists_norm_exp_lt (half_pos (sub_pos.2 hlt))
  refine ⟨η, c, max T₀ T₁, hη, ?_⟩
  filter_upwards [he, hh.eventually_const_lt hh₀,
    (tendsto_exp_neg_height hh).eventually_lt_const (show a₀ < (1 + a₀) / 2 by linarith)]
    with n hn hpos han s t ht
  have e := hn s t ((le_max_left _ _).trans ht)
  have hsmall := hT₁ s t ((le_max_right _ _).trans ht)
  obtain ⟨a1, a2, a3⟩ := halfPlanePoint_stripPointIn s t
  set E := cexp (π * I * ((s : ℝ) + t * I)) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  set a : ℝ := Real.exp (-(π * h n)) with haa
  have h1a : (1 : ℂ) - a ≠ 0 := by exact_mod_cast (sub_pos.2 (exp_neg_pi_mul_lt_one hpos)).ne'
  have hne : ∀ r : ℝ, (1 - a₀) / 2 ≤ r → E - (r : ℂ) ≠ 0 := fun r hr => sub_ne_zero.2 fun h => by
    rw [h, norm_real, Real.norm_of_nonneg (le_trans (by linarith) hr)] at hsmall
    linarith
  have hE1 : E - 1 ≠ 0 := by exact_mod_cast hne 1 (by linarith)
  have hEa : E - (1 - a : ℂ) ≠ 0 := by exact_mod_cast hne (1 - a) (by linarith)
  obtain ⟨b1, b2⟩ := halfPlanePoint_turnMap (dualHeight (h n)) ⟨a1, a3⟩ hE0
  rw [exp_neg_dualHeight hpos, ← haa] at b2
  push_cast at b2
  have hH : (1 : ℂ) - (1 - a) / E ≠ 0 := by
    rw [one_sub_div hE0]
    exact div_ne_zero hEa hE0
  obtain ⟨c1, c2⟩ := halfPlanePoint_turnMap (h n) ⟨b1, b2⟩ hH
  have hK : (1 : ℂ) - a / (1 - (1 - a) / E) = (1 - a) * (E - 1) / (E - (1 - a)) := by
    rw [one_sub_div hE0, div_div_eq_mul_div, one_sub_div hEa]
    congr 1
    ring
  have hH₂ : (1 : ℂ) - a / (1 - (1 - a) / E) ≠ 0 :=
    hK ▸ div_ne_zero (mul_ne_zero h1a hE1) hEa
  rw [← haa] at c2
  obtain ⟨d1, d2⟩ := halfPlanePoint_turnMap (dualHeight (h n)) ⟨c1, c2⟩ hH₂
  rw [exp_neg_dualHeight hpos, ← haa] at d2
  set p := η n (s, t)
  have hp := exp_pi_I_mul_add_I_ne_zero (w := ((p.1 : ℝ) : ℂ) + (-1 * p.2 : ℝ) * I)
    (by simpa using p.1.2.1) (by simpa using p.1.2.2)
  have hp1 : cexp (π * I * ((p.1 : ℝ) + (-1 * p.2 : ℝ) * I)) + 1 ≠ 0 := by
    rw [e, ofReal_one, one_mul, one_sub_div hE0, div_add_one hE0]
    refine div_ne_zero ?_ hE0
    push_cast
    rw [show E - 2 + E = 2 * (E - 1) by ring]
    exact mul_ne_zero two_ne_zero hE1
  obtain ⟨e1, e2⟩ := halfPlanePoint_negI_mul_stripMap hp hp1
  have hcoe := coe_endPoint_eq_stripMap circleNegI (-1) p
  rw [show ((circleNegI : Circle) : ℂ) = -I by simp [circleNegI]] at hcoe
  obtain ⟨f1, f2⟩ := halfPlanePoint_diskShift (h n)
    (z := endPoint circleNegI (-1) p) ⟨hcoe ▸ e1, (congrArg halfPlanePoint hcoe).trans e2⟩
  refine Subtype.ext (eq_of_halfPlanePoint_eq d1 f1 ?_)
  refine d2.trans (Eq.trans ?_ f2.symm)
  have hq : (1 : ℂ) * (1 - 2 / E) + 1 = 2 * (E - 1) / E := by
    field_simp
    ring
  rw [e, ← haa, hK]
  push_cast
  rw [hq]
  field_simp
  ring

end FloerAnalysis
