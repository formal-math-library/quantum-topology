/-
The levels at which two winding profiles one turn apart meet.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingProfile
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# One turn across the middle

The profile with `a + 1` turns left and `b` right of the middle exceeds that with `a` and `b + 1`
by a step that rises from `0` to `1` left of the middle and falls back right of it.  Two curves
with these profiles, the second raised by a small height that is positive except in a dip where
the step is strictly between `0` and `1`, meet exactly twice: once on each side of the middle,
near the top of the step, and transversally.

## Main definitions

* `FloerAnalysis.Surgery.stepTurns`: the step.
* `FloerAnalysis.Surgery.dipHeight`: the heights, one outside a short movable dip.

## Main results

* `FloerAnalysis.Surgery.windingTurns_succ_sub`: the step is the difference of the profiles.
* `FloerAnalysis.Surgery.exists_step_crossings`: the two crossings.
-/

open Set Real
open scoped ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- The step between two profiles one turn apart, `1` on the middle and `0` outside the band. -/
def stepTurns (θ : ℝ) : ℝ :=
  smoothStep (-(1 / 2)) (-(1 / 4)) θ - smoothStep (1 / 4) (1 / 2) θ

/-- The step is the difference of the profiles. -/
theorem windingTurns_succ_sub (a b : ℕ) (θ : ℝ) :
    windingTurns (1 / 2) (1 / 4) (a + 1) b θ - windingTurns (1 / 2) (1 / 4) a (b + 1) θ =
      stepTurns θ := by
  simp only [windingTurns, stepTurns]
  push_cast
  ring

/-- The step is smooth. -/
theorem contDiff_stepTurns : ContDiff ℝ ∞ stepTurns :=
  (contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)

/-- The bump of the plateau: `1` where the cosine is at most `cos (1 / 44)` and `0` where it is at
least `cos (1 / 48)`. -/
def dipBump (x : ℝ) : ℝ :=
  1 - smoothStep (Real.cos (1 / 44)) (Real.cos (1 / 48)) (Real.cos x)

/-- The wave of the dip: the negative cosine of the angle moved by a hyperbolic motion of the
circle, negative only where the cosine exceeds a bound above `cos (1 / 48)`. -/
def dipWave (x : ℝ) : ℝ :=
  (198 / 100 - 19801 / 10000 * Real.cos x) / (19801 / 10000 - 198 / 100 * Real.cos x)

/-- The height of the moved longitude: `1` outside a short dip about `θ = -(3 / 8) - e`, where it
is `-1`, and a positive multiple of a moved cosine. -/
def dipHeight (e θ : ℝ) : ℝ :=
  (1 - dipBump (θ + 3 / 8 + e)) * dipWave (θ + 3 / 8 + e) + dipBump (θ + 3 / 8 + e)

/-- The thresholds of the dip increase, and the wave is positive from the second on. -/
theorem cos_dip_lt : Real.cos (1 / 44 : ℝ) < Real.cos (1 / 48) ∧
    19801 / 10000 * Real.cos (1 / 48 : ℝ) < 198 / 100 := by
  have hπ := Real.pi_gt_three
  refine ⟨Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by norm_num), ?_⟩
  have h := Real.cos_le_one_sub_mul_cos_sq (x := (1 / 48 : ℝ)) (by rw [abs_of_pos] <;> linarith)
  have h2 : (2 : ℝ) / 10 ≤ 2 / π ^ 2 := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith [Real.pi_lt_d2]
  nlinarith

/-- The denominator of the wave is positive. -/
theorem dipWave_denom_pos (x : ℝ) : 0 < 19801 / 10000 - 198 / 100 * Real.cos x := by
  linarith [Real.cos_le_one x]

/-- The bump is smooth. -/
theorem contDiff_dipBump : ContDiff ℝ ∞ dipBump :=
  contDiff_const.sub ((contDiff_smoothStep _ _).comp Real.contDiff_cos)

/-- The height is smooth. -/
theorem contDiff_dipHeight (e : ℝ) : ContDiff ℝ ∞ (dipHeight e) := by
  have hw : ContDiff ℝ ∞ dipWave :=
    (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)).div (contDiff_const.sub
      (contDiff_const.mul Real.contDiff_cos)) fun x => (dipWave_denom_pos x).ne'
  have hx : ContDiff ℝ ∞ fun θ : ℝ => θ + 3 / 8 + e :=
    (contDiff_id.add contDiff_const).add contDiff_const
  exact ((contDiff_const.sub (contDiff_dipBump.comp hx)).mul (hw.comp hx)).add
    (contDiff_dipBump.comp hx)

/-- The height is periodic. -/
theorem periodic_dipHeight (e : ℝ) : Function.Periodic (dipHeight e) (2 * π) := fun θ => by
  simp only [dipHeight, dipBump, dipWave, show θ + 2 * π + 3 / 8 + e = θ + 3 / 8 + e + 2 * π by ring,
    Real.cos_add_two_pi]

/-- The bump is between zero and one. -/
theorem dipBump_mem_Icc (x : ℝ) : dipBump x ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩

/-- The wave is at most one in absolute value. -/
theorem abs_dipWave_le (x : ℝ) : |dipWave x| ≤ 1 := by
  rw [dipWave, abs_div, abs_of_pos (dipWave_denom_pos x), div_le_one (dipWave_denom_pos x), abs_le]
  constructor <;> nlinarith [Real.cos_le_one x, Real.neg_one_le_cos x]

/-- The height is at most `1` in absolute value. -/
theorem abs_dipHeight_le (e θ : ℝ) : |dipHeight e θ| ≤ 1 := by
  obtain ⟨h0, h1⟩ := dipBump_mem_Icc (θ + 3 / 8 + e)
  obtain ⟨h2, h3⟩ := abs_le.1 (abs_dipWave_le (θ + 3 / 8 + e))
  rw [dipHeight, abs_le]
  constructor <;> nlinarith

/-- Outside the dip the height is one. -/
theorem dipHeight_eq_one {e θ : ℝ} (he : |e| ≤ 1 / 128) (h0 : -π ≤ θ) (h1 : θ ≤ π)
    (hθ : θ ≤ -(13 / 32) ∨ -(11 / 32) ≤ θ) : dipHeight e θ = 1 := by
  have hπ := Real.pi_gt_three
  obtain ⟨he0, he1⟩ := abs_le.1 he
  have hcos : Real.cos (θ + 3 / 8 + e) ≤ Real.cos (1 / 44) := by
    rcases le_or_gt (θ + 3 / 8 + e) π with hle | hgt
    · rcases lt_or_ge (θ + 3 / 8 + e) (-π) with hlt | hge
      · linarith
      rw [← Real.cos_abs (θ + 3 / 8 + e)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (abs_le.2 ⟨hge, hle⟩) ?_
      rcases hθ with h | h
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    · rw [← Real.cos_two_pi_sub (θ + 3 / 8 + e)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
  rw [dipHeight, dipBump, smoothStep_of_le cos_dip_lt.1 hcos]
  ring

/-- The values of the step left and right of the middle. -/
theorem stepTurns_eq {θ : ℝ} :
    (θ ≤ 1 / 4 → stepTurns θ = smoothStep (-(1 / 2)) (-(1 / 4)) θ) ∧
      (-(1 / 4) ≤ θ → stepTurns θ = 1 - smoothStep (1 / 4) (1 / 2) θ) := by
  constructor <;> intro h
  · rw [stepTurns, smoothStep_of_le (by norm_num) h, sub_zero]
  · rw [stepTurns, smoothStep_of_ge (by norm_num) h]

/-- The step is between zero and one. -/
theorem stepTurns_mem_Icc (θ : ℝ) : stepTurns θ ∈ Icc (0 : ℝ) 1 := by
  rcases le_total θ (1 / 4) with h | h
  · rw [stepTurns_eq.1 h]
    exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · rw [stepTurns_eq.2 (by linarith)]
    exact ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩

/-- A function that increases on an interval with positive derivative, starts below and ends
above a value, takes it exactly once. -/
theorem exists_unique_level {F F' : ℝ → ℝ} {lo hi v : ℝ} (h : lo ≤ hi)
    (hF : ∀ θ, HasDerivAt F (F' θ) θ) (hpos : ∀ θ ∈ Icc lo hi, 0 < F' θ) (hlo : F lo < v)
    (hhi : v < F hi) :
    ∃ u ∈ Ioo lo hi, F u = v ∧ ∀ θ ∈ Icc lo hi, F θ = v → θ = u := by
  have hc : Continuous F := continuous_iff_continuousAt.2 fun θ => (hF θ).continuousAt
  obtain ⟨u, hu, huv⟩ := intermediate_value_Ioo h hc.continuousOn ⟨hlo, hhi⟩
  have hmono : StrictMonoOn F (Icc lo hi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun θ hθ => ?_
    rw [(hF θ).deriv]
    exact hpos θ (interior_subset hθ)
  exact ⟨u, hu, huv, fun θ hθ e => hmono.injOn hθ (Ioo_subset_Icc_self hu) (e.trans huv.symm)⟩

/-- A whole number of turns strictly between none and two is one. -/
theorem eq_two_pi_of_eq_int_mul {F : ℝ} {k : ℤ} (h : F = k * (2 * π)) (h0 : 0 < F)
    (h1 : F < 4 * π) : F = 2 * π := by
  have hπ := Real.pi_pos
  rw [h] at h0 h1
  have hk0 : (0 : ℝ) < k := pos_of_mul_pos_left h0 (by positivity)
  have hk2 : (k : ℝ) < 2 := lt_of_mul_lt_mul_right (by linarith) (by positivity : (0 : ℝ) ≤ 2 * π)
  have h2 : k = 1 := by
    have : (0 : ℤ) < k := by exact_mod_cast hk0
    have : k < 2 := by exact_mod_cast hk2
    omega
  rw [h, h2, Int.cast_one, one_mul]

/-- **The two crossings.**  For small `ζ` and much smaller perturbations `r` the equation
`2 π step + ζ dip + r ∈ 2 π ℤ` has on one period exactly two solutions, one in the rise after the
dip and one in the fall; at both its value is `2 π`, and it increases at the first and decreases
at the second. -/
theorem exists_step_crossings {e₀ : ℝ} (he₀ : |e₀| ≤ 1 / 128) :
    ∃ ζ₀ > 0, ∀ ζ : ℝ, 0 < ζ → ζ < ζ₀ → ∃ ξ > 0,
    ∀ r : ℝ → ℝ, Differentiable ℝ r → (∀ θ, |r θ| < ξ) → (∀ θ, |deriv r θ| < ξ) →
      ∃ u ∈ Ioo (-(11 / 32) : ℝ) (-(1 / 4)), ∃ v ∈ Ioo (1 / 4 : ℝ) (1 / 2),
        (∀ θ ∈ Icc (-π) π, (∃ k : ℤ, 2 * π * stepTurns θ + ζ * dipHeight e₀ θ + r θ = k * (2 * π)) ↔
          θ = u ∨ θ = v) ∧
        (∀ θ ∈ ({u, v} : Set ℝ), 2 * π * stepTurns θ + ζ * dipHeight e₀ θ + r θ = 2 * π) ∧
        0 < 2 * π * deriv stepTurns u + deriv r u ∧ 2 * π * deriv stepTurns v + deriv r v < 0 := by
  have hπ := Real.pi_gt_three
  have hπ0 : 0 ≤ 2 * π := by linarith
  have hlt : (-(1 / 2) : ℝ) < -(1 / 4) ∧ (1 / 4 : ℝ) < 1 / 2 := by norm_num
  set A := smoothStep (-(1 / 2) : ℝ) (-(1 / 4)) with hA
  set B := smoothStep (1 / 4 : ℝ) (1 / 2) with hB
  have hAc : Continuous A := (contDiff_smoothStep _ _).continuous
  have hBc : Continuous B := (contDiff_smoothStep _ _).continuous
  have hAmono : Monotone A := monotone_smoothStep hlt.1
  have hBmono : Monotone B := monotone_smoothStep hlt.2
  have hA01 : ∀ θ, 0 ≤ A θ ∧ A θ ≤ 1 := fun θ =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hB01 : ∀ θ, 0 ≤ B θ ∧ B θ ≤ 1 := fun θ =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hA1 : A (-(1 / 4)) = 1 := smoothStep_of_ge hlt.1 le_rfl
  have hB0 : B (1 / 4) = 0 := smoothStep_of_le hlt.2 le_rfl
  have hB1 : B (1 / 2) = 1 := smoothStep_of_ge hlt.2 le_rfl
  have hm0 : 0 < A (-(13 / 32)) := by
    have h := strictMonoOn_smoothStep (lo := (-(1 / 2) : ℝ)) (hi := -(1 / 4))
      (a := -(1 / 2)) (b := -(13 / 32)) (by norm_num) (by norm_num) (by norm_num)
    rwa [smoothStep_of_le hlt.1 le_rfl] at h
  have hm1 : A (-(11 / 32)) < 1 := by
    have h := strictMonoOn_smoothStep (lo := (-(1 / 2) : ℝ)) (hi := -(1 / 4))
      (a := -(11 / 32)) (b := -(1 / 4)) (by norm_num) (by norm_num) (by norm_num)
    rw [← hA, hA1] at h
    exact h
  set m := min (A (-(13 / 32))) (1 - A (-(11 / 32))) with hm
  have hmpos : 0 < m := lt_min hm0 (sub_pos.2 hm1)
  have hmA : m ≤ A (-(13 / 32)) := min_le_left _ _
  have hmB : m ≤ 1 - A (-(11 / 32)) := min_le_right _ _
  have hm1' : m ≤ 1 := hmA.trans (hA01 _).2
  have h6m : 6 * m ≤ 2 * π * m := mul_le_mul_of_nonneg_right (by linarith) hmpos.le
  refine ⟨m, hmpos, fun ζ hζ hζm => ?_⟩
  set c := ζ / (8 * π) with hc
  have hc0 : 0 < c := by positivity
  have hcπ : 2 * π * c = ζ / 4 := by rw [hc]; field_simp; ring
  have hcm : c < m := lt_of_mul_lt_mul_left (by linarith : 2 * π * c < 2 * π * m) hπ0
  -- points near the ends of the rise and of the fall
  obtain ⟨θ₁, hθ₁, hθ₁v⟩ : ∃ θ₁ ∈ Ioo (-(11 / 32) : ℝ) (-(1 / 4)), A θ₁ = 1 - c :=
    intermediate_value_Ioo (by norm_num) hAc.continuousOn ⟨by linarith, by linarith⟩
  obtain ⟨θ₂, hθ₂, hθ₂v⟩ : ∃ θ₂ ∈ Ioo (1 / 4 : ℝ) (1 / 2), B θ₂ = c :=
    intermediate_value_Ioo (by norm_num) hBc.continuousOn ⟨by linarith, by linarith⟩
  obtain ⟨θ₃, hθ₃, hθ₃v⟩ : ∃ θ₃ ∈ Ioo (1 / 4 : ℝ) (1 / 2), B θ₃ = 1 - c :=
    intermediate_value_Ioo (by norm_num) hBc.continuousOn ⟨by linarith, by linarith⟩
  have h23 : θ₂ < θ₃ := by
    by_contra! hle
    have h := mul_le_mul_of_nonneg_left (hBmono hle) hπ0
    rw [hθ₂v, hθ₃v, mul_sub, mul_one, hcπ] at h
    linarith
  have hdA : ContDiff ℝ ∞ A := contDiff_smoothStep _ _
  have hdB : ContDiff ℝ ∞ B := contDiff_smoothStep _ _
  obtain ⟨θA, hθA, hAmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hθ₁.1.le)
    (hdA.continuous_deriv (by simp)).continuousOn
  obtain ⟨θB, hθB, hBmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h23.le)
    (hdB.continuous_deriv (by simp)).continuousOn
  have hApos : 0 < deriv A θA :=
    deriv_smoothStep_pos (by linarith [hθA.1]) (by linarith [hθA.2, hθ₁.2])
  have hBpos : 0 < deriv B θB :=
    deriv_smoothStep_pos (by linarith [hθB.1, hθ₂.1]) (by linarith [hθB.2, hθ₃.2])
  set e := min (ζ / 4) (min (deriv A θA) (deriv B θB))
  have hez : e ≤ ζ / 4 := min_le_left _ _
  have heA : e ≤ deriv A θA := (min_le_right _ _).trans (min_le_left _ _)
  have heB : e ≤ deriv B θB := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e, lt_min (by positivity) (lt_min hApos hBpos), fun r hr hr0 hr1 => ?_⟩
  have hrb := fun θ => abs_lt.1 (hr0 θ)
  have hr'b := fun θ => abs_lt.1 (hr1 θ)
  have hgrow : ∀ {x d : ℝ}, d ≤ x → 0 < d → d < 2 * π * x := fun {x d} hdx hd =>
    lt_of_lt_of_le (lt_mul_of_one_lt_left hd (by linarith))
      (mul_le_mul_of_nonneg_left hdx hπ0)
  have hFA : ∀ θ, HasDerivAt (fun x => 2 * π * A x + ζ + r x) (2 * π * deriv A θ + deriv r θ) θ :=
    fun θ => ((((hdA.differentiable (by simp)) θ).hasDerivAt.const_mul (2 * π)).add_const ζ).add
      (hr θ).hasDerivAt
  have hFB : ∀ θ, HasDerivAt (fun x => 2 * π * B x - ζ - r x) (2 * π * deriv B θ - deriv r θ) θ :=
    fun θ => ((((hdB.differentiable (by simp)) θ).hasDerivAt.const_mul (2 * π)).sub_const ζ).sub
      (hr θ).hasDerivAt
  have hposA : ∀ θ ∈ Icc (-(11 / 32)) θ₁, 0 < 2 * π * deriv A θ + deriv r θ := fun θ hθ => by
    linarith [(hr'b θ).1, hgrow (heA.trans (isMinOn_iff.1 hAmin θ hθ))
      (lt_min (by positivity : (0 : ℝ) < ζ / 4) (lt_min hApos hBpos))]
  have hposB : ∀ θ ∈ Icc θ₂ θ₃, 0 < 2 * π * deriv B θ - deriv r θ := fun θ hθ => by
    linarith [(hr'b θ).2, hgrow (heB.trans (isMinOn_iff.1 hBmin θ hθ))
      (lt_min (by positivity : (0 : ℝ) < ζ / 4) (lt_min hApos hBpos))]
  have hmulA : ∀ {x y : ℝ}, x ≤ y → 2 * π * x ≤ 2 * π * y := fun h =>
    mul_le_mul_of_nonneg_left h hπ0
  obtain ⟨u, hu, huv, hu1⟩ := exists_unique_level (v := 2 * π) hθ₁.1.le hFA hposA
    (by linarith [hmulA (show A (-(11 / 32)) ≤ 1 - m by linarith), (hrb (-(11 / 32))).2])
    (by rw [hθ₁v, mul_sub, mul_one, hcπ]; linarith [(hrb θ₁).1])
  obtain ⟨v, hv, hvv, hv1⟩ := exists_unique_level (v := 0) h23.le hFB hposB
    (by rw [hθ₂v, hcπ]; linarith [(hrb θ₂).1])
    (by rw [hθ₃v, mul_sub, mul_one, hcπ]; linarith [(hrb θ₃).2])
  have hu' : u ∈ Ioo (-(11 / 32) : ℝ) (-(1 / 4)) := ⟨hu.1, hu.2.trans hθ₁.2⟩
  have hv' : v ∈ Ioo (1 / 4 : ℝ) (1 / 2) := ⟨hθ₂.1.trans hv.1, hv.2.trans hθ₃.2⟩
  have hleft : ∀ {θ}, θ ≤ 1 / 4 → stepTurns θ = A θ := fun h => stepTurns_eq.1 h
  have hright : ∀ {θ}, -(1 / 4) ≤ θ → stepTurns θ = 1 - B θ := fun h => stepTurns_eq.2 h
  have hval : ∀ θ ∈ ({u, v} : Set ℝ),
      2 * π * stepTurns θ + ζ * dipHeight e₀ θ + r θ = 2 * π := by
    rintro θ (rfl | rfl)
    · rw [hleft (by linarith [hu'.2]),
        dipHeight_eq_one he₀ (by linarith [hu'.1]) (by linarith [hu'.2]) (Or.inr hu'.1.le), mul_one]
      exact huv
    · rw [hright (by linarith [hv'.1]), mul_sub, mul_one,
        dipHeight_eq_one he₀ (by linarith [hv'.1]) (by linarith [hv'.2])
          (Or.inr (by linarith [hv'.1])), mul_one]
      linarith [hvv]
  refine ⟨u, hu', v, hv', fun θ hθ => ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨1, ?_⟩⟩, hval, ?_, ?_⟩
  · obtain ⟨hφ0, hφ1⟩ := abs_le.1 (abs_dipHeight_le e₀ θ)
    have hφζ := mul_le_mul_of_nonneg_left hφ1 hζ.le
    have hζφ := mul_le_mul_of_nonneg_left hφ0 hζ.le
    obtain ⟨hs0, hs1⟩ := stepTurns_mem_Icc θ
    have hs0' := hmulA hs0
    have hs1' := hmulA hs1
    have hF : 2 * π * stepTurns θ + ζ * dipHeight e₀ θ + r θ = 2 * π := by
      refine eq_two_pi_of_eq_int_mul hk ?_ (by linarith [(hrb θ).2])
      by_cases hdip : θ ≤ -(13 / 32) ∨ -(11 / 32) ≤ θ
      · rw [dipHeight_eq_one he₀ hθ.1 hθ.2 hdip, mul_one]
        linarith [(hrb θ).1]
      · push Not at hdip
        rw [hleft (by linarith [hdip.2])]
        linarith [(hrb θ).1, hmulA (hmA.trans (hAmono hdip.1.le))]
    rcases lt_or_ge θ (-(11 / 32)) with h2 | h2
    · rw [hleft (by linarith)] at hF
      linarith [(hrb θ).2, hmulA (show A θ ≤ 1 - m by linarith [hAmono h2.le])]
    rw [dipHeight_eq_one he₀ hθ.1 hθ.2 (Or.inr h2), mul_one] at hF
    rcases lt_or_ge θ (1 / 4) with h3 | h3
    · rw [hleft h3.le] at hF
      rcases le_or_gt θ θ₁ with h4 | h4
      · exact Or.inl (hu1 θ ⟨h2, h4⟩ hF)
      · have h := hmulA (hθ₁v ▸ hAmono h4.le : 1 - c ≤ A θ)
        rw [mul_sub, mul_one, hcπ] at h
        linarith [(hrb θ).1]
    rw [hright (by linarith), mul_sub, mul_one] at hF
    rcases le_or_gt θ θ₂ with h4 | h4
    · have h := hmulA (hθ₂v ▸ hBmono h4 : B θ ≤ c)
      rw [hcπ] at h
      linarith [(hrb θ).1]
    rcases le_or_gt θ θ₃ with h5 | h5
    · exact Or.inr (hv1 θ ⟨h4.le, h5⟩ (by linarith))
    · have h := hmulA (hθ₃v ▸ hBmono h5.le : 1 - c ≤ B θ)
      rw [mul_sub, mul_one, hcπ] at h
      linarith [(hrb θ).2]
  · rw [Int.cast_one, one_mul]
    exact hval θ (by simpa using h)
  · have he' : deriv stepTurns u = deriv A u := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Iio_mem_nhds (show u < 1 / 4 by linarith [hu'.2])] with x hx
      exact hleft (le_of_lt hx)
    rw [he']
    exact hposA u (Ioo_subset_Icc_self hu)
  · have he' : deriv stepTurns v = -deriv B v := by
      rw [Filter.EventuallyEq.deriv_eq (show stepTurns =ᶠ[nhds v] fun x => 1 - B x from ?_),
        deriv_const_sub]
      filter_upwards [Ioi_mem_nhds (show -(1 / 4) < v by linarith [hv'.1])] with x hx
      exact hright (le_of_lt hx)
    rw [he']
    linarith [hposB v (Ioo_subset_Icc_self hv)]

end FloerAnalysis.Surgery
