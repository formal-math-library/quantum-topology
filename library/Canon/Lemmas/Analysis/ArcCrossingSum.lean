/-
The sum of the crossing signs of two arcs in a round disc.
-/
import Canon.Lemmas.Analysis.LogIntegral
import Canon.Lemmas.Analysis.ComplexCurveLocal
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Real.Sign

/-!
# Crossings of two arcs in a round disc

Let two continuously differentiable arcs `α [a, b]` and `β [a', b']` lie in a closed round disc of
the complex plane, with their end points on the boundary circle, and let them meet in finitely many
points, transversally and away from their ends.  The sum of the signs of these crossings is
determined by the four end points: it does not change when the arcs are moved inside the disc with
their ends fixed.  In particular two such arcs that can be pulled apart inside the disc cross with
signs that add up to zero, and two arcs that meet once keep the sign of their crossing.

## Main results

* `ComplexCurve.exists_tendsto_integral_of_cross_ne_zero`: the integral of `dw / (w - q)` along an
  arc jumps by `± 2πi` when the point `q` crosses the arc transversally.
* `ComplexCurve.two_pi_mul_I_mul_sum_sign_cross`: `2πi` times the sum of the crossing signs of two
  arcs in a disc is a difference of two values of `ComplexCurve.endValue`, a function of the end
  points of the arcs and of the centre of the disc.

## Proof

For a point `q` off the arc `β` let `I q` be the integral of `dw / (w - q)` along `β`; its
exponential is the quotient of the end points of `β` seen from `q`.  Since the disc is convex, the
end points of `β` are seen from the points of the disc in directions confined to a half plane, so
this quotient has a continuous logarithm `L` along `α`, and `I (α s) - L s` is locally constant off
the crossing parameters.  At a crossing it jumps by `2πi` times the sign of the crossing, and at
the two ends of `α`, which lie on the circle, it is given by principal logarithms of differences of
end points.  The Jordan curve theorem is not used.
-/

open Set Filter MeasureTheory intervalIntegral

open scoped Topology

namespace ComplexCurve

/-- A continuous complex function on a preconnected set whose exponential is constant is
constant. -/
theorem eq_of_exp_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {J : Set X}
    (hJ : IsPreconnected J) {f : X → ℂ} (hf : ContinuousOn f J) {κ : ℂ}
    (hexp : ∀ x ∈ J, Complex.exp (f x) = κ) {x y : X} (hx : x ∈ J) (hy : y ∈ J) : f x = f y := by
  have hint : ∀ z ∈ J, ∃ n : ℤ, ((f z - f x).im / (2 * Real.pi) : ℝ) = n ∧
      f z - f x = n * (2 * Real.pi * Complex.I) := by
    intro z hz
    have h1 : Complex.exp (f z - f x) = 1 := by
      rw [Complex.exp_sub, hexp z hz, hexp x hx]
      exact div_self (by rw [← hexp x hx]; exact Complex.exp_ne_zero _)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    refine ⟨n, ?_, hn⟩
    rw [hn]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have : ((n : ℂ) * (2 * Real.pi * Complex.I)).im = n * (2 * Real.pi) := by
      simp
    rw [this]
    field_simp
  have hg : ContinuousOn (fun z => (f z - f x).im / (2 * Real.pi)) J :=
    (Complex.continuous_im.comp_continuousOn (hf.sub continuousOn_const)).div_const _
  obtain ⟨n, hn, hn'⟩ := hint y hy
  have hgx : (fun z => (f z - f x).im / (2 * Real.pi)) x = 0 := by simp
  by_cases h0 : n = 0
  · rw [h0, Int.cast_zero, zero_mul, sub_eq_zero] at hn'
    exact hn'.symm
  exfalso
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · -- the value `-1/2` is taken
    have hmem : (-(1 / 2) : ℝ) ∈ Icc ((fun z => (f z - f x).im / (2 * Real.pi)) y)
        ((fun z => (f z - f x).im / (2 * Real.pi)) x) := by
      rw [hgx]
      simp only
      rw [hn]
      have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      constructor <;> linarith
    obtain ⟨z, hz, hzv⟩ := hJ.intermediate_value hy hx hg hmem
    obtain ⟨m, hm, -⟩ := hint z hz
    simp only at hzv
    rw [hm] at hzv
    have h2 : (2 * m : ℝ) = -1 := by linarith
    have h3 : (2 * m : ℤ) = -1 := by exact_mod_cast h2
    omega
  · have hmem : ((1 / 2) : ℝ) ∈ Icc ((fun z => (f z - f x).im / (2 * Real.pi)) x)
        ((fun z => (f z - f x).im / (2 * Real.pi)) y) := by
      rw [hgx]
      simp only
      rw [hn]
      have : (1 : ℝ) ≤ n := by exact_mod_cast Int.add_one_le_of_lt hpos
      constructor <;> linarith
    obtain ⟨z, hz, hzv⟩ := hJ.intermediate_value hx hy hg hmem
    obtain ⟨m, hm, -⟩ := hint z hz
    simp only at hzv
    rw [hm] at hzv
    have h2 : (2 * m : ℝ) = 1 := by linarith
    have h3 : (2 * m : ℤ) = 1 := by exact_mod_cast h2
    omega

/-- **Two curves near a transversal crossing.** Let the curves `α` and `β` pass through the same
point at the parameters `s₀` and `t₀`, with transversal velocities `w` and `v` there.  Then for
small `h ≠ 0` and small `τ` the point `β (t₀ + τ)` does not lie on the ray issued from
`α (s₀ + h)` in the direction `h w` (the direction in which `α` leaves the crossing), and for small
`τ ≠ 0` the chord from the crossing to `β (t₀ + τ)` lies on the side of the line through `w` to
which `τ v` points. -/
theorem exists_forall_ne_ray {α β : ℝ → ℂ} {v w : ℂ} {s₀ t₀ : ℝ} (hα : HasDerivAt α w s₀)
    (hβ : HasDerivAt β v t₀) (h0 : α s₀ = β t₀) (hvw : cross v w ≠ 0) :
    ∃ η > 0, (∀ h τ : ℝ, |h| < η → |τ| < η → h ≠ 0 → ∀ l : ℝ, 0 ≤ l →
        β (t₀ + τ) - α (s₀ + h) ≠ ((l * h : ℝ) : ℂ) * w) ∧
      ∀ τ : ℝ, |τ| < η → τ ≠ 0 → 0 < τ * cross w v * cross w (β (t₀ + τ) - β t₀) := by
  set Δ : ℝ := |cross v w| with hΔ
  have hΔpos : 0 < Δ := abs_pos.2 hvw
  have hv : v ≠ 0 := by
    rintro rfl
    exact hvw (cross_zero_left w)
  have hsum : 0 < ‖v‖ + ‖w‖ := add_pos_of_pos_of_nonneg (norm_pos_iff.2 hv) (norm_nonneg w)
  set ω : ℝ := Δ / (4 * (‖v‖ + ‖w‖)) with hω
  have hωpos : 0 < ω := div_pos hΔpos (by positivity)
  have hωsum : ω * (‖v‖ + ‖w‖) = Δ / 4 := by
    rw [hω]
    field_simp
  have hωv : ω * ‖v‖ ≤ Δ / 4 := by
    rw [← hωsum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg w)) hωpos.le
  have hωw : ω * ‖w‖ ≤ Δ / 4 := by
    rw [← hωsum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg v)) hωpos.le
  have hΔ' : |cross w v| = Δ := by rw [cross_swap, abs_neg]
  obtain ⟨η₁, hη₁, hα'⟩ := exists_norm_sub_le hα hωpos
  obtain ⟨η₂, hη₂, hβ'⟩ := exists_norm_sub_le hβ hωpos
  -- the error of `β` against its tangent line, seen from `w` and from `v`
  have hβw : ∀ τ : ℝ, |τ| < η₂ →
      |cross w (β (t₀ + τ) - β t₀ - τ * v)| ≤ Δ / 4 * |τ| := by
    intro τ hτ
    calc |cross w (β (t₀ + τ) - β t₀ - τ * v)| ≤ ‖w‖ * ‖β (t₀ + τ) - β t₀ - τ * v‖ :=
          abs_cross_le _ _
      _ ≤ ‖w‖ * (ω * |τ|) := mul_le_mul_of_nonneg_left (hβ' τ hτ) (norm_nonneg w)
      _ = ω * ‖w‖ * |τ| := by ring
      _ ≤ Δ / 4 * |τ| := mul_le_mul_of_nonneg_right hωw (abs_nonneg τ)
  have hβv : ∀ τ : ℝ, |τ| < η₂ →
      |cross v (β (t₀ + τ) - β t₀ - τ * v)| ≤ Δ / 4 * |τ| := by
    intro τ hτ
    calc |cross v (β (t₀ + τ) - β t₀ - τ * v)| ≤ ‖v‖ * ‖β (t₀ + τ) - β t₀ - τ * v‖ :=
          abs_cross_le _ _
      _ ≤ ‖v‖ * (ω * |τ|) := mul_le_mul_of_nonneg_left (hβ' τ hτ) (norm_nonneg v)
      _ = ω * ‖v‖ * |τ| := by ring
      _ ≤ Δ / 4 * |τ| := mul_le_mul_of_nonneg_right hωv (abs_nonneg τ)
  have hαw : ∀ h : ℝ, |h| < η₁ →
      |cross w (α (s₀ + h) - α s₀ - h * w)| ≤ Δ / 4 * |h| := by
    intro h hh
    calc |cross w (α (s₀ + h) - α s₀ - h * w)| ≤ ‖w‖ * ‖α (s₀ + h) - α s₀ - h * w‖ :=
          abs_cross_le _ _
      _ ≤ ‖w‖ * (ω * |h|) := mul_le_mul_of_nonneg_left (hα' h hh) (norm_nonneg w)
      _ = ω * ‖w‖ * |h| := by ring
      _ ≤ Δ / 4 * |h| := mul_le_mul_of_nonneg_right hωw (abs_nonneg h)
  have hαv : ∀ h : ℝ, |h| < η₁ →
      |cross v (α (s₀ + h) - α s₀ - h * w)| ≤ Δ / 4 * |h| := by
    intro h hh
    calc |cross v (α (s₀ + h) - α s₀ - h * w)| ≤ ‖v‖ * ‖α (s₀ + h) - α s₀ - h * w‖ :=
          abs_cross_le _ _
      _ ≤ ‖v‖ * (ω * |h|) := mul_le_mul_of_nonneg_left (hα' h hh) (norm_nonneg v)
      _ = ω * ‖v‖ * |h| := by ring
      _ ≤ Δ / 4 * |h| := mul_le_mul_of_nonneg_right hωv (abs_nonneg h)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_, ?_⟩
  · intro h τ hh hτ hh0 l hl heq
    have hh1 : |h| < η₁ := hh.trans_le (min_le_left _ _)
    have hτ2 : |τ| < η₂ := hτ.trans_le (min_le_right _ _)
    set e₁ : ℂ := α (s₀ + h) - α s₀ - h * w with he₁
    set e₂ : ℂ := β (t₀ + τ) - β t₀ - τ * v with he₂
    -- the relation between the two tangent lines
    have hrel : (τ : ℂ) * v + e₂ = (((1 + l) * h : ℝ) : ℂ) * w + e₁ := by
      have h1 : β (t₀ + τ) = α (s₀ + h) + ((l * h : ℝ) : ℂ) * w := by
        rw [← heq]; ring
      rw [he₂, he₁, h1, h0]
      push_cast
      ring
    -- seen from `w`
    have hw1 : τ * cross w v + cross w e₂ = cross w e₁ := by
      have := congrArg (cross w) hrel
      rwa [cross_add_right, cross_add_right, cross_real_mul_right, cross_real_mul_right,
        cross_self, mul_zero, zero_add] at this
    -- seen from `v`
    have hv1 : cross v e₂ = (1 + l) * h * cross v w + cross v e₁ := by
      have := congrArg (cross v) hrel
      rwa [cross_add_right, cross_add_right, cross_real_mul_right, cross_real_mul_right,
        cross_self, mul_zero, zero_add] at this
    have hτh : |τ| ≤ |h| := by
      have h1 : |τ| * Δ = |cross w e₁ - cross w e₂| := by
        rw [← hΔ', ← abs_mul]
        congr 1
        linarith
      have h2 : |cross w e₁ - cross w e₂| ≤ Δ / 4 * |h| + Δ / 4 * |τ| :=
        (abs_sub _ _).trans (add_le_add (hαw h hh1) (hβw τ hτ2))
      nlinarith [abs_nonneg τ, abs_nonneg h]
    have h3 : (1 + l) * |h| * Δ = |cross v e₂ - cross v e₁| := by
      have : cross v e₂ - cross v e₁ = (1 + l) * h * cross v w := by linarith
      rw [this, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + l)]
    have h4 : |cross v e₂ - cross v e₁| ≤ Δ / 4 * |τ| + Δ / 4 * |h| :=
      (abs_sub _ _).trans (add_le_add (hβv τ hτ2) (hαv h hh1))
    have hhpos : 0 < |h| := abs_pos.2 hh0
    nlinarith [mul_nonneg hl hhpos.le, mul_pos hhpos hΔpos]
  · intro τ hτ hτ0
    have hτ2 : |τ| < η₂ := hτ.trans_le (min_le_right _ _)
    set e₂ : ℂ := β (t₀ + τ) - β t₀ - τ * v with he₂
    have h1 : cross w (β (t₀ + τ) - β t₀) = τ * cross w v + cross w e₂ := by
      have : β (t₀ + τ) - β t₀ = (τ : ℂ) * v + e₂ := by rw [he₂]; ring
      rw [this, cross_add_right, cross_real_mul_right]
    have h2 := hβw τ hτ2
    rw [h1]
    have hτpos : 0 < |τ| := abs_pos.2 hτ0
    have h5 : (τ * cross w v) ^ 2 = |τ| ^ 2 * Δ ^ 2 := by
      rw [← hΔ', ← mul_pow, ← abs_mul, sq_abs]
    have h6 : |τ * cross w v * cross w e₂| ≤ |τ| * Δ * (Δ / 4 * |τ|) := by
      rw [abs_mul, abs_mul, hΔ']
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h7 := (abs_le.1 h6).1
    nlinarith [mul_pos hτpos hΔpos, mul_pos (mul_pos hτpos hΔpos) (mul_pos hτpos hΔpos)]


/-- Near a transversal crossing of the curves `α` and `β` (parameters `s₀`, `t₀`, velocities `w`,
`v`), seen from the point `α (s₀ + h)`, `h ≠ 0` small, a short piece of `β` about `t₀` stays in a
slit plane: multiplied by `-ε * conj w`, where `ε = ±1` is the sign of `h`, the differences
`β (t₀ + τ) - α (s₀ + h)` avoid the closed negative real half-line. -/
theorem exists_forall_mem_slitPlane {α β : ℝ → ℂ} {v w : ℂ} {s₀ t₀ : ℝ} (hα : HasDerivAt α w s₀)
    (hβ : HasDerivAt β v t₀) (h0 : α s₀ = β t₀) (hvw : cross v w ≠ 0) :
    ∃ η > 0, (∀ h τ ε : ℝ, |h| < η → |τ| < η → ε = 1 ∨ ε = -1 → 0 < ε * h →
        -(ε : ℂ) * starRingEnd ℂ w * (β (t₀ + τ) - α (s₀ + h)) ∈ Complex.slitPlane) ∧
      ∀ τ : ℝ, |τ| < η → τ ≠ 0 → 0 < τ * cross w v * cross w (β (t₀ + τ) - β t₀) := by
  obtain ⟨η, hη, hray, hchord⟩ := exists_forall_ne_ray hα hβ h0 hvw
  have hw : w ≠ 0 := by
    rintro rfl
    exact hvw (cross_zero_right v)
  have hnw : 0 < Complex.normSq w := Complex.normSq_pos.2 hw
  refine ⟨η, hη, fun h τ ε hh hτ hε hεh => ?_, hchord⟩
  by_contra hslit
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hslit
  obtain ⟨hre, him⟩ := hslit
  set z : ℂ := β (t₀ + τ) - α (s₀ + h) with hz
  set x : ℂ := -(ε : ℂ) * starRingEnd ℂ w * z with hx
  have hh0 : h ≠ 0 := by
    rintro rfl
    simp at hεh
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- `x` is a real number `≤ 0`
  obtain ⟨xr, hxr, hxr0⟩ : ∃ xr : ℝ, x = (xr : ℂ) ∧ xr ≤ 0 :=
    ⟨x.re, Complex.ext (by simp) (by simp [him]), hre⟩
  -- hence `z` is a nonnegative multiple of `h w`
  have hzw : z = ((-xr / (Complex.normSq w * (ε * h)) * h : ℝ) : ℂ) * w := by
    have h2 : (ε : ℂ) * ε = 1 := by exact_mod_cast hε2
    have h1 : (ε : ℂ) * w * x = -(Complex.normSq w : ℂ) * z := by
      have h3 : w * starRingEnd ℂ w = (Complex.normSq w : ℂ) := Complex.mul_conj w
      calc (ε : ℂ) * w * x = -((ε : ℂ) * ε) * (w * starRingEnd ℂ w) * z := by rw [hx]; ring
        _ = -(Complex.normSq w : ℂ) * z := by rw [h2, h3]; ring
    have h4 : (Complex.normSq w : ℂ) ≠ 0 := by exact_mod_cast hnw.ne'
    have h5 : z = -((ε : ℂ) * w * x) / (Complex.normSq w : ℂ) := by
      rw [h1]; field_simp
    rw [h5, hxr]
    have hεne : (ε : ℂ) ≠ 0 := by
      rcases hε with rfl | rfl <;> norm_num
    have hhne : (h : ℂ) ≠ 0 := by exact_mod_cast hh0
    push_cast
    field_simp
    linear_combination (-(xr : ℂ)) * h2
  refine hray h τ hh hτ hh0 (-xr / (Complex.normSq w * (ε * h)))
    (div_nonneg (by linarith) (mul_pos hnw hεh).le) ?_
  rw [← hz]
  exact hzw

/-- **The jump of the integral of `dw / (w - q)` along an arc when `q` crosses the arc.** Let the
curve `α` cross the arc `β [a', b']` transversally at an inner point `β t₀ = α s₀` that the arc
passes only once.  Then the integral `∫ t in a'..b', β' t / (β t - α s)` has limits as `s` tends to
`s₀` from the right and from the left, and the limit from the right exceeds the limit from the left
by `2πi` if `α` crosses `β` from the right to the left, and by `-2πi` if it crosses from the left
to the right. -/
theorem exists_tendsto_integral_of_cross_ne_zero {α β β' : ℝ → ℂ} {w : ℂ} {a' b' s₀ t₀ : ℝ}
    (hα : HasDerivAt α w s₀) (hβ : ∀ t, HasDerivAt β (β' t) t) (hβ' : Continuous β')
    (ht₀ : t₀ ∈ Ioo a' b') (h0 : α s₀ = β t₀) (hsimple : ∀ t ∈ Icc a' b', β t = β t₀ → t = t₀)
    (hvw : cross (β' t₀) w ≠ 0) :
    ∃ l₁ l₂ : ℂ,
      Tendsto (fun s => ∫ t in a'..b', β' t / (β t - α s)) (𝓝[>] s₀) (𝓝 l₁) ∧
      Tendsto (fun s => ∫ t in a'..b', β' t / (β t - α s)) (𝓝[<] s₀) (𝓝 l₂) ∧
      l₁ - l₂ = 2 * Real.pi * Complex.I * Real.sign (cross (β' t₀) w) := by
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun t => (hβ t).continuousAt
  obtain ⟨η, hη, hslit, hchord⟩ := exists_forall_mem_slitPlane hα (hβ t₀) h0 hvw
  -- a short piece of `β` about `t₀`
  obtain ⟨δ, hδ, hδη, hδa, hδb⟩ : ∃ δ > 0, δ < η ∧ a' < t₀ - δ ∧ t₀ + δ < b' := by
    have h1 : 0 < t₀ - a' := sub_pos.2 ht₀.1
    have h2 : 0 < b' - t₀ := sub_pos.2 ht₀.2
    refine ⟨min (η / 2) (min (t₀ - a') (b' - t₀) / 2), by positivity, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by linarith)
    · have := (min_le_right (η / 2) (min (t₀ - a') (b' - t₀) / 2)).trans
        (div_le_div_of_nonneg_right (min_le_left (t₀ - a') (b' - t₀)) (by norm_num : (0:ℝ) ≤ 2))
      linarith
    · have := (min_le_right (η / 2) (min (t₀ - a') (b' - t₀) / 2)).trans
        (div_le_div_of_nonneg_right (min_le_right (t₀ - a') (b' - t₀)) (by norm_num : (0:ℝ) ≤ 2))
      linarith
  set p : ℂ := β t₀ with hp
  -- the part of the integral far from `t₀` is continuous at the crossing
  have hp1 : p ∉ β '' uIcc a' (t₀ - δ) := by
    rintro ⟨t, ht, hpt⟩
    rw [uIcc_of_le hδa.le] at ht
    have := hsimple t ⟨ht.1, by linarith [ht.2]⟩ hpt
    linarith [ht.2]
  have hp2 : p ∉ β '' uIcc (t₀ + δ) b' := by
    rintro ⟨t, ht, hpt⟩
    rw [uIcc_of_le hδb.le] at ht
    have := hsimple t ⟨by linarith [ht.1], ht.2⟩ hpt
    linarith [ht.1]
  have hcl1 : IsClosed (β '' uIcc a' (t₀ - δ)) := (isCompact_uIcc.image hβc).isClosed
  have hcl2 : IsClosed (β '' uIcc (t₀ + δ) b') := (isCompact_uIcc.image hβc).isClosed
  set F : ℂ → ℂ := fun x =>
    (∫ t in a'..(t₀ - δ), β' t / (β t - x)) + ∫ t in (t₀ + δ)..b', β' t / (β t - x) with hFdef
  have hF : ContinuousAt F p :=
    ((LogIntegral.continuousOn_integral hβc hβ' a' (t₀ - δ)).continuousAt
      (hcl1.isOpen_compl.mem_nhds hp1)).add
    ((LogIntegral.continuousOn_integral hβc hβ' (t₀ + δ) b').continuousAt
      (hcl2.isOpen_compl.mem_nhds hp2))
  have hαp : Tendsto α (𝓝 s₀) (𝓝 p) := by
    rw [← h0]
    exact hα.continuousAt
  have hfar : ∀ᶠ s in 𝓝 s₀, α s ∉ β '' uIcc a' (t₀ - δ) ∧ α s ∉ β '' uIcc (t₀ + δ) b' :=
    (hαp.eventually (hcl1.isOpen_compl.mem_nhds hp1)).and
      (hαp.eventually (hcl2.isOpen_compl.mem_nhds hp2))
  have hnear : ∀ᶠ s in 𝓝 s₀, |s - s₀| < η := by
    filter_upwards [Metric.ball_mem_nhds s₀ hη] with s hs
    rwa [Metric.mem_ball, Real.dist_eq] at hs
  -- the value of the integral at a point `α s` near the crossing, on the side `ε`
  have hval : ∀ s ε : ℝ, |s - s₀| < η → α s ∉ β '' uIcc a' (t₀ - δ) →
      α s ∉ β '' uIcc (t₀ + δ) b' → ε = 1 ∨ ε = -1 → 0 < ε * (s - s₀) →
      ∫ t in a'..b', β' t / (β t - α s) = F (α s) +
        (Complex.log (-(ε : ℂ) * starRingEnd ℂ w * (β (t₀ + δ) - α s)) -
          Complex.log (-(ε : ℂ) * starRingEnd ℂ w * (β (t₀ - δ) - α s))) := by
    intro s ε hs hs1 hs2 hε hεs
    have hmid : ∀ t ∈ uIcc (t₀ - δ) (t₀ + δ),
        -(ε : ℂ) * starRingEnd ℂ w * (β t - α s) ∈ Complex.slitPlane := by
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      have h1 := hslit (s - s₀) (t - t₀) ε hs
        (by rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) hε hεs
      rwa [add_sub_cancel, add_sub_cancel] at h1
    have hne1 : ∀ t ∈ uIcc a' (t₀ - δ), β t ≠ α s := fun t ht h => hs1 ⟨t, ht, h⟩
    have hne2 : ∀ t ∈ uIcc (t₀ - δ) (t₀ + δ), β t ≠ α s := by
      intro t ht h
      have := hmid t ht
      rw [h, sub_self, mul_zero] at this
      exact Complex.slitPlane_ne_zero this rfl
    have hne3 : ∀ t ∈ uIcc (t₀ + δ) b', β t ≠ α s := fun t ht h => hs2 ⟨t, ht, h⟩
    have hi1 := LogIntegral.intervalIntegrable_integrand hβc hβ' hne1
    have hi2 := LogIntegral.intervalIntegrable_integrand hβc hβ' hne2
    have hi3 := LogIntegral.intervalIntegrable_integrand hβc hβ' hne3
    rw [← integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← integral_add_adjacent_intervals hi1 hi2,
      LogIntegral.integral_eq_log_sub_log hβ hβ' hmid, hFdef]
    ring
  -- the limits on the two sides
  have hlim : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → Tendsto (fun s => F (α s) +
        (Complex.log (-(ε : ℂ) * starRingEnd ℂ w * (β (t₀ + δ) - α s)) -
          Complex.log (-(ε : ℂ) * starRingEnd ℂ w * (β (t₀ - δ) - α s)))) (𝓝 s₀)
      (𝓝 (F p + (Complex.log (-(ε : ℂ) * starRingEnd ℂ w * (β (t₀ + δ) - p)) -
          Complex.log (-(ε : ℂ) * starRingEnd ℂ w * (β (t₀ - δ) - p))))) := by
    intro ε hε
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hmem : ∀ τ : ℝ, |τ| < η → τ ≠ 0 →
        -(ε : ℂ) * starRingEnd ℂ w * (β (t₀ + τ) - p) ∈ Complex.slitPlane := by
      intro τ hτ hτ0
      rw [Complex.mem_slitPlane_iff]
      right
      have h1 : (-(ε : ℂ) * starRingEnd ℂ w * (β (t₀ + τ) - p)).im =
          -ε * cross w (β (t₀ + τ) - p) := by
        rw [cross_eq_im, mul_assoc, neg_mul, Complex.neg_im, Complex.im_ofReal_mul, neg_mul]
      rw [h1]
      have h2 := hchord τ hτ hτ0
      have h3 : cross w (β (t₀ + τ) - β t₀) ≠ 0 := by
        rintro h4
        rw [h4, mul_zero] at h2
        exact lt_irrefl _ h2
      exact mul_ne_zero (neg_ne_zero.2 hε0) h3
    have hlog : ∀ τ : ℝ, |τ| < η → τ ≠ 0 → Tendsto
        (fun s => Complex.log (-(ε : ℂ) * starRingEnd ℂ w * (β (t₀ + τ) - α s))) (𝓝 s₀)
        (𝓝 (Complex.log (-(ε : ℂ) * starRingEnd ℂ w * (β (t₀ + τ) - p)))) := fun τ hτ hτ0 =>
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hαp)).clog (hmem τ hτ hτ0)
    have h1 := hlog δ (by rwa [abs_of_pos hδ]) hδ.ne'
    have h2 := hlog (-δ) (by rwa [abs_neg, abs_of_pos hδ]) (neg_ne_zero.2 hδ.ne')
    rw [← sub_eq_add_neg] at h2
    exact (hF.tendsto.comp hαp).add (h1.sub h2)
  refine ⟨F p + (Complex.log (-((1 : ℝ) : ℂ) * starRingEnd ℂ w * (β (t₀ + δ) - p)) -
      Complex.log (-((1 : ℝ) : ℂ) * starRingEnd ℂ w * (β (t₀ - δ) - p))),
    F p + (Complex.log (-((-1 : ℝ) : ℂ) * starRingEnd ℂ w * (β (t₀ + δ) - p)) -
      Complex.log (-((-1 : ℝ) : ℂ) * starRingEnd ℂ w * (β (t₀ - δ) - p))), ?_, ?_, ?_⟩
  · refine ((hlim 1 (Or.inl rfl)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hfar.and hnear), self_mem_nhdsWithin] with s hs hs'
    exact (hval s 1 hs.2 hs.1.1 hs.1.2 (Or.inl rfl) (by simpa using hs')).symm
  · refine ((hlim (-1) (Or.inr rfl)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hfar.and hnear), self_mem_nhdsWithin] with s hs hs'
    exact (hval s (-1) hs.2 hs.1.1 hs.1.2 (Or.inr rfl) (by simpa using hs')).symm
  · -- the difference of the two limits
    have hlogneg : ∀ x : ℂ, x.im < 0 → Complex.log (-x) = Complex.log x + Real.pi * Complex.I := by
      intro x hx
      apply Complex.ext
      · simp [Complex.log_re]
      · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hx]
    have hlogpos : ∀ x : ℂ, 0 < x.im → Complex.log (-x) = Complex.log x - Real.pi * Complex.I := by
      intro x hx
      apply Complex.ext
      · simp [Complex.log_re]
      · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hx]
    set x₁ : ℂ := starRingEnd ℂ w * (β (t₀ + δ) - p) with hx₁
    set x₂ : ℂ := starRingEnd ℂ w * (β (t₀ - δ) - p) with hx₂
    have him₁ : x₁.im = cross w (β (t₀ + δ) - β t₀) := by rw [hx₁, cross_eq_im]
    have him₂ : x₂.im = cross w (β (t₀ + -δ) - β t₀) := by
      rw [hx₂, cross_eq_im, ← sub_eq_add_neg]
    have hc₁ := hchord δ (by rwa [abs_of_pos hδ]) hδ.ne'
    have hc₂ := hchord (-δ) (by rwa [abs_neg, abs_of_pos hδ]) (neg_ne_zero.2 hδ.ne')
    rw [← him₁] at hc₁
    rw [← him₂] at hc₂
    have hsw : cross w (β' t₀) = -cross (β' t₀) w := cross_swap _ _
    rw [hsw] at hc₁ hc₂
    have e1 : -((1 : ℝ) : ℂ) * starRingEnd ℂ w * (β (t₀ + δ) - p) = -x₁ := by
      rw [hx₁]; push_cast; ring
    have e2 : -((1 : ℝ) : ℂ) * starRingEnd ℂ w * (β (t₀ - δ) - p) = -x₂ := by
      rw [hx₂]; push_cast; ring
    have e3 : -((-1 : ℝ) : ℂ) * starRingEnd ℂ w * (β (t₀ + δ) - p) = x₁ := by
      rw [hx₁]; push_cast; ring
    have e4 : -((-1 : ℝ) : ℂ) * starRingEnd ℂ w * (β (t₀ - δ) - p) = x₂ := by
      rw [hx₂]; push_cast; ring
    rw [e1, e2, e3, e4]
    rcases lt_or_gt_of_ne hvw with hneg | hpos
    · -- `α` crosses from the left to the right
      have h1 : 0 < x₁.im :=
        (pos_iff_pos_of_mul_pos hc₁).1 (mul_pos hδ (neg_pos.2 hneg))
      have h2 : x₂.im < 0 :=
        (neg_iff_neg_of_mul_pos hc₂).1 (by nlinarith)
      rw [hlogpos x₁ h1, hlogneg x₂ h2, Real.sign_of_neg hneg]
      push_cast
      ring
    · have h1 : x₁.im < 0 :=
        (neg_iff_neg_of_mul_pos hc₁).1 (by nlinarith)
      have h2 : 0 < x₂.im :=
        (pos_iff_pos_of_mul_pos hc₂).1 (by nlinarith)
      rw [hlogneg x₁ h1, hlogpos x₂ h2, Real.sign_of_pos hpos]
      push_cast
      ring

/-- Seen from a point `A` of a circle, every other point of the closed disc lies in the open half
plane on the side of the centre `c`: the quotient `(x - A) / (c - A)` has positive real part. -/
theorem re_div_pos_of_norm_sub_le {c A x : ℂ} {r : ℝ} (hA : ‖A - c‖ = r) (hx : ‖x - c‖ ≤ r)
    (hne : x ≠ A) : 0 < ((x - A) / (c - A)).re := by
  have hd : A - c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hA
    rw [← hA, norm_le_zero_iff, sub_eq_zero] at hx
    rw [sub_eq_zero] at h
    exact hne (hx.trans h.symm)
  set u : ℂ := (x - c) / (A - c) with hu
  have hu1 : u ≠ 1 := by
    intro h
    rw [hu, div_eq_one_iff_eq hd] at h
    exact hne (sub_left_injective h)
  have hunorm : ‖u‖ ≤ 1 := by
    rw [hu, norm_div, hA]
    have hr : 0 < r := by rw [← hA]; exact norm_pos_iff.2 hd
    exact (div_le_one hr).2 hx
  have hre : u.re < 1 := by
    by_contra hge
    rw [not_lt] at hge
    have h2 : u.re = 1 := le_antisymm ((Complex.re_le_norm u).trans hunorm) hge
    have h3 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h4 : u.im = 0 := by
      have : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      nlinarith [sq_nonneg u.im]
    exact hu1 (Complex.ext (by simp [h2]) (by simp [h4]))
  have heq : (x - A) / (c - A) = 1 - u := by
    have hd' : c - A ≠ 0 := by
      intro h
      exact hd (by rw [← neg_sub, h, neg_zero])
    rw [hu]
    field_simp
    ring
  rw [heq, Complex.sub_re, Complex.one_re]
  linarith

/-- The value, at an end point `A` of the first arc on the boundary circle of a disc with centre
`c`, of the function whose jumps count the crossings of two arcs in the disc
(`ComplexCurve.two_pi_mul_I_mul_sum_sign_cross`); `B₁` and `B₂` are the end points of the second
arc.  It is a combination of principal logarithms of the differences of the end points, each
turned so that the direction towards the centre becomes the positive real axis. -/
noncomputable def endValue (c A B₁ B₂ : ℂ) : ℂ :=
  Complex.log ((c - A)⁻¹ * (B₂ - A)) - Complex.log ((c - A)⁻¹ * (B₁ - A)) -
    (Complex.log ((c - B₂)⁻¹ * (A - B₂)) - Complex.log ((c - B₁)⁻¹ * (A - B₁)))

/-- **The sum of the crossing signs of two arcs in a disc depends only on their end points.** Let
`α [a, b]` and `β [a', b']` be two arcs in a closed round disc with their end points on the
boundary circle, the second one without double points, which meet in finitely many points, all at
inner parameters of both arcs and transversally.  Then `2πi` times the sum of the signs of the
crossings (`+1` where `α` crosses `β` from the right to the left) is the difference of the values
of `ComplexCurve.endValue` at the two end points of `α`. -/
theorem two_pi_mul_I_mul_sum_sign_cross {α α' β β' : ℝ → ℂ} {a b a' b' : ℝ} {c : ℂ} {r : ℝ}
    {S : Finset (ℝ × ℝ)} (hα : ∀ s, HasDerivAt α (α' s) s) (hβ : ∀ t, HasDerivAt β (β' t) t)
    (hβ' : Continuous β') (hab : a ≤ b) (hab' : a' ≤ b')
    (hαr : ∀ s ∈ Icc a b, ‖α s - c‖ ≤ r) (hβr : ∀ t ∈ Icc a' b', ‖β t - c‖ ≤ r)
    (hαa : ‖α a - c‖ = r) (hαb : ‖α b - c‖ = r) (hβa : ‖β a' - c‖ = r) (hβb : ‖β b' - c‖ = r)
    (hinj : InjOn β (Icc a' b'))
    (hS : ∀ s ∈ Icc a b, ∀ t ∈ Icc a' b', α s = β t → (s, t) ∈ S)
    (hS' : ∀ p ∈ S, p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a' b' ∧ α p.1 = β p.2 ∧
      cross (β' p.2) (α' p.1) ≠ 0) :
    2 * Real.pi * Complex.I * ∑ p ∈ S, (Real.sign (cross (β' p.2) (α' p.1)) : ℂ) =
      endValue c (α b) (β a') (β b') - endValue c (α a) (β a') (β b') := by
  classical
  have hαc : Continuous α := continuous_iff_continuousAt.2 fun s => (hα s).continuousAt
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun t => (hβ t).continuousAt
  have ha'mem : a' ∈ Icc a' b' := left_mem_Icc.2 hab'
  have hb'mem : b' ∈ Icc a' b' := right_mem_Icc.2 hab'
  have hamem : a ∈ Icc a b := left_mem_Icc.2 hab
  have hbmem : b ∈ Icc a b := right_mem_Icc.2 hab
  -- the crossing parameters on `α`
  set P : Finset ℝ := S.image Prod.fst with hP
  have hPmem : ∀ s ∈ P, s ∈ Ioo a b := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
    exact (hS' p hp).1
  have haP : a ∉ P := fun h => lt_irrefl _ (hPmem a h).1
  have hbP : b ∉ P := fun h => lt_irrefl _ (hPmem b h).2
  have hSP : ∀ p ∈ S, p.1 ∈ P := fun p hp => Finset.mem_image.2 ⟨p, hp, rfl⟩
  -- off the crossing parameters `α` is off `β`
  have hoff : ∀ s ∈ Icc a b, s ∉ P → ∀ t ∈ Icc a' b', β t ≠ α s := by
    intro s hs hsP t ht h
    exact hsP (Finset.mem_image.2 ⟨(s, t), hS s hs t ht h.symm, rfl⟩)
  -- `α` does not pass through the end points of `β`
  have hαB : ∀ s ∈ Icc a b, α s ≠ β a' ∧ α s ≠ β b' := by
    intro s hs
    constructor
    · intro h
      exact lt_irrefl _ (hS' _ (hS s hs a' ha'mem h)).2.1.1
    · intro h
      exact lt_irrefl _ (hS' _ (hS s hs b' hb'mem h)).2.1.2
  -- a branch of the logarithm of the quotient of the end points of `β` seen from `α s`
  set L : ℝ → ℂ := fun s => Complex.log ((c - β b')⁻¹ * (α s - β b')) -
    Complex.log ((c - β a')⁻¹ * (α s - β a')) with hL
  have hslitB : ∀ s ∈ Icc a b, (c - β b')⁻¹ * (α s - β b') ∈ Complex.slitPlane ∧
      (c - β a')⁻¹ * (α s - β a') ∈ Complex.slitPlane := by
    intro s hs
    constructor
    · rw [Complex.mem_slitPlane_iff, inv_mul_eq_div]
      exact Or.inl (re_div_pos_of_norm_sub_le hβb (hαr s hs) (hαB s hs).2)
    · rw [Complex.mem_slitPlane_iff, inv_mul_eq_div]
      exact Or.inl (re_div_pos_of_norm_sub_le hβa (hαr s hs) (hαB s hs).1)
  have hLc : ∀ s ∈ Icc a b, ContinuousAt L s := by
    intro s hs
    have h1 : ContinuousAt (fun s => (c - β b')⁻¹ * (α s - β b')) s :=
      (continuous_const.mul (hαc.sub continuous_const)).continuousAt
    have h2 : ContinuousAt (fun s => (c - β a')⁻¹ * (α s - β a')) s :=
      (continuous_const.mul (hαc.sub continuous_const)).continuousAt
    exact (h1.clog (hslitB s hs).1).sub (h2.clog (hslitB s hs).2)
  -- the integral along `β` seen from `α s`
  set J : ℝ → ℂ := fun s => ∫ t in a'..b', β' t / (β t - α s) with hJ
  have hJc : ∀ s ∈ Icc a b, s ∉ P → ContinuousAt J s := by
    intro s hs hsP
    have h1 : α s ∈ (β '' uIcc a' b')ᶜ := by
      rw [uIcc_of_le hab']
      rintro ⟨t, ht, h⟩
      exact hoff s hs hsP t ht h
    have h2 := (LogIntegral.continuousOn_integral hβc hβ' a' b').continuousAt
      ((isCompact_uIcc.image hβc).isClosed.isOpen_compl.mem_nhds h1)
    exact ContinuousAt.comp (f := α) h2 hαc.continuousAt
  set N : ℝ → ℂ := fun s => J s - L s with hN
  -- the exponential of `N` is constant
  have hexp : ∀ s ∈ Icc a b, s ∉ P → Complex.exp (N s) = (c - β b') / (c - β a') := by
    intro s hs hsP
    have h1 := LogIntegral.exp_integral_mul hβ hβ' (a := a') (b := b') (q := α s)
      (by rw [uIcc_of_le hab']; exact hoff s hs hsP)
    have hz2 := Complex.slitPlane_ne_zero (hslitB s hs).1
    have hz1 := Complex.slitPlane_ne_zero (hslitB s hs).2
    have hc2 : c - β b' ≠ 0 := by
      intro h
      rw [h, inv_zero, zero_mul] at hz2
      exact hz2 rfl
    have hc1 : c - β a' ≠ 0 := by
      intro h
      rw [h, inv_zero, zero_mul] at hz1
      exact hz1 rfl
    have hs1 : α s - β a' ≠ 0 := sub_ne_zero.2 (hαB s hs).1
    have hs2 : α s - β b' ≠ 0 := sub_ne_zero.2 (hαB s hs).2
    have hs1' : β a' - α s ≠ 0 := sub_ne_zero.2 (hαB s hs).1.symm
    have hE : Complex.exp (J s) = (β b' - α s) / (β a' - α s) := by
      rw [eq_div_iff hs1']
      exact h1
    simp only [hN, hL]
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log hz2, Complex.exp_log hz1, hE]
    field_simp
    ring
  -- `N` is constant on every interval without crossing parameters
  have hconst : ∀ K : Set ℝ, K.OrdConnected → K ⊆ Icc a b → (∀ s ∈ K, s ∉ P) →
      ∀ u ∈ K, ∀ v ∈ K, N u = N v := by
    intro K hK hKsub hKP u hu v hv
    refine eq_of_exp_eq_of_isPreconnected hK.isPreconnected ?_
      (fun s hs => hexp s (hKsub hs) (hKP s hs)) hu hv
    intro s hs
    exact ((hJc s (hKsub hs) (hKP s hs)).sub (hLc s (hKsub hs))).continuousWithinAt
  -- the crossing parameters are isolated
  have hiso : ∀ x : ℝ, ∃ δ > 0, ∀ s ∈ P, s ≠ x → δ ≤ |s - x| := by
    intro x
    have hcl : IsClosed ((P.erase x : Finset ℝ) : Set ℝ) := (Finset.finite_toSet _).isClosed
    have hx : x ∈ ((P.erase x : Finset ℝ) : Set ℝ)ᶜ := by simp
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x hx
    refine ⟨δ, hδ, fun s hs hsx => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have : s ∈ Metric.ball x δ := by rwa [Metric.mem_ball, Real.dist_eq]
    exact hball this (by simp [hs, hsx])
  -- the function `N` corrected by the signs of the crossings passed so far
  set σ : ℝ × ℝ → ℂ := fun p => (Real.sign (cross (β' p.2) (α' p.1)) : ℂ) with hσ
  set M : ℝ → ℂ := fun s =>
    N s - 2 * Real.pi * Complex.I * ∑ p ∈ S.filter (fun p => p.1 < s), σ p with hM
  -- crossings at other parameters do not change sides near `x`
  have hside : ∀ x δ u : ℝ, (∀ s ∈ P, s ≠ x → δ ≤ |s - x|) → |u - x| < δ →
      ∀ p ∈ S, p.1 ≠ x → (p.1 < u ↔ p.1 < x) := by
    intro x δ u hδ hu p hp hpx
    have h1 := hδ p.1 (hSP p hp) hpx
    rw [abs_lt] at hu
    rcases le_abs.1 h1 with h2 | h2
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  -- `M` is locally constant, also across the crossing parameters
  have hloc : ∀ x ∈ Icc a b, ∃ δ > 0, ∃ m : ℂ, ∀ u ∈ Icc a b, u ∉ P → |u - x| < δ → M u = m := by
    intro x hx
    obtain ⟨δ, hδ, hδP⟩ := hiso x
    by_cases hxP : x ∈ P
    · -- a crossing parameter
      have hxI := hPmem x hxP
      obtain ⟨p₀, hp₀, hp₀x⟩ := Finset.mem_image.1 hxP
      have hp₀' := hS' p₀ hp₀
      have huniq : ∀ p ∈ S, p.1 = x → p = p₀ := by
        intro p hp hpx
        have h1 := hS' p hp
        have h2 : β p.2 = β p₀.2 := by rw [← h1.2.2.1, ← hp₀'.2.2.1, hpx, hp₀x]
        exact Prod.ext (hpx.trans hp₀x.symm)
          (hinj (Ioo_subset_Icc_self h1.2.1) (Ioo_subset_Icc_self hp₀'.2.1) h2)
      -- the jump of the integral at the crossing
      have hsimple : ∀ t ∈ Icc a' b', β t = β p₀.2 → t = p₀.2 := fun t ht h =>
        hinj ht (Ioo_subset_Icc_self hp₀'.2.1) h
      obtain ⟨l₁, l₂, hl₁, hl₂, hjump⟩ := exists_tendsto_integral_of_cross_ne_zero
        (α := α) (w := α' x) (s₀ := x) (hα x) hβ hβ' hp₀'.2.1
        (by rw [← hp₀x]; exact hp₀'.2.2.1) hsimple (by rw [← hp₀x]; exact hp₀'.2.2.2)
      have hLx : Tendsto L (𝓝 x) (𝓝 (L x)) := (hLc x hx).tendsto
      set δ' : ℝ := min δ (min (x - a) (b - x)) with hδ'
      have hδ'pos : 0 < δ' := lt_min hδ (lt_min (sub_pos.2 hxI.1) (sub_pos.2 hxI.2))
      have hδ'δ : δ' ≤ δ := min_le_left _ _
      have hδ'a : δ' ≤ x - a := (min_le_right _ _).trans (min_le_left _ _)
      have hδ'b : δ' ≤ b - x := (min_le_right _ _).trans (min_le_right _ _)
      -- the values of `N` on the two sides
      have hright : ∀ u ∈ Ioo x (x + δ'), N u = l₁ - L x := by
        intro u hu
        have hK : ∀ s ∈ Ioo x (x + δ'), s ∉ P := by
          intro s hs hsP
          have := hδP s hsP hs.1.ne'
          rw [abs_of_pos (sub_pos.2 hs.1)] at this
          linarith [hs.2]
        have hsub : Ioo x (x + δ') ⊆ Icc a b := fun s hs =>
          ⟨by linarith [hs.1, hxI.1], by linarith [hs.2]⟩
        have hev : (fun _ => N u) =ᶠ[𝓝[>] x] N := by
          filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right x hδ'pos)] with s hs
          exact hconst _ ordConnected_Ioo hsub hK u hu s hs
        exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev)
          (hl₁.sub (hLx.mono_left nhdsWithin_le_nhds))
      have hleft : ∀ u ∈ Ioo (x - δ') x, N u = l₂ - L x := by
        intro u hu
        have hK : ∀ s ∈ Ioo (x - δ') x, s ∉ P := by
          intro s hs hsP
          have := hδP s hsP hs.2.ne
          rw [abs_of_neg (sub_neg.2 hs.2)] at this
          linarith [hs.1]
        have hsub : Ioo (x - δ') x ⊆ Icc a b := fun s hs =>
          ⟨by linarith [hs.1], by linarith [hs.2, hxI.2]⟩
        have hev : (fun _ => N u) =ᶠ[𝓝[<] x] N := by
          filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x hδ'pos)] with s hs
          exact hconst _ ordConnected_Ioo hsub hK u hu s hs
        exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev)
          (hl₂.sub (hLx.mono_left nhdsWithin_le_nhds))
      refine ⟨δ', hδ'pos, l₂ - L x -
        2 * Real.pi * Complex.I * ∑ p ∈ S.filter (fun p => p.1 < x), σ p, ?_⟩
      intro u hu huP hux
      have hux' : |u - x| < δ := hux.trans_le hδ'δ
      have hne : u ≠ x := fun h => huP (h ▸ hxP)
      rw [abs_lt] at hux
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- on the left
        have hfil : S.filter (fun p => p.1 < u) = S.filter (fun p => p.1 < x) := by
          refine Finset.filter_congr fun p hp => ?_
          by_cases hpx : p.1 = x
          · rw [hpx]
            exact ⟨fun h => absurd h (not_lt.2 hlt.le), fun h => absurd h (lt_irrefl x)⟩
          · exact hside x δ u hδP hux' p hp hpx
        simp only [hM]
        rw [hfil, hleft u ⟨by linarith [hux.1], hlt⟩]
      · -- on the right
        have hfil : S.filter (fun p => p.1 < u) = insert p₀ (S.filter (fun p => p.1 < x)) := by
          ext p
          rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
          constructor
          · rintro ⟨hp, hpu⟩
            by_cases hpx : p.1 = x
            · exact Or.inl (huniq p hp hpx)
            · exact Or.inr ⟨hp, (hside x δ u hδP hux' p hp hpx).1 hpu⟩
          · rintro (rfl | ⟨hp, hpx⟩)
            · exact ⟨hp₀, by rw [hp₀x]; exact hgt⟩
            · exact ⟨hp, hpx.trans hgt⟩
        have hnot : p₀ ∉ S.filter (fun p => p.1 < x) := by
          rw [Finset.mem_filter, hp₀x]
          exact fun h => lt_irrefl x h.2
        have hσ₀ : 2 * Real.pi * Complex.I * σ p₀ = l₁ - l₂ := by
          simp only [hσ]
          rw [hjump, hp₀x]
        simp only [hM]
        rw [hfil, Finset.sum_insert hnot, hright u ⟨hgt, by linarith [hux.2]⟩, mul_add, hσ₀]
        ring
    · -- not a crossing parameter
      refine ⟨δ, hδ, M x, ?_⟩
      intro u hu huP hux
      have hK : ∀ s ∈ uIcc x u, s ∉ P := by
        intro s hs hsP
        have h1 := hδP s hsP (fun h => hxP (h ▸ hsP))
        have h2 := abs_sub_left_of_mem_uIcc hs
        linarith
      have hsub : uIcc x u ⊆ Icc a b := ordConnected_Icc.uIcc_subset hx hu
      have hfil : S.filter (fun p => p.1 < u) = S.filter (fun p => p.1 < x) :=
        Finset.filter_congr fun p hp =>
          hside x δ u hδP hux p hp (fun h => hxP (h ▸ hSP p hp))
      simp only [hM]
      rw [hfil, hconst _ ordConnected_uIcc hsub hK u right_mem_uIcc x left_mem_uIcc]
  -- hence `M` is constant off the crossing parameters
  have hMconst : ∀ u ∈ Icc a b, u ∉ P → M u = M a := by
    by_contra hcon
    simp only [not_forall] at hcon
    obtain ⟨u₀, hu₀, hu₀P, hu₀M⟩ := hcon
    set T : Set ℝ := {u | u ∈ Icc a b ∧ u ∉ P ∧ M u ≠ M a} with hT
    have hTne : T.Nonempty := ⟨u₀, hu₀, hu₀P, hu₀M⟩
    have hTbdd : BddBelow T := ⟨a, fun u hu => hu.1.1⟩
    set y : ℝ := sInf T with hy
    have hya : a ≤ y := le_csInf hTne fun u hu => hu.1.1
    have hyb : y ≤ b := (csInf_le hTbdd ⟨hu₀, hu₀P, hu₀M⟩).trans hu₀.2
    obtain ⟨δ, hδ, m, hm⟩ := hloc y ⟨hya, hyb⟩
    obtain ⟨x, hxT, hxy⟩ := exists_lt_of_csInf_lt hTne (lt_add_of_pos_right y hδ)
    have hyx : y ≤ x := csInf_le hTbdd hxT
    have hmx : M x = m := hm x hxT.1 hxT.2.1 (by rw [abs_lt]; constructor <;> linarith)
    have hmne : m ≠ M a := hmx ▸ hxT.2.2
    rcases hya.eq_or_lt with hay | hay
    · exact hmne (hm a hamem haP (by rw [hay, sub_self, abs_zero]; exact hδ)).symm
    · have hinf : (Ioo (max a (y - δ)) y).Infinite :=
        Ioo_infinite (max_lt hay (sub_lt_self y hδ))
      obtain ⟨z, hz, hzP⟩ := hinf.exists_notMem_finset P
      have hza : a < z := (le_max_left _ _).trans_lt hz.1
      have hzδ : y - δ < z := (le_max_right _ _).trans_lt hz.1
      have hzI : z ∈ Icc a b := ⟨hza.le, (hz.2.trans_le hyb).le⟩
      have hmz : M z = m := hm z hzI hzP (by rw [abs_lt]; constructor <;> linarith [hz.2])
      have hzT : z ∈ T := ⟨hzI, hzP, hmz ▸ hmne⟩
      exact absurd (csInf_le hTbdd hzT) (not_le.2 hz.2)
  -- the values at the two ends
  have hend : ∀ s ∈ Icc a b, s ∉ P → ‖α s - c‖ = r → N s = endValue c (α s) (β a') (β b') := by
    intro s hs hsP hsr
    have hq : ∀ t ∈ uIcc a' b', (c - α s)⁻¹ * (β t - α s) ∈ Complex.slitPlane := by
      intro t ht
      rw [uIcc_of_le hab'] at ht
      rw [Complex.mem_slitPlane_iff, inv_mul_eq_div]
      exact Or.inl (re_div_pos_of_norm_sub_le hsr (hβr t ht) (hoff s hs hsP t ht))
    simp only [hN, hJ, hL, endValue]
    rw [LogIntegral.integral_eq_log_sub_log hβ hβ' hq]
  have hMa : M a = endValue c (α a) (β a') (β b') := by
    have hfil : S.filter (fun p => p.1 < a) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun p hp h => ?_
      exact lt_irrefl _ (h.trans (hS' p hp).1.1)
    simp only [hM]
    rw [hfil, Finset.sum_empty, mul_zero, sub_zero, hend a hamem haP hαa]
  have hMb : M b = endValue c (α b) (β a') (β b') -
      2 * Real.pi * Complex.I * ∑ p ∈ S, σ p := by
    have hfil : S.filter (fun p => p.1 < b) = S :=
      Finset.filter_eq_self.2 fun p hp => (hS' p hp).1.2
    simp only [hM]
    rw [hfil, hend b hbmem hbP hαb]
  have := hMconst b hbmem hbP
  rw [hMa, hMb] at this
  rw [← this]
  ring

end ComplexCurve
