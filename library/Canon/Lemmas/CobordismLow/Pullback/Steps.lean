import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.CobordismLow.Pullback.Surface
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Order.Monotone.Union

/-!
# The functions of the plane for the duality of a framed 1-bordism

A smooth clamp of the time gives rising and falling profiles; a hill grows, the valley beside it
is filled, and the remaining slope slides back. A small tilt joins this movie to the constant one
without critical points.

## Main definitions

* `CobordismLow.clamp`: the time, made constant before `0` and after `ℓ`.
* `CobordismLow.stages`: the movie, with a parameter that removes it.
* `CobordismLow.riseStages`, `CobordismLow.fallStages`: the movies of the two triangles.
* `CobordismLow.unitStage`, `CobordismLow.counitStage`: the functions of the unit and the counit.
-/

open Set Filter Topology
open scoped ContDiff
open SmoothReparam (step)

noncomputable section

namespace CobordismLow

variable {δ ℓ r t : ℝ}

attribute [local fun_prop] SmoothReparam.contDiff_step

/-! ### The clamp -/

/-- The identity between `δ / 2` and `ℓ - δ / 2`, made constant before `0` and after `ℓ`. -/
def clamp (δ ℓ t : ℝ) : ℝ :=
  t * step 0 (δ / 2) t + (ℓ - t) * (1 - step 0 (δ / 2) (ℓ - t))

/-- The clamp is smooth. -/
@[fun_prop]
theorem contDiff_clamp : ContDiff ℝ ∞ (clamp δ ℓ) := by
  unfold clamp
  fun_prop

/-- The clamp is zero before `0`. -/
theorem clamp_of_nonpos (hδ : 0 < δ) (hℓ : 8 * δ ≤ ℓ) (ht : t ≤ 0) : clamp δ ℓ t = 0 := by
  rw [clamp, SmoothReparam.step_of_le (by linarith) ht,
    SmoothReparam.step_of_ge (by linarith) (by linarith)]
  ring

/-- The clamp is symmetric about the middle of the interval. -/
theorem clamp_sub (t : ℝ) : clamp δ ℓ (ℓ - t) = ℓ - clamp δ ℓ t := by
  simp only [clamp, sub_sub_cancel]
  ring

/-- The clamp is `ℓ` after `ℓ`. -/
theorem clamp_of_le (hδ : 0 < δ) (hℓ : 8 * δ ≤ ℓ) (ht : ℓ ≤ t) : clamp δ ℓ t = ℓ := by
  rw [← sub_sub_cancel ℓ t, clamp_sub, clamp_of_nonpos hδ hℓ (by linarith), sub_zero]

/-- The clamp is the identity in the middle of the interval. -/
theorem clamp_eq_self (hδ : 0 < δ) (ht : t ∈ Icc (δ / 2) (ℓ - δ / 2)) :
    clamp δ ℓ t = t := by
  rw [clamp, SmoothReparam.step_of_ge (by linarith) ht.1,
    SmoothReparam.step_of_ge (by linarith) (by linarith [ht.2])]
  ring

/-- The clamp is monotone. -/
theorem monotone_clamp (hδ : 0 < δ) (hℓ : 8 * δ ≤ ℓ) : Monotone (clamp δ ℓ) := by
  have h : MonotoneOn (clamp δ ℓ) (Iic (ℓ / 2)) := by
    intro s hs t ht hst
    have e : ∀ x ∈ Iic (ℓ / 2), clamp δ ℓ x = x * step 0 (δ / 2) x := fun x (hx : x ≤ ℓ / 2) ↦ by
      rw [clamp, SmoothReparam.step_of_ge (t := ℓ - x) (by linarith) (by linarith)]
      ring
    rw [e s hs, e t ht]
    rcases le_or_gt s 0 with h0 | h0
    · rw [SmoothReparam.step_of_le (by linarith) h0, mul_zero]
      rcases le_or_gt t 0 with h1 | h1
      · rw [SmoothReparam.step_of_le (by linarith) h1, mul_zero]
      · exact mul_nonneg h1.le (SmoothReparam.step_nonneg _ _ _)
    · exact mul_le_mul hst (SmoothReparam.monotone_step (by linarith) hst)
        (SmoothReparam.step_nonneg _ _ _) (h0.le.trans hst)
  refine h.Iic_union_Ici fun s hs t ht hst ↦ ?_
  have h1 := h (show ℓ - t ≤ ℓ / 2 by linarith [show ℓ / 2 ≤ t from ht])
    (show ℓ - s ≤ ℓ / 2 by linarith [show ℓ / 2 ≤ s from hs]) (by linarith)
  rw [clamp_sub, clamp_sub] at h1
  linarith

/-! ### Functions that are steep away from the ends of the interval -/

/-- The derivative of `f` does not vanish where its value is away from the ends of the interval. -/
def IsSteep (δ ℓ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t, f t ∈ Ioo (δ / 2) (ℓ - δ / 2) → deriv f t ≠ 0

/-- A constant near an end of the interval is steep. -/
theorem isSteep_const {c : ℝ} (hc : c ≤ δ / 2 ∨ ℓ - δ / 2 ≤ c) : IsSteep δ ℓ fun _ ↦ c :=
  fun _ ht ↦ (hc.elim (fun h ↦ h.not_gt ht.1) fun h ↦ h.not_gt ht.2).elim

/-- The moved clamp is steep. -/
theorem isSteep_clamp (hδ : 0 < δ) (hℓ : 8 * δ ≤ ℓ) (a : ℝ) :
    IsSteep δ ℓ fun t ↦ clamp δ ℓ (t - a) := by
  intro t ht
  have h1 : δ / 2 < t - a := by
    by_contra h
    have := monotone_clamp hδ hℓ (not_lt.1 h)
    rw [clamp_eq_self hδ ⟨le_rfl, by linarith⟩] at this
    exact this.not_gt ht.1
  have h2 : t - a < ℓ - δ / 2 := by
    by_contra h
    have := monotone_clamp hδ hℓ (not_lt.1 h)
    rw [clamp_eq_self hδ ⟨by linarith, le_rfl⟩] at this
    exact this.not_gt ht.2
  have h : (fun s ↦ clamp δ ℓ (s - a)) =ᶠ[𝓝 t] fun s ↦ s - a := by
    filter_upwards [Ioo_mem_nhds (show a + δ / 2 < t by linarith)
      (show t < a + (ℓ - δ / 2) by linarith)] with s hs
    exact clamp_eq_self hδ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [h.deriv_eq, deriv_sub_const, deriv_id'']
  exact one_ne_zero

/-- A steep function stays steep when the interval is turned around. -/
theorem IsSteep.const_sub {f : ℝ → ℝ} (h : IsSteep δ ℓ f) : IsSteep δ ℓ fun t ↦ ℓ - f t := by
  intro t ht
  rw [deriv_const_sub, neg_ne_zero]
  exact h t ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Two steep functions that meet near an end of the interval make a steep function. -/
theorem IsSteep.glue {f f₁ f₂ : ℝ → ℝ} (h₁ : IsSteep δ ℓ f₁) (h₂ : IsSteep δ ℓ f₂) (a : ℝ)
    (ha : f a ∉ Ioo (δ / 2) (ℓ - δ / 2)) (e₁ : ∀ t ≤ a, f t = f₁ t) (e₂ : ∀ t ≥ a, f t = f₂ t) :
    IsSteep δ ℓ f := by
  intro t ht
  rcases lt_trichotomy t a with h | rfl | h
  · have e : f =ᶠ[𝓝 t] f₁ := (eventually_lt_nhds h).mono fun s hs ↦ e₁ s hs.le
    rw [e.deriv_eq]
    exact h₁ t (e.eq_of_nhds ▸ ht)
  · exact (ha ht).elim
  · have e : f =ᶠ[𝓝 t] f₂ := (eventually_gt_nhds h).mono fun s hs ↦ e₂ s hs.le
    rw [e.deriv_eq]
    exact h₂ t (e.eq_of_nhds ▸ ht)

/-- The hill between the times `0` and `2 * ℓ`. -/
theorem isSteep_hill (hδ : 0 < δ) (hℓ : 8 * δ ≤ ℓ) :
    IsSteep δ ℓ fun t ↦ clamp δ ℓ t - clamp δ ℓ (t - ℓ) := by
  refine (isSteep_clamp hδ hℓ 0).glue (isSteep_clamp hδ hℓ ℓ).const_sub ℓ ?_
    (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rw [clamp_of_le hδ hℓ le_rfl, clamp_of_nonpos hδ hℓ (sub_self ℓ).le]
    exact fun h ↦ by linarith [h.2]
  · rw [clamp_of_nonpos hδ hℓ (sub_nonpos.2 ht), sub_zero, sub_zero]
  · rw [clamp_of_le hδ hℓ ht]

/-- The hill followed by a slope. -/
theorem isSteep_zigzag (hδ : 0 < δ) (hℓ : 8 * δ ≤ ℓ) :
    IsSteep δ ℓ fun t ↦ clamp δ ℓ t - clamp δ ℓ (t - ℓ) + clamp δ ℓ (t - 2 * ℓ) := by
  have h : ∀ t ≥ 2 * ℓ, clamp δ ℓ t - clamp δ ℓ (t - ℓ) = 0 := fun t ht ↦ by
    rw [clamp_of_le hδ hℓ (by linarith), clamp_of_le hδ hℓ (by linarith), sub_self]
  refine (isSteep_hill hδ hℓ).glue (isSteep_clamp hδ hℓ (2 * ℓ)) (2 * ℓ) ?_
    (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rw [h _ le_rfl, clamp_of_nonpos hδ hℓ (sub_self (2 * ℓ)).le, add_zero]
    exact fun h ↦ by linarith [h.1]
  · rw [clamp_of_nonpos hδ hℓ (sub_nonpos.2 ht), add_zero]
  · rw [h t ht, zero_add]

/-! ### Slopes -/

/-- The slope of a function of the plane from its two partial derivatives. -/
theorem planeSlope_eq {g : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {a b : ℝ} (hg : DifferentiableAt ℝ g x)
    (ha : HasDerivAt (fun s ↦ g (s, x.2)) a x.1) (hb : HasDerivAt (fun t ↦ g (x.1, t)) b x.2) :
    planeSlope g x = ⟨a, b⟩ := by
  have h1 := hg.hasFDerivAt.comp_hasDerivAt x.1
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
  have h2 := hg.hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
  exact Complex.ext (h1.unique ha) (h2.unique hb)

/-- The derivative of the step is positive inside its interval. -/
theorem deriv_step_pos {a c s : ℝ} (h : s ∈ Ioo a c) : 0 < deriv (step a c) s := by
  have hac : 0 < c - a := by linarith [h.1, h.2]
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - a) / (c - a)) (1 / (c - a)) s :=
    ((hasDerivAt_id s).sub_const a).div_const _
  have h2 := Real.deriv_smoothTransition_pos (t := (s - a) / (c - a))
    (div_pos (by linarith [h.1]) hac) ((div_lt_one hac).2 (by linarith [h.2]))
  have h3 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((s - a) / (c - a)))
      ((s - a) / (c - a)) := (differentiableAt_of_deriv_ne_zero h2.ne').hasDerivAt
  have h4 : deriv (step a c) s = _ := (h3.comp s h1).deriv
  rw [h4]
  exact mul_pos h2 (one_div_pos.2 hac)

/-- A steep function that rises to another steep function has no critical point away from the ends
of the interval. -/
theorem mem_slitPlane_of_step {a c s : ℝ} {b u : ℝ → ℝ} (hac : a < c) (hu : ∀ t, 0 ≤ u t)
    (h₀ : IsSteep δ ℓ b) (h₁ : IsSteep δ ℓ (b + u)) (hd : deriv (b + u) t = deriv b t + deriv u t)
    (ht : b t + step a c s * u t ∈ Ioo (δ / 2) (ℓ - δ / 2)) :
    (⟨deriv (step a c) s * u t, deriv b t + step a c s * deriv u t⟩ : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases le_or_gt s a with hs | hs
  · right
    rw [SmoothReparam.step_of_le hac hs, zero_mul, add_zero] at ht ⊢
    exact h₀ t ht
  rcases le_or_gt c s with hs' | hs'
  · right
    rw [SmoothReparam.step_of_ge hac hs', one_mul] at ht ⊢
    exact hd ▸ h₁ t ht
  rcases (hu t).eq_or_lt with h | h
  · right
    have h' : deriv u t = 0 := IsLocalMin.deriv_eq_zero (.of_forall fun t' ↦ h ▸ hu t')
    rw [← h, mul_zero, add_zero] at ht
    rw [h', mul_zero, add_zero]
    exact h₀ t ht
  · exact Or.inl (mul_pos (deriv_step_pos ⟨hs, hs'⟩) h)

/-! ### Movies -/

/-- The tilt that keeps a movie from being critical. -/
def tilt (δ r s : ℝ) : ℝ := r * (1 - r) * (δ / 6) * (s * plateau (-2) (-1) 5 6 s)

/-- The tilt is small. -/
theorem abs_tilt_le (hδ : 0 < δ) (hr : r ∈ Icc (0 : ℝ) 1) (s : ℝ) : |tilt δ r s| ≤ δ / 4 := by
  have h1 : |s * plateau (-2) (-1) 5 6 s| ≤ 6 := by
    by_cases hs : s ∈ Ioo (-2 : ℝ) 6
    · have h := plateau_mem_Icc (a := -2) (a' := -1) (b' := 5) (b := 6) (t := s)
      rw [abs_mul, abs_of_nonneg h.1]
      exact (mul_le_of_le_one_right (abs_nonneg s) h.2).trans
        (abs_le.2 ⟨by linarith [hs.1], hs.2.le⟩)
    · rw [plateau_eq_zero (by norm_num) (by norm_num) hs]
      norm_num
  have h2 : r * (1 - r) ≤ 1 / 4 := by nlinarith [sq_nonneg (r - 1 / 2)]
  have h3 : 0 ≤ r * (1 - r) := mul_nonneg hr.1 (sub_nonneg.2 hr.2)
  rw [tilt, abs_mul, abs_of_nonneg (by positivity)]
  calc r * (1 - r) * (δ / 6) * |s * plateau (-2) (-1) 5 6 s|
      ≤ 1 / 4 * (δ / 6) * 6 := by gcongr
    _ = δ / 4 := by ring

/-- The slope of the tilt between the heights `0` and `4`. -/
theorem hasDerivAt_tilt {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 4) :
    HasDerivAt (tilt δ r) (r * (1 - r) * (δ / 6)) s := by
  have h : tilt δ r =ᶠ[𝓝 s] fun s ↦ r * (1 - r) * (δ / 6) * s := by
    filter_upwards [Ioo_mem_nhds (show -1 < s by linarith [hs.1]) (show s < 5 by linarith [hs.2])]
      with s' hs'
    rw [tilt, plateau_eq_one (by norm_num) (by norm_num) ⟨hs'.1.le, hs'.2.le⟩, mul_one]
  refine HasDerivAt.congr_of_eventuallyEq ?_ h
  simpa using (hasDerivAt_id' s).const_mul (r * (1 - r) * (δ / 6))

/-- A movie of functions of the time: from `b` the function rises by `u` between the heights `0`
and `1` and by `w` between `2` and `3`, and moves to `p` between `4` and `5`. As `r` goes from `0`
to `1` the two rises disappear; between, a small tilt keeps the function from being critical. -/
def stages (δ : ℝ) (b u w p : ℝ → ℝ) (r : ℝ) (x : ℝ × ℝ) : ℝ :=
  (1 - step 4 5 x.1) *
      (b x.2 + (1 - r) * (step 0 1 x.1 * u x.2 + step 2 3 x.1 * w x.2)) +
    step 4 5 x.1 * p x.2 + tilt δ r x.1

variable {b u w p : ℝ → ℝ}

/-- A movie of smooth functions is smooth. -/
theorem contDiff_stages (hb : ContDiff ℝ ∞ b) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) ↦ stages δ b u w p q.1 q.2 := by
  unfold stages tilt
  fun_prop

/-- A movie has no critical point away from the ends of the interval, if its stages are steep and
the last two move in one direction. -/
theorem isRegular_stages (hδ : 0 < δ) (hr : r ∈ Icc (0 : ℝ) 1) (hb : ContDiff ℝ ∞ b)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p) (hu0 : ∀ t, 0 ≤ u t)
    (hw0 : ∀ t, 0 ≤ w t) (h₀ : IsSteep δ ℓ b) (h₁ : IsSteep δ ℓ (b + u))
    (h₂ : IsSteep δ ℓ (b + u + w)) (c : ℝ)
    (hc : ∀ t, 0 ≤ c * deriv b t ∧ 0 ≤ c * deriv (b + u + w) t ∧ 0 < c * deriv p t) :
    IsRegular δ ℓ (stages δ b u w p r) := by
  have hcd := (contDiff_stages (δ := δ) hb hu hw hp).comp
    (contDiff_const (c := r).prodMk contDiff_id)
  refine ⟨hcd, fun x hx ↦ ?_⟩
  obtain ⟨s, t⟩ := x
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ t, HasDerivAt f (deriv f t) t := fun hf t ↦
    (hf.differentiable (by simp)).differentiableAt.hasDerivAt
  have hT : HasDerivAt (tilt δ r) (deriv (tilt δ r) s) s := by
    refine hd ?_ s
    unfold tilt
    fun_prop
  have hslope := planeSlope_eq (g := stages δ b u w p r) (x := (s, t))
    ((hcd.differentiable (by simp)).differentiableAt)
    (((((SmoothReparam.hasDerivAt_step 4 5 s).const_sub 1).mul
      (((((SmoothReparam.hasDerivAt_step 0 1 s).mul_const (u t)).add
        ((SmoothReparam.hasDerivAt_step 2 3 s).mul_const (w t))).const_mul (1 - r)).const_add
          (b t))).add ((SmoothReparam.hasDerivAt_step 4 5 s).mul_const (p t))).add hT)
    ((((((hd hb t).add ((((hd hu t).const_mul (step 0 1 s)).add
      ((hd hw t).const_mul (step 2 3 s))).const_mul (1 - r))).const_mul (1 - step 4 5 s)).add
        ((hd hp t).const_mul (step 4 5 s))).add_const (tilt δ r s)))
  have hadd₁ : deriv (b + u) t = deriv b t + deriv u t := ((hd hb t).add (hd hu t)).deriv
  have hadd₂ : deriv (b + u + w) t = deriv b t + deriv u t + deriv w t :=
    (((hd hb t).add (hd hu t)).add (hd hw t)).deriv
  have htilt := abs_le.1 (abs_tilt_le hδ hr s)
  have hx' : stages δ b u w p r (s, t) ∈ Icc δ (ℓ - δ) := hx
  rw [hslope]
  rw [stages] at hx'
  dsimp only [Pi.add_apply] at hx' ⊢
  rcases lt_or_ge 4 s with hs | hs
  · -- the last move: the time derivative has the sign of `c`
    rw [Complex.mem_slitPlane_iff]
    right
    obtain ⟨c₁, c₂, c₃⟩ := hc t
    rw [hadd₂] at c₂
    have hσ : 0 < step 4 5 s := Real.smoothTransition.pos_of_pos (by norm_num; exact hs)
    rw [SmoothReparam.step_of_ge (a := 0) (b := 1) (by norm_num) (by linarith),
      SmoothReparam.step_of_ge (a := 2) (b := 3) (by norm_num) (by linarith)]
    intro h
    have h1 := mul_nonneg (sub_nonneg.2 (SmoothReparam.step_le_one 4 5 s))
      (add_nonneg (mul_nonneg hr.1 c₁) (mul_nonneg (sub_nonneg.2 hr.2) c₂))
    have h2 := mul_pos hσ c₃
    have h3 := congrArg (c * ·) h
    dsimp only at h3
    linarith
  rw [SmoothReparam.step_of_le (a := 4) (by norm_num) hs] at hx' ⊢
  rw [SmoothReparam.deriv_step_of_le (a := 4) (by norm_num) hs]
  simp only [neg_zero, zero_mul, sub_zero, one_mul, zero_add, add_zero] at hx' ⊢
  rcases le_or_gt s 0 with h0 | h0
  · -- below the movie
    rw [SmoothReparam.step_of_le (a := 0) (by norm_num) h0,
      SmoothReparam.step_of_le (a := 2) (by norm_num) (by linarith)] at hx' ⊢
    simp only [zero_mul, add_zero, mul_zero] at hx' ⊢
    exact Complex.mem_slitPlane_iff.2 <| Or.inr <|
      h₀ t ⟨by linarith [hx'.1, htilt.2], by linarith [hx'.2, htilt.1]⟩
  have hA := mul_nonneg (SmoothReparam.deriv_step_nonneg (show (0 : ℝ) < 1 by norm_num) s) (hu0 t)
  have hB := mul_nonneg (SmoothReparam.deriv_step_nonneg (show (2 : ℝ) < 3 by norm_num) s) (hw0 t)
  rw [(hasDerivAt_tilt ⟨h0, hs⟩).deriv]
  rcases hr.2.eq_or_lt with rfl | hr1
  · -- the constant movie
    simp only [tilt, sub_self, zero_mul, mul_zero, add_zero] at hx' ⊢
    exact Complex.mem_slitPlane_iff.2 <| Or.inr <|
      h₀ t ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  rcases hr.1.eq_or_lt with rfl | hr0
  · -- the full movie
    simp only [tilt, sub_zero, one_mul, zero_mul, add_zero] at hx' ⊢
    rcases le_or_gt s 2 with h2 | h2
    · rw [SmoothReparam.step_of_le (a := 2) (by norm_num) h2] at hx' ⊢
      rw [SmoothReparam.deriv_step_of_le (a := 2) (by norm_num) h2]
      simp only [zero_mul, add_zero] at hx' ⊢
      exact mem_slitPlane_of_step one_pos hu0 h₀ h₁ hadd₁
        ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    · rw [SmoothReparam.step_of_ge (a := 0) (b := 1) (by norm_num) (by linarith)] at hx' ⊢
      rw [SmoothReparam.deriv_step_of_ge (a := 0) (b := 1) (by norm_num) (by linarith)]
      simp only [zero_mul, zero_add, one_mul, ← add_assoc, ← hadd₁] at hx' ⊢
      exact mem_slitPlane_of_step (b := b + u) (by norm_num) hw0 h₁ h₂ (by rw [hadd₂, hadd₁])
        ⟨by rw [Pi.add_apply]; linarith [hx'.1], by rw [Pi.add_apply]; linarith [hx'.2]⟩
  · exact Complex.mem_slitPlane_iff.2 <| Or.inl <| add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 hr.2) (add_nonneg hA hB))
      (mul_pos (mul_pos hr0 (sub_pos.2 hr1)) (by positivity))

/-- Outside a compact set a movie does not depend on the parameter, up to values near the ends of
the interval, if its functions are constant there. -/
theorem exists_isCompact_stages (hδ : 0 < δ)
    (h : ∀ t ∉ Icc 0 (3 * ℓ), u t = 0 ∧ w t = 0 ∧ (b t ≤ 0 ∧ p t ≤ 0 ∨ ℓ ≤ b t ∧ ℓ ≤ p t)) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ x ∉ K,
      (∀ r ∈ Icc (0 : ℝ) 1, stages δ b u w p r x = stages δ b u w p 0 x) ∨
      (∀ r ∈ Icc (0 : ℝ) 1, stages δ b u w p r x < δ) ∨
      ∀ r ∈ Icc (0 : ℝ) 1, ℓ - δ < stages δ b u w p r x := by
  refine ⟨Icc (-2) 6 ×ˢ Icc 0 (3 * ℓ), isCompact_Icc.prod isCompact_Icc, fun x hx ↦ ?_⟩
  by_cases hs : x.1 ∈ Icc (-2 : ℝ) 6
  · obtain ⟨h1, h2, h3⟩ := h x.2 fun ht ↦ hx ⟨hs, ht⟩
    have e : ∀ r, stages δ b u w p r x =
        (1 - step 4 5 x.1) * b x.2 + step 4 5 x.1 * p x.2 + tilt δ r x.1 := fun r ↦ by
      rw [stages, h1, h2]
      ring
    have hσ := SmoothReparam.step_nonneg 4 5 x.1
    have hσ' := sub_nonneg.2 (SmoothReparam.step_le_one 4 5 x.1)
    right
    refine h3.imp (fun h' r hr ↦ ?_) fun h' r hr ↦ ?_ <;>
      rw [e] <;> have htilt := abs_le.1 (abs_tilt_le hδ hr x.1)
    · nlinarith [mul_nonneg hσ (sub_nonneg.2 h'.2), mul_nonneg hσ' (sub_nonneg.2 h'.1)]
    · nlinarith [mul_nonneg hσ (sub_nonneg.2 h'.2), mul_nonneg hσ' (sub_nonneg.2 h'.1)]
  · refine Or.inl fun r _ ↦ ?_
    have e : ∀ r, tilt δ r x.1 = 0 := fun r ↦ by
      rw [tilt, plateau_eq_zero (by norm_num) (by norm_num) fun h ↦ hs ⟨h.1.le, h.2.le⟩]
      ring
    rw [stages, stages, e, e]
    rcases not_and_or.1 hs with hs | hs
    · rw [SmoothReparam.step_of_le (a := 0) (by norm_num) (by linarith),
        SmoothReparam.step_of_le (a := 2) (by norm_num) (by linarith)]
      ring
    · rw [SmoothReparam.step_of_ge (a := 4) (b := 5) (by norm_num) (by linarith)]
      ring

/-! ### The two triangles -/

/-- The movie of the first triangle: the 1-bordism after two lengths, then also before it together
with its dual, then only at the beginning, then moved back. -/
def riseStages (δ ℓ r : ℝ) (x : ℝ × ℝ) : ℝ :=
  stages δ (fun t ↦ clamp δ ℓ (t - 2 * ℓ)) (fun t ↦ clamp δ ℓ t - clamp δ ℓ (t - ℓ))
    (fun t ↦ clamp δ ℓ (t - ℓ) - clamp δ ℓ (t - 2 * ℓ)) (fun t ↦ t - 2 * ℓ) r x

/-- The movie of the second triangle, for the dual. -/
def fallStages (δ ℓ r : ℝ) (x : ℝ × ℝ) : ℝ :=
  stages δ (fun t ↦ ℓ - clamp δ ℓ t) (fun t ↦ clamp δ ℓ (t - ℓ) - clamp δ ℓ (t - 2 * ℓ))
    (fun t ↦ clamp δ ℓ t - clamp δ ℓ (t - ℓ)) (fun t ↦ ℓ - t) r x

/-- The movie of the first triangle is smooth. -/
theorem contDiff_riseStages :
    ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) ↦ riseStages δ ℓ p.1 p.2 :=
  contDiff_stages (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- The movie of the second triangle is smooth. -/
theorem contDiff_fallStages :
    ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) ↦ fallStages δ ℓ p.1 p.2 :=
  contDiff_stages (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- The movie of the first triangle has no critical point away from the ends of the interval. -/
theorem isRegular_riseStages (hδ : 0 < δ) (hℓ : 8 * δ ≤ ℓ) (hr : r ∈ Icc (0 : ℝ) 1) :
    IsRegular δ ℓ (riseStages δ ℓ r) := by
  have h := monotone_clamp hδ hℓ
  have hd (t : ℝ) : deriv (fun t ↦ clamp δ ℓ (t - 2 * ℓ)) t = deriv (clamp δ ℓ) (t - 2 * ℓ) :=
    deriv_comp_sub_const ..
  have e₁ : ((fun t ↦ clamp δ ℓ (t - 2 * ℓ)) + fun t ↦ clamp δ ℓ t - clamp δ ℓ (t - ℓ)) =
      fun t ↦ clamp δ ℓ t - clamp δ ℓ (t - ℓ) + clamp δ ℓ (t - 2 * ℓ) := add_comm _ _
  have e₂ : (((fun t ↦ clamp δ ℓ (t - 2 * ℓ)) + fun t ↦ clamp δ ℓ t - clamp δ ℓ (t - ℓ)) +
      fun t ↦ clamp δ ℓ (t - ℓ) - clamp δ ℓ (t - 2 * ℓ)) = fun t ↦ clamp δ ℓ (t - 0) := by
    ext t
    simp only [Pi.add_apply, sub_zero]
    ring
  exact isRegular_stages (b := fun t ↦ clamp δ ℓ (t - 2 * ℓ))
    (u := fun t ↦ clamp δ ℓ t - clamp δ ℓ (t - ℓ))
    (w := fun t ↦ clamp δ ℓ (t - ℓ) - clamp δ ℓ (t - 2 * ℓ)) (p := fun t ↦ t - 2 * ℓ)
    hδ hr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun t ↦ sub_nonneg.2 (h (by linarith))) (fun t ↦ sub_nonneg.2 (h (by linarith)))
    (isSteep_clamp hδ hℓ (2 * ℓ)) (e₁ ▸ isSteep_zigzag hδ hℓ) (e₂ ▸ isSteep_clamp hδ hℓ 0) 1
    fun t ↦ ⟨by rw [hd, one_mul]; exact h.deriv_nonneg, by rw [e₂]; simpa using h.deriv_nonneg,
      by simp⟩

/-- The movie of the second triangle has no critical point away from the ends of the interval. -/
theorem isRegular_fallStages (hδ : 0 < δ) (hℓ : 8 * δ ≤ ℓ) (hr : r ∈ Icc (0 : ℝ) 1) :
    IsRegular δ ℓ (fallStages δ ℓ r) := by
  have h := monotone_clamp hδ hℓ
  have hd (t : ℝ) : deriv (fun t ↦ clamp δ ℓ (t - 2 * ℓ)) t = deriv (clamp δ ℓ) (t - 2 * ℓ) :=
    deriv_comp_sub_const ..
  have e₁ : ((fun t ↦ ℓ - clamp δ ℓ t) + fun t ↦ clamp δ ℓ (t - ℓ) - clamp δ ℓ (t - 2 * ℓ)) =
      fun t ↦ ℓ - (clamp δ ℓ t - clamp δ ℓ (t - ℓ) + clamp δ ℓ (t - 2 * ℓ)) := by
    ext t
    simp only [Pi.add_apply]
    ring
  have e₂ : (((fun t ↦ ℓ - clamp δ ℓ t) + fun t ↦ clamp δ ℓ (t - ℓ) - clamp δ ℓ (t - 2 * ℓ)) +
      fun t ↦ clamp δ ℓ t - clamp δ ℓ (t - ℓ)) = fun t ↦ ℓ - clamp δ ℓ (t - 2 * ℓ) := by
    ext t
    simp only [Pi.add_apply]
    ring
  have h₀ : IsSteep δ ℓ fun t ↦ ℓ - clamp δ ℓ t := by
    simpa using (isSteep_clamp hδ hℓ 0).const_sub
  exact isRegular_stages (b := fun t ↦ ℓ - clamp δ ℓ t)
    (u := fun t ↦ clamp δ ℓ (t - ℓ) - clamp δ ℓ (t - 2 * ℓ))
    (w := fun t ↦ clamp δ ℓ t - clamp δ ℓ (t - ℓ)) (p := fun t ↦ ℓ - t)
    hδ hr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun t ↦ sub_nonneg.2 (h (by linarith))) (fun t ↦ sub_nonneg.2 (h (by linarith)))
    h₀ (e₁ ▸ (isSteep_zigzag hδ hℓ).const_sub) (e₂ ▸ (isSteep_clamp hδ hℓ (2 * ℓ)).const_sub) (-1)
    fun t ↦ ⟨by simpa using h.deriv_nonneg, by rw [e₂]; simpa [hd] using h.deriv_nonneg, by simp⟩

/-- Outside a compact set the movie of the first triangle does not depend on the parameter, up to
values near the ends of the interval. -/
theorem exists_isCompact_riseStages (hδ : 0 < δ) (hℓ : 8 * δ ≤ ℓ) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ x ∉ K,
      (∀ r ∈ Icc (0 : ℝ) 1, riseStages δ ℓ r x = riseStages δ ℓ 0 x) ∨
      (∀ r ∈ Icc (0 : ℝ) 1, riseStages δ ℓ r x < δ) ∨
      ∀ r ∈ Icc (0 : ℝ) 1, ℓ - δ < riseStages δ ℓ r x := by
  refine exists_isCompact_stages hδ fun t ht ↦ ?_
  rcases not_and_or.1 ht with h | h
  · simp only [clamp_of_nonpos hδ hℓ (show t ≤ 0 by linarith),
      clamp_of_nonpos hδ hℓ (show t - ℓ ≤ 0 by linarith),
      clamp_of_nonpos hδ hℓ (show t - 2 * ℓ ≤ 0 by linarith)]
    exact ⟨sub_self _, sub_self _, Or.inl ⟨le_rfl, by linarith⟩⟩
  · simp only [clamp_of_le hδ hℓ (show ℓ ≤ t by linarith),
      clamp_of_le hδ hℓ (show ℓ ≤ t - ℓ by linarith),
      clamp_of_le hδ hℓ (show ℓ ≤ t - 2 * ℓ by linarith)]
    exact ⟨sub_self _, sub_self _, Or.inr ⟨le_rfl, by linarith⟩⟩

/-- Outside a compact set the movie of the second triangle does not depend on the parameter, up to
values near the ends of the interval. -/
theorem exists_isCompact_fallStages (hδ : 0 < δ) (hℓ : 8 * δ ≤ ℓ) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ x ∉ K,
      (∀ r ∈ Icc (0 : ℝ) 1, fallStages δ ℓ r x = fallStages δ ℓ 0 x) ∨
      (∀ r ∈ Icc (0 : ℝ) 1, fallStages δ ℓ r x < δ) ∨
      ∀ r ∈ Icc (0 : ℝ) 1, ℓ - δ < fallStages δ ℓ r x := by
  refine exists_isCompact_stages hδ fun t ht ↦ ?_
  rcases not_and_or.1 ht with h | h
  · simp only [clamp_of_nonpos hδ hℓ (show t ≤ 0 by linarith),
      clamp_of_nonpos hδ hℓ (show t - ℓ ≤ 0 by linarith),
      clamp_of_nonpos hδ hℓ (show t - 2 * ℓ ≤ 0 by linarith)]
    exact ⟨sub_self _, sub_self _, Or.inr ⟨by linarith, by linarith⟩⟩
  · simp only [clamp_of_le hδ hℓ (show ℓ ≤ t by linarith),
      clamp_of_le hδ hℓ (show ℓ ≤ t - ℓ by linarith),
      clamp_of_le hδ hℓ (show ℓ ≤ t - 2 * ℓ by linarith)]
    exact ⟨sub_self _, sub_self _, Or.inl ⟨by linarith, by linarith⟩⟩

/-! ### Unit and counit -/

/-- The function of the unit: a hill between the times `0` and `2 * ℓ` grows. -/
def unitStage (δ ℓ : ℝ) (x : ℝ × ℝ) : ℝ :=
  step 0 1 x.1 * (clamp δ ℓ x.2 - clamp δ ℓ (x.2 - ℓ))

/-- The function of the counit: a valley between the times `0` and `2 * ℓ` is filled. -/
def counitStage (δ ℓ : ℝ) (x : ℝ × ℝ) : ℝ :=
  ℓ - (1 - step 2 3 x.1) * (clamp δ ℓ x.2 - clamp δ ℓ (x.2 - ℓ))

/-- A steep function that rises to another one, with the height, has no critical point away from
the ends of the interval. -/
theorem isRegular_step {a c : ℝ} (hδ : 0 < δ) (hac : a < c) (hb : ContDiff ℝ ∞ b)
    (hu : ContDiff ℝ ∞ u) (hu0 : ∀ t, 0 ≤ u t) (h₀ : IsSteep δ ℓ b) (h₁ : IsSteep δ ℓ (b + u)) :
    IsRegular δ ℓ fun x ↦ b x.2 + step a c x.1 * u x.2 := by
  have hg : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ b x.2 + step a c x.1 * u x.2 := by fun_prop
  refine ⟨hg, fun x hx ↦ ?_⟩
  have hb' := (hb.differentiable (by simp) x.2).hasDerivAt
  have hu' := (hu.differentiable (by simp) x.2).hasDerivAt
  rw [planeSlope_eq (hg.differentiable (by simp) x)
    (((SmoothReparam.hasDerivAt_step a c x.1).mul_const (u x.2)).const_add (b x.2))
    (hb'.add (hu'.const_mul (step a c x.1)))]
  exact mem_slitPlane_of_step hac hu0 h₀ h₁ (hb'.add hu').deriv
    ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The function of the unit has no critical point away from the ends of the interval. -/
theorem isRegular_unitStage (hδ : 0 < δ) (hℓ : 8 * δ ≤ ℓ) : IsRegular δ ℓ (unitStage δ ℓ) := by
  have h := isRegular_step (b := 0) (u := fun t ↦ clamp δ ℓ t - clamp δ ℓ (t - ℓ)) hδ one_pos
    contDiff_const (by fun_prop)
    (fun t ↦ sub_nonneg.2 (monotone_clamp hδ hℓ (by linarith)))
    (isSteep_const (Or.inl (by positivity))) (by rw [zero_add]; exact isSteep_hill hδ hℓ)
  simp only [Pi.zero_apply, zero_add] at h
  exact h

/-- The function of the counit has no critical point away from the ends of the interval. -/
theorem isRegular_counitStage (hδ : 0 < δ) (hℓ : 8 * δ ≤ ℓ) :
    IsRegular δ ℓ (counitStage δ ℓ) := by
  have e : ((fun t ↦ ℓ - (clamp δ ℓ t - clamp δ ℓ (t - ℓ))) +
      fun t ↦ clamp δ ℓ t - clamp δ ℓ (t - ℓ)) = fun _ ↦ ℓ := by
    ext t
    simp
  convert isRegular_step (a := 2) (c := 3) (u := fun t ↦ clamp δ ℓ t - clamp δ ℓ (t - ℓ)) hδ
    (by norm_num) (by fun_prop) (by fun_prop)
    (fun t ↦ sub_nonneg.2 (monotone_clamp hδ hℓ (by linarith)))
    (isSteep_hill hδ hℓ).const_sub (e ▸ isSteep_const (Or.inr (by linarith))) using 1
  ext x
  rw [counitStage]
  ring

end CobordismLow
