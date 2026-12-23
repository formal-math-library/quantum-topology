/-
The profiles of the short legs of a spread square.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Profiles of short legs

At the scale `e` a short leg runs out of its port along the line of the prism as far as
`advance e` goes, meanwhile turns its framing away from the front as `frontShare e` falls, and
descends afterwards, `descent e` telling how far it has left the depth of the port and
`landing e` the depth near the face, where `tailShare e` brings it to the line of the model.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.saturate` and the profiles made of it.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.deriv_smoothTransition_pos`: the smooth step rises strictly.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- The derivative of the smooth step is positive between `0` and `1`. -/
theorem deriv_smoothTransition_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 < deriv Real.smoothTransition x := by
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt expNegInvGlue (Real.exp (-y⁻¹) * (y ^ 2)⁻¹) y := by
    intro y hy
    have he : expNegInvGlue =ᶠ[𝓝 y] fun z => Real.exp (-z⁻¹) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      simp [expNegInvGlue, not_le.2 (mem_Ioi.1 hz)]
    refine ((((hasDerivAt_inv hy.ne').neg).exp).congr_deriv ?_).congr_of_eventuallyEq he
    simp
  have hf := hd x h0
  have hg := (hd (1 - x) (by linarith)).comp x ((hasDerivAt_id x).const_sub 1)
  have hpos := Real.smoothTransition.pos_denom x
  have h : HasDerivAt Real.smoothTransition _ x := hf.div (hf.add hg) hpos.ne'
  rw [h.deriv]
  refine div_pos ?_ (pow_pos hpos 2)
  have a := expNegInvGlue.pos_of_pos h0
  have b := expNegInvGlue.pos_of_pos (show 0 < 1 - x by linarith)
  have c : 0 < Real.exp (-x⁻¹) * (x ^ 2)⁻¹ := by positivity
  have d : 0 < Real.exp (-(1 - x)⁻¹) * ((1 - x) ^ 2)⁻¹ :=
    mul_pos (Real.exp_pos _) (inv_pos.2 (pow_pos (by linarith) 2))
  nlinarith [mul_pos a d, mul_pos b c]

/-- The derivative of the smooth step is nonnegative. -/
theorem deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
  Real.smoothTransition.monotone.deriv_nonneg

/-- The identity up to `1`, with positive derivative up to `2` and constant `2` from there. -/
def saturate (x : ℝ) : ℝ :=
  x + Real.smoothTransition (x - 1) * (2 - x)

/-- Saturation is smooth. -/
theorem contDiff_saturate : ContDiff ℝ ∞ saturate :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub contDiff_id))

/-- Saturation does nothing up to `1`. -/
theorem saturate_of_le_one {x : ℝ} (h : x ≤ 1) : saturate x = x := by
  simp [saturate, Real.smoothTransition.zero_of_nonpos (show x - 1 ≤ 0 by linarith)]

/-- Saturation is `2` from `2` on. -/
theorem saturate_of_two_le {x : ℝ} (h : 2 ≤ x) : saturate x = 2 := by
  simp [saturate, Real.smoothTransition.one_of_one_le (show 1 ≤ x - 1 by linarith)]

/-- Below `2` saturation stays below `2`. -/
theorem saturate_lt_two {x : ℝ} (h : x < 2) : saturate x < 2 := by
  have := Real.smoothTransition.lt_one_of_lt_one (show x - 1 < 1 by linarith)
  rw [saturate]
  nlinarith

/-- The derivative of saturation. -/
theorem hasDerivAt_saturate (x : ℝ) : HasDerivAt saturate
    (1 + (deriv Real.smoothTransition (x - 1) * (2 - x) +
      Real.smoothTransition (x - 1) * -1)) x := by
  have h1 : HasDerivAt (fun y => Real.smoothTransition (y - 1))
      (deriv Real.smoothTransition (x - 1)) x := by
    simpa [Function.comp_def] using ((Real.smoothTransition.contDiff (n := ⊤)).differentiable
      (by simp)
      (x - 1)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const 1)
  exact (hasDerivAt_id x).add (h1.mul ((hasDerivAt_id x).const_sub 2))

/-- Below `2` saturation increases strictly. -/
theorem deriv_saturate_pos {x : ℝ} (h : x < 2) : 0 < deriv saturate x := by
  rw [(hasDerivAt_saturate x).deriv]
  have a := Real.smoothTransition.lt_one_of_lt_one (show x - 1 < 1 by linarith)
  nlinarith [mul_nonneg (deriv_smoothTransition_nonneg (x - 1)) (show 0 ≤ 2 - x by linarith)]

/-- Saturation never decreases. -/
theorem deriv_saturate_nonneg (x : ℝ) : 0 ≤ deriv saturate x := by
  rcases lt_or_ge x 2 with h | h
  · exact (deriv_saturate_pos h).le
  rcases eq_or_lt_of_le h with rfl | h
  · rw [(hasDerivAt_saturate 2).deriv, sub_self, mul_zero, Real.smoothTransition.one_of_one_le
      (by norm_num)]
    norm_num
  · have he : saturate =ᶠ[𝓝 x] fun _ => (2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact saturate_of_two_le (mem_Ioi.1 hy).le
    rw [he.deriv_eq, deriv_const]

/-- Saturation is monotone. -/
theorem monotone_saturate : Monotone saturate :=
  monotone_of_deriv_nonneg (contDiff_saturate.differentiable (by simp)) deriv_saturate_nonneg

/-- How far a short leg of scale `e` has gone along the line of the prism. -/
def advance (e u : ℝ) : ℝ :=
  e * saturate (u / e)

/-- The share of the front in the framing of a short leg. -/
def frontShare (e u : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * (u / e - 1))

/-- The share of the descent that a short leg has done. -/
def descent (e u : ℝ) : ℝ :=
  Real.smoothTransition ((u - 3 * e / 2) / (1 - 5 * e / 2))

/-- The share of the line of the model in the place of a short leg. -/
def tailShare (e u : ℝ) : ℝ :=
  Real.smoothTransition ((u - (1 - 2 * e)) / e)

/-- The depth of the leg of the model near its face, saturated away from it. -/
def landing (e u : ℝ) : ℝ :=
  17 / 80 * e * saturate ((1 - u) / e)

/-- Advance is smooth. -/
theorem contDiff_advance (e : ℝ) : ContDiff ℝ ∞ (advance e) :=
  contDiff_const.mul (contDiff_saturate.comp (contDiff_id.div_const e))

/-- The share of the front is smooth. -/
theorem contDiff_frontShare (e : ℝ) : ContDiff ℝ ∞ (frontShare e) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The share of the descent is smooth. -/
theorem contDiff_descent (e : ℝ) : ContDiff ℝ ∞ (descent e) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The share of the line of the model is smooth. -/
theorem contDiff_tailShare (e : ℝ) : ContDiff ℝ ∞ (tailShare e) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- Landing is smooth. -/
theorem contDiff_landing (e : ℝ) : ContDiff ℝ ∞ (landing e) :=
  contDiff_const.mul (contDiff_saturate.comp ((contDiff_const.sub contDiff_id).div_const e))

variable {e u : ℝ}

/-- At first a short leg advances as fast as the leg. -/
theorem advance_of_le (he : 0 < e) (h : u ≤ e) : advance e u = u := by
  rw [advance, saturate_of_le_one ((div_le_one he).2 h)]
  field_simp

/-- A short leg stops advancing at `2 e`. -/
theorem advance_of_ge (he : 0 < e) (h : 2 * e ≤ u) : advance e u = 2 * e := by
  rw [advance, saturate_of_two_le ((le_div_iff₀ he).2 h)]
  ring

/-- Advance runs from `0` to `2 e`. -/
theorem advance_mem (he : 0 < e) (h : 0 ≤ u) : advance e u ∈ Icc 0 (2 * e) := by
  have h1 : 0 ≤ saturate (u / e) := by
    have := monotone_saturate (div_nonneg h he.le)
    rwa [saturate_of_le_one zero_le_one] at this
  have h2 : saturate (u / e) ≤ 2 := by
    rcases lt_or_ge (u / e) 2 with h | h
    · exact (saturate_lt_two h).le
    · exact (saturate_of_two_le h).le
  exact ⟨mul_nonneg he.le h1, by rw [advance]; nlinarith⟩

/-- While `u < 2 e` a short leg advances. -/
theorem deriv_advance_pos (he : 0 < e) (h : u < 2 * e) : 0 < deriv (advance e) u := by
  have hd : HasDerivAt (advance e) (e * (deriv saturate (u / e) * (1 / e))) u :=
    ((contDiff_saturate.differentiable (by simp) _).hasDerivAt.comp u
      ((hasDerivAt_id u).div_const e)).const_mul e
  rw [hd.deriv]
  have := deriv_saturate_pos ((div_lt_iff₀ he).2 h)
  positivity

/-- Advance is strictly monotone up to `2 e`. -/
theorem advance_injOn (he : 0 < e) : InjOn (advance e) (Iic (2 * e)) :=
  (strictMonoOn_of_deriv_pos (convex_Iic _) (contDiff_advance e).continuous.continuousOn
    fun x hx => deriv_advance_pos he (by simpa using hx)).injOn

/-- Before `e` the framing is the front. -/
theorem frontShare_of_le (he : 0 < e) (h : u ≤ e) : frontShare e u = 1 := by
  rw [frontShare, Real.smoothTransition.zero_of_nonpos]
  · simp
  · linarith [(div_le_one he).2 h]

/-- After `3 e / 2` the framing has no share of the front. -/
theorem frontShare_of_ge (he : 0 < e) (h : 3 * e / 2 ≤ u) : frontShare e u = 0 := by
  rw [frontShare, Real.smoothTransition.one_of_one_le]
  · simp
  · linarith [(le_div_iff₀ he).2 (show 3 / 2 * e ≤ u by linarith)]

/-- The share of the front is a share. -/
theorem frontShare_mem (e u : ℝ) : frontShare e u ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- The share of the descent is a share. -/
theorem descent_mem (e u : ℝ) : descent e u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The share of the line of the model is a share. -/
theorem tailShare_mem (e u : ℝ) : tailShare e u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Descent starts after `3 e / 2`. -/
theorem descent_of_le (he : e < 2 / 5) (h : u ≤ 3 * e / 2) : descent e u = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- Descent is over at `1 - e`. -/
theorem descent_of_ge (he : e < 2 / 5) (h : 1 - e ≤ u) : descent e u = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The tail starts at `1 - 2 e`. -/
theorem tailShare_of_le (he : 0 < e) (h : u ≤ 1 - 2 * e) : tailShare e u = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)

/-- From `1 - e` on only the tail is left. -/
theorem tailShare_of_ge (he : 0 < e) (h : 1 - e ≤ u) : tailShare e u = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div he).2 (by linarith))

/-- Near the face landing is the depth of the leg of the model. -/
theorem landing_of_ge (he : 0 < e) (h : 1 - e ≤ u) : landing e u = 17 / 80 * (1 - u) := by
  rw [landing, saturate_of_le_one ((div_le_one he).2 (by linarith))]
  field_simp

/-- Away from the face landing is constant. -/
theorem landing_of_le (he : 0 < e) (h : u ≤ 1 - 2 * e) : landing e u = 17 / 40 * e := by
  rw [landing, saturate_of_two_le ((le_div_iff₀ he).2 (by linarith))]
  ring

/-- Landing never rises. -/
theorem deriv_landing_nonpos (he : 0 < e) (u : ℝ) : deriv (landing e) u ≤ 0 := by
  have hd : HasDerivAt (landing e) (17 / 80 * e * (deriv saturate ((1 - u) / e) * (-1 / e))) u :=
    ((contDiff_saturate.differentiable (by simp) _).hasDerivAt.comp u
      (((hasDerivAt_id u).const_sub 1).div_const e)).const_mul _
  rw [hd.deriv]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos
    (deriv_saturate_nonneg _) (div_nonpos_of_nonpos_of_nonneg (by norm_num) he.le))

/-- The descent never goes back. -/
theorem deriv_descent_nonneg (he : e < 2 / 5) (u : ℝ) : 0 ≤ deriv (descent e) u := by
  have hd : HasDerivAt (descent e) (deriv Real.smoothTransition ((u - 3 * e / 2) /
      (1 - 5 * e / 2)) * (1 / (1 - 5 * e / 2))) u :=
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable
      (by simp) _).hasDerivAt.comp u
      (((hasDerivAt_id u).sub_const _).div_const _)
  rw [hd.deriv]
  exact mul_nonneg (deriv_smoothTransition_nonneg _) (div_nonneg zero_le_one (by linarith))

/-- Between `3 e / 2` and `1 - e` the descent goes on strictly. -/
theorem deriv_descent_pos (h0 : 3 * e / 2 < u) (h1 : u < 1 - e) :
    0 < deriv (descent e) u := by
  have hd : HasDerivAt (descent e) (deriv Real.smoothTransition ((u - 3 * e / 2) /
      (1 - 5 * e / 2)) * (1 / (1 - 5 * e / 2))) u :=
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable
      (by simp) _).hasDerivAt.comp u
      (((hasDerivAt_id u).sub_const _).div_const _)
  rw [hd.deriv]
  have hb : 0 < 1 - 5 * e / 2 := by linarith
  exact mul_pos (deriv_smoothTransition_pos (div_pos (by linarith) hb)
    ((div_lt_one hb).2 (by linarith))) (one_div_pos.2 hb)

end FieldTheoryResults.Orbifold.Rigidity

end
