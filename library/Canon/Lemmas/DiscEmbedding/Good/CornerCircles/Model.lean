/-
The smoothed corner at a double point.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The smoothed corner at a double point

In the box `ℂ × ℂ` of a double point a smooth curve runs along the negative real axis of the second
plane, leaves it at the place `0`, crosses the quadrant and runs from the place `1` on along the
positive real axis of the first plane.  A frame along it is the frame of the second sheet before
and that of the first sheet after; the sign of the double point is its only parameter.

## Main results

* `DiscEmbedding.cornerModel`: the curve with its frame.
* `DiscEmbedding.bijective_fderiv_cornerModel`: it is regular along the curve.
* `DiscEmbedding.strictMono_cornerSum`: the curve is embedded.
* `DiscEmbedding.stripPos`: the position along the arc back in the first sheet.
-/

open Set Function Complex
open scoped ContDiff Real

noncomputable section

namespace DiscEmbedding

/-- Zero up to `0`, then increasing, the identity from `1 / 4` on. -/
def cornerFoot (τ : ℝ) : ℝ := τ * Real.smoothTransition (4 * τ)

/-- The direction of the corner: a quarter turn between `1 / 3` and `2 / 3`. -/
def cornerAngle (τ : ℝ) : ℝ := π / 2 * Real.smoothTransition (3 * τ - 1)

/-- The half turn of the frame, made on the first sheet after the corner, so that along the corner
the positive normal ray points away from the quadrant between the sheets. -/
def cornerTurn (τ : ℝ) : ℝ := π * Real.smoothTransition (8 * τ - 9)

/-- The sign of a double point as a number. -/
def signValue (b : Bool) : ℝ := if b then 1 else -1

/-- The corner with its frame: `τ + η i` along and beside it, the fibre across. -/
def cornerModel (b : Bool) (t : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (((t * cornerFoot p.1.re + Real.cos (cornerAngle p.1.re) *
      (p.2.re * Real.cos (cornerTurn p.1.re) - p.2.im * Real.sin (cornerTurn p.1.re)) : ℝ) : ℂ) +
    ((Real.sin (cornerAngle p.1.re) * p.1.im - signValue b * Real.cos (cornerAngle p.1.re) *
      (p.2.re * Real.sin (cornerTurn p.1.re) + p.2.im * Real.cos (cornerTurn p.1.re)) : ℝ) : ℂ) * I,
  ((-(t * cornerFoot (1 - p.1.re)) - Real.sin (cornerAngle p.1.re) *
      (p.2.re * Real.cos (cornerTurn p.1.re) - p.2.im * Real.sin (cornerTurn p.1.re)) : ℝ) : ℂ) +
    ((signValue b * Real.cos (cornerAngle p.1.re) * p.1.im + Real.sin (cornerAngle p.1.re) *
      (p.2.re * Real.sin (cornerTurn p.1.re) + p.2.im * Real.cos (cornerTurn p.1.re)) : ℝ) : ℂ) * I)

theorem contDiff_cornerFoot : ContDiff ℝ ∞ cornerFoot :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))

theorem contDiff_cornerAngle : ContDiff ℝ ∞ cornerAngle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_cornerTurn : ContDiff ℝ ∞ cornerTurn :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem cornerTurn_of_le {τ : ℝ} (h : τ ≤ 9 / 8) : cornerTurn τ = 0 := by
  rw [cornerTurn, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem cornerTurn_of_ge {τ : ℝ} (h : 5 / 4 ≤ τ) : cornerTurn τ = π := by
  rw [cornerTurn, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem contDiff_cornerModel (b : Bool) (t : ℝ) : ContDiff ℝ ∞ (cornerModel b t) := by
  have hτ : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := reCLM.contDiff.comp contDiff_fst
  have hη : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := imCLM.contDiff.comp contDiff_fst
  have hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := reCLM.contDiff.comp contDiff_snd
  have hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im := imCLM.contDiff.comp contDiff_snd
  have hc := Real.contDiff_cos.comp (contDiff_cornerAngle.comp hτ)
  have hs := Real.contDiff_sin.comp (contDiff_cornerAngle.comp hτ)
  have hC := Real.contDiff_cos.comp (contDiff_cornerTurn.comp hτ)
  have hS := Real.contDiff_sin.comp (contDiff_cornerTurn.comp hτ)
  have hf := contDiff_cornerFoot.comp hτ
  have hg := contDiff_cornerFoot.comp ((contDiff_const (c := (1 : ℝ))).sub hτ)
  have hX := (hx.mul hC).sub (hy.mul hS)
  have hY := (hx.mul hS).add (hy.mul hC)
  exact ((ofRealCLM.contDiff.comp ((contDiff_const.mul hf).add (hc.mul hX))).add
    ((ofRealCLM.contDiff.comp ((hs.mul hη).sub ((contDiff_const.mul hc).mul hY))).mul
      contDiff_const)).prodMk
    ((ofRealCLM.contDiff.comp ((contDiff_const.mul hg).neg.sub (hs.mul hX))).add
      ((ofRealCLM.contDiff.comp (((contDiff_const.mul hc).mul hη).add (hs.mul hY))).mul
        contDiff_const))

theorem cornerFoot_of_nonpos {τ : ℝ} (h : τ ≤ 0) : cornerFoot τ = 0 := by
  rw [cornerFoot, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem cornerFoot_of_le {τ : ℝ} (h : 1 / 4 ≤ τ) : cornerFoot τ = τ := by
  rw [cornerFoot, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem cornerFoot_nonneg (τ : ℝ) : 0 ≤ cornerFoot τ := by
  rcases le_or_gt τ 0 with h | h
  · rw [cornerFoot_of_nonpos h]
  · exact mul_nonneg h.le (Real.smoothTransition.nonneg _)

theorem cornerFoot_pos {τ : ℝ} (h : 0 < τ) : 0 < cornerFoot τ :=
  mul_pos h (Real.smoothTransition.pos_of_pos (by linarith))

/-- Before the place `1 / 3` the frame is that of the second sheet. -/
theorem cornerModel_of_le (b : Bool) (t : ℝ) {p : ℂ × ℂ} (hp : p.1.re ≤ 0) :
    cornerModel b t p = (sheetFlip b ((starRingEnd ℂ) p.2),
      ((-(t * (1 - p.1.re)) : ℝ) : ℂ) + sheetFlip b ((p.1.im : ℂ) * I)) := by
  have hT : Real.smoothTransition (3 * p.1.re - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [cornerModel, cornerAngle, hT, cornerTurn_of_le (show p.1.re ≤ 9 / 8 by linarith),
    mul_zero, Real.cos_zero, Real.sin_zero,
    cornerFoot_of_nonpos hp, cornerFoot_of_le (show 1 / 4 ≤ 1 - p.1.re by linarith)]
  cases b <;> simp [sheetFlip, signValue, Complex.ext_iff]

/-- From the place `5 / 4` on the frame is that of the first sheet. -/
theorem cornerModel_of_ge (b : Bool) (t : ℝ) {p : ℂ × ℂ} (hp : 5 / 4 ≤ p.1.re) :
    cornerModel b t p = (((t * p.1.re : ℝ) : ℂ) + (p.1.im : ℂ) * I, (starRingEnd ℂ) p.2) := by
  have hT : Real.smoothTransition (3 * p.1.re - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp only [cornerModel, cornerAngle, hT, cornerTurn_of_ge hp, mul_one, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi,
    cornerFoot_of_le (show 1 / 4 ≤ p.1.re by linarith),
    cornerFoot_of_nonpos (show 1 - p.1.re ≤ 0 by linarith)]
  simp [Complex.ext_iff]

/-- The curve of the corner. -/
theorem cornerModel_axis (b : Bool) (t τ : ℝ) :
    cornerModel b t ((τ : ℂ), 0) =
      (((t * cornerFoot τ : ℝ) : ℂ), ((-(t * cornerFoot (1 - τ)) : ℝ) : ℂ)) := by
  simp [cornerModel]

theorem hasDerivAt_cornerFoot (τ : ℝ) :
    HasDerivAt cornerFoot (Real.smoothTransition (4 * τ) +
      τ * (deriv Real.smoothTransition (4 * τ) * 4)) τ := by
  refine ((hasDerivAt_id τ).mul
    (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp τ
      ((hasDerivAt_id τ).const_mul 4))).congr_deriv ?_
  simp

theorem deriv_cornerFoot_nonneg (τ : ℝ) : 0 ≤ deriv cornerFoot τ := by
  rcases le_or_gt τ 0 with h | h
  · rcases h.lt_or_eq with h | rfl
    · have he : cornerFoot =ᶠ[nhds τ] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds h) fun x hx => cornerFoot_of_nonpos (le_of_lt hx)
      rw [he.deriv_eq, deriv_const]
    · rw [(hasDerivAt_cornerFoot 0).deriv]
      simp [Real.smoothTransition.zero_of_nonpos le_rfl]
  · rw [(hasDerivAt_cornerFoot τ).deriv]
    exact add_nonneg (Real.smoothTransition.nonneg _)
      (mul_nonneg h.le (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by norm_num)))

theorem deriv_cornerFoot_pos {τ : ℝ} (h : 0 < τ) : 0 < deriv cornerFoot τ := by
  rw [(hasDerivAt_cornerFoot τ).deriv]
  exact add_pos_of_pos_of_nonneg (Real.smoothTransition.pos_of_pos (by linarith))
    (mul_nonneg h.le (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by norm_num)))

/-- Along the corner the sum of the two real coordinates increases. -/
theorem strictMono_cornerSum : StrictMono fun τ : ℝ => cornerFoot τ - cornerFoot (1 - τ) := by
  refine strictMono_of_deriv_pos fun τ => ?_
  have h := ((contDiff_cornerFoot.differentiable (by simp) τ).hasDerivAt).sub
    ((contDiff_cornerFoot.differentiable (by simp) (1 - τ)).hasDerivAt.comp τ
      ((hasDerivAt_id τ).const_sub 1))
  rw [show (fun τ : ℝ => cornerFoot τ - cornerFoot (1 - τ)) = cornerFoot - cornerFoot ∘ (1 - ·) from
    rfl, h.deriv]
  rcases lt_or_ge 0 τ with h0 | h0
  · linarith [deriv_cornerFoot_pos h0, deriv_cornerFoot_nonneg (1 - τ)]
  · linarith [deriv_cornerFoot_nonneg τ, deriv_cornerFoot_pos (show 0 < 1 - τ by linarith)]

/-- The corner moves forward in its own direction. -/
theorem cornerSpeed_pos (τ : ℝ) :
    0 < Real.sin (cornerAngle τ) * deriv cornerFoot τ +
      Real.cos (cornerAngle τ) * deriv cornerFoot (1 - τ) := by
  have hπ := Real.pi_pos
  have h0 := Real.smoothTransition.nonneg (3 * τ - 1)
  have h1 := Real.smoothTransition.le_one (3 * τ - 1)
  have ha : cornerAngle τ ∈ Icc (0 : ℝ) (π / 2) := ⟨by unfold cornerAngle; positivity,
    mul_le_of_le_one_right (by positivity) h1⟩
  have hs : 0 ≤ Real.sin (cornerAngle τ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2])
  have hc : 0 ≤ Real.cos (cornerAngle τ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha.1], ha.2⟩
  rcases le_or_gt (3 * τ - 1) 0 with h | h
  · rw [cornerAngle, Real.smoothTransition.zero_of_nonpos h, mul_zero, Real.sin_zero, Real.cos_zero,
      zero_mul, zero_add, one_mul]
    exact deriv_cornerFoot_pos (by linarith)
  · have hp : 0 < cornerAngle τ :=
      mul_pos (by positivity) (Real.smoothTransition.pos_of_pos h)
    have hs' : 0 < Real.sin (cornerAngle τ) :=
      Real.sin_pos_of_pos_of_lt_pi hp (by linarith [ha.2])
    exact add_pos_of_pos_of_nonneg (mul_pos hs' (deriv_cornerFoot_pos (by linarith)))
      (mul_nonneg hc (deriv_cornerFoot_nonneg _))

/-- The corner is regular along its curve. -/
theorem bijective_fderiv_cornerModel (b : Bool) {t : ℝ} (ht : 0 < t) (τ : ℝ) :
    Bijective (fderiv ℝ (cornerModel b t) ((τ : ℂ), 0)) := by
  set P : ℂ × ℂ := ((τ : ℂ), 0) with hP
  have hτ : HasFDerivAt (fun p : ℂ × ℂ => p.1.re)
      (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) P :=
    (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have hη : HasFDerivAt (fun p : ℂ × ℂ => p.1.im)
      (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) P :=
    (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have hx : HasFDerivAt (fun p : ℂ × ℂ => p.2.re)
      (reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) P :=
    (reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have hy : HasFDerivAt (fun p : ℂ × ℂ => p.2.im)
      (imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) P :=
    (imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have hθ := ((contDiff_cornerAngle.differentiable (by simp)) τ).hasDerivAt.comp_hasFDerivAt P hτ
  have hφ := ((contDiff_cornerTurn.differentiable (by simp)) τ).hasDerivAt.comp_hasFDerivAt P hτ
  have hf := ((contDiff_cornerFoot.differentiable (by simp)) τ).hasDerivAt.comp_hasFDerivAt P hτ
  have hg := ((contDiff_cornerFoot.differentiable (by simp)) (1 - τ)).hasDerivAt.comp_hasFDerivAt
    P (hτ.const_sub 1)
  have hX := (hx.mul hφ.cos).sub (hy.mul hφ.sin)
  have hY := (hx.mul hφ.sin).add (hy.mul hφ.cos)
  have h1 := (hf.const_mul t).add (hθ.cos.mul hX)
  have h2 := (hθ.sin.mul hη).sub ((hθ.cos.const_mul (signValue b)).mul hY)
  have h3 := (hg.const_mul t).neg.sub (hθ.sin.mul hX)
  have h4 := ((hθ.cos.const_mul (signValue b)).mul hη).add (hθ.sin.mul hY)
  have hall := ((ofRealCLM.hasFDerivAt.comp P h1).add
    ((ofRealCLM.hasFDerivAt.comp P h2).mul_const I)).prodMk
    ((ofRealCLM.hasFDerivAt.comp P h3).add ((ofRealCLM.hasFDerivAt.comp P h4).mul_const I))
  have hF := hall.congr_of_eventuallyEq (f₁ := cornerModel b t) (.of_forall fun p => by
    simp [cornerModel])
  rw [hF.fderiv]
  have key : ∀ L : ℂ × ℂ →L[ℝ] ℂ × ℂ, Injective L → Bijective L := fun L hinj =>
    ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ) (V := ℂ × ℂ)
      (f := (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 hinj⟩
  refine key _ ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  rw [Prod.ext_iff] at hv
  obtain ⟨e1, e2⟩ := hv
  simp [hP, Complex.ext_iff] at e1 e2
  obtain ⟨e1, e1'⟩ := e1
  obtain ⟨e2, e2'⟩ := e2
  simp only [Complex.cos_ofReal_re, Complex.sin_ofReal_re] at e1 e1' e2 e2'
  have hu := Real.sin_sq_add_cos_sq (cornerAngle τ)
  have hU := Real.sin_sq_add_cos_sq (cornerTurn τ)
  have hσ : signValue b * signValue b = 1 := by cases b <;> simp [signValue]
  have hk := cornerSpeed_pos τ
  set c := Real.cos (cornerAngle τ)
  set s := Real.sin (cornerAngle τ)
  set C := Real.cos (cornerTurn τ)
  set S := Real.sin (cornerTurn τ)
  set σ := signValue b
  have hre : v.1.re = 0 := by
    have h : t * (s * deriv cornerFoot τ + c * deriv cornerFoot (1 - τ)) * v.1.re = 0 := by
      linear_combination s * e1 + c * e2
    exact (mul_eq_zero.1 h).resolve_left (mul_pos ht hk).ne'
  have him : v.1.im = 0 := by
    linear_combination s * e1' + σ * c * e2' - v.1.im * hu - v.1.im * c ^ 2 * hσ
  rw [hre] at e1 e2
  rw [him] at e1' e2'
  have hX0 : v.2.re * C - v.2.im * S = 0 := by
    linear_combination c * e1 - s * e2 - (v.2.re * C - v.2.im * S) * hu
  have hY0 : v.2.re * S + v.2.im * C = 0 := by
    linear_combination (-σ * c) * e1' + s * e2' - (v.2.re * S + v.2.im * C) * hu -
      (v.2.re * S + v.2.im * C) * c ^ 2 * hσ
  refine Prod.ext (Complex.ext hre him) (Complex.ext ?_ ?_)
  · show v.2.re = 0
    linear_combination C * hX0 + S * hY0 - v.2.re * hU
  · show v.2.im = 0
    linear_combination C * hY0 - S * hX0 - v.2.im * hU

/-- The place along the arc from the crossing at distance `2 t` from the first centre to the
corner at distance `t` from the second, the centres `L` apart. -/
def stripPos (t L s : ℝ) : ℝ :=
  (1 - Real.smoothTransition (8 * s - 3 / 4)) * (t * (2 + 4 * s)) +
    Real.smoothTransition (8 * s - 3 / 4) * (L + t * (4 * s - 3))

theorem contDiff_stripPos (t L : ℝ) : ContDiff ℝ ∞ (stripPos t L) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (8 * s - 3 / 4) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const (c := (8 : ℝ))).mul contDiff_id).sub (contDiff_const (c := (3 / 4 : ℝ))))
  exact ((contDiff_const.sub h).mul (contDiff_const.mul (contDiff_const.add
    (contDiff_const.mul contDiff_id)))).add (h.mul (contDiff_const.add
      (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const))))

theorem stripPos_of_le (t L : ℝ) {s : ℝ} (h : s ≤ 3 / 32) : stripPos t L s = t * (2 + 4 * s) := by
  rw [stripPos, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem stripPos_of_ge (t L : ℝ) {s : ℝ} (h : 7 / 32 ≤ s) :
    stripPos t L s = L + t * (4 * s - 3) := by
  rw [stripPos, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem hasDerivAt_stripPos (t L s : ℝ) :
    HasDerivAt (stripPos t L)
      (4 * t + deriv Real.smoothTransition (8 * s - 3 / 4) * 8 * (L - 5 * t)) s := by
  have h := (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (8 * s - 3 / 4)).hasDerivAt.comp s (((hasDerivAt_id s).const_mul 8).sub_const (3 / 4)))
  refine (((h.const_sub 1).mul ((((hasDerivAt_id s).const_mul 4).const_add 2).const_mul t)).add
    (h.mul (((((hasDerivAt_id s).const_mul 4).sub_const 3).const_mul t).const_add
      L))).congr_deriv ?_
  simp
  ring

/-- Along the arc the place increases. -/
theorem strictMono_stripPos {t L : ℝ} (ht : 0 < t) (hL : 5 * t ≤ L) :
    StrictMono (stripPos t L) :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_stripPos t L s).deriv]
    have := mul_nonneg (mul_nonneg
      (Real.smoothTransition.monotone.deriv_nonneg (x := 8 * s - 3 / 4))
      (by norm_num : (0 : ℝ) ≤ 8))
      (sub_nonneg.2 hL)
    linarith

theorem deriv_stripPos_pos {t L : ℝ} (ht : 0 < t) (hL : 5 * t ≤ L) (s : ℝ) :
    0 < deriv (stripPos t L) s := by
  rw [(hasDerivAt_stripPos t L s).deriv]
  have := mul_nonneg (mul_nonneg
    (Real.smoothTransition.monotone.deriv_nonneg (x := 8 * s - 3 / 4))
      (by norm_num : (0 : ℝ) ≤ 8))
    (sub_nonneg.2 hL)
  linarith

end DiscEmbedding
