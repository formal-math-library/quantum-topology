/-
Two closed curves in `ℝ × ℂ` through the two disk-leaves of the standard tree clasper with one
edge.
-/
import Canon.Clasper.Graph
import Canon.Knot.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Two loops through the disk-leaves of the standard edge

The standard model of an edge of a graph clasper in `ℝ × ℂ` joins the standard disc, centred at
`0`, with its image under the half turn `Clasper.stdFlip false`, centred at `26/5`.  This file
provides a closed link with two components which runs through the two discs in the simplest way:
the first component `Clasper.leafLoop` lies in the plane `Im ζ = 0`, contains the vertical
segment over `0` between the heights `-√3` and `√3`, and closes up far from the discs, on the
side `Re ζ < 0`; the second component is its image under the half turn.  The two components lie
on different sides of the plane `Re ζ = 13/5`, so the link is trivial.  The plane `Im ζ = 0`
cuts each of the two solid tori of the standard edge in meridian discs, which makes the linking
numbers of the loops with curves in the solid tori easy to compute.

## Main definitions and results

* `Clasper.leafLoop`, `Clasper.leafLoops`: the curve and the link.
* `Clasper.mem_carrier_leafLoops_iff`, `Clasper.stdFlip_mem_carrier_leafLoops_iff`: the link
  meets the chart domain of each of the two disk-leaves exactly in the vertical segment over the
  centre.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The closed curve `t ↦ (2 sin t, -10 e(1/2 - cos t))` in `ℝ × ℂ`, where `e(x) = exp (-1/x)`
for `x > 0` and `e(x) = 0` for `x ≤ 0`.  It lies in the plane `Im ζ = 0`; for `cos t ≥ 1/2` it
runs up the vertical line over `0`, from the height `-√3` to the height `√3`, and for the other
`t` it lies on the side `Re ζ < 0` of that line. -/
def leafLoop (t : ℝ) : ℝ × ℂ :=
  (2 * Real.sin t, ((-(10 * expNegInvGlue (1 / 2 - Real.cos t)) : ℝ) : ℂ))

theorem leafLoop_fst (t : ℝ) : (leafLoop t).1 = 2 * Real.sin t := rfl

theorem leafLoop_snd (t : ℝ) :
    (leafLoop t).2 = ((-(10 * expNegInvGlue (1 / 2 - Real.cos t)) : ℝ) : ℂ) := rfl

theorem leafLoop_snd_re (t : ℝ) :
    (leafLoop t).2.re = -(10 * expNegInvGlue (1 / 2 - Real.cos t)) := by
  rw [leafLoop_snd, Complex.ofReal_re]

theorem leafLoop_snd_im (t : ℝ) : (leafLoop t).2.im = 0 := by
  rw [leafLoop_snd, Complex.ofReal_im]

theorem norm_leafLoop_snd (t : ℝ) :
    ‖(leafLoop t).2‖ = 10 * expNegInvGlue (1 / 2 - Real.cos t) := by
  rw [leafLoop_snd, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (mul_nonneg (by norm_num) (expNegInvGlue.nonneg _))]

/-- On the arc `cos t ≥ 1/2` the curve runs along the vertical line over `0`. -/
theorem leafLoop_of_half_le_cos {t : ℝ} (h : 1 / 2 ≤ Real.cos t) :
    leafLoop t = (2 * Real.sin t, 0) := by
  rw [leafLoop, expNegInvGlue.zero_of_nonpos (by linarith)]
  simp

theorem leafLoop_periodic : Function.Periodic leafLoop (2 * Real.pi) := by
  intro t
  simp only [leafLoop, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The function `e` takes values above `3/10` on `[1, ∞)`. -/
theorem three_lt_ten_mul_expNegInvGlue {x : ℝ} (hx : 1 ≤ x) : 3 < 10 * expNegInvGlue x := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have h1 : expNegInvGlue x = Real.exp (-x⁻¹) := by
    simp [expNegInvGlue, not_le.2 hx0]
  have h2 : Real.exp (-1) ≤ Real.exp (-x⁻¹) :=
    Real.exp_le_exp.2 (neg_le_neg (inv_le_one_of_one_le₀ hx))
  have h3 : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 := Real.exp_one_lt_d9
  have h5 : 0 < Real.exp (-1) := Real.exp_pos _
  have h6 : 3 / 10 < Real.exp (-1) := by
    by_contra hle
    have hle' : Real.exp (-1) ≤ 3 / 10 := not_lt.1 hle
    have : Real.exp (-1) * Real.exp 1 < 1 := by
      calc Real.exp (-1) * Real.exp 1 ≤ 3 / 10 * Real.exp 1 :=
            mul_le_mul_of_nonneg_right hle' (Real.exp_pos 1).le
        _ < 3 / 10 * 2.7182818286 := by
            apply mul_lt_mul_of_pos_left h4; norm_num
        _ < 1 := by norm_num
    linarith
  rw [h1]
  linarith

/-- The function `e` is injective on the positive reals. -/
theorem eq_of_expNegInvGlue_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : expNegInvGlue x = expNegInvGlue y) : x = y := by
  have h1 : expNegInvGlue x = Real.exp (-x⁻¹) := by
    simp [expNegInvGlue, not_le.2 hx]
  have h2 : expNegInvGlue y = Real.exp (-y⁻¹) := by
    simp [expNegInvGlue, not_le.2 hy]
  rw [h1, h2] at h
  have h3 := Real.exp_injective h
  exact inv_injective (neg_injective h3)

/-- The derivative of `e` at `1/2` does not vanish. -/
theorem deriv_expNegInvGlue_half_ne_zero : deriv expNegInvGlue (1 / 2) ≠ 0 := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹))
      (Real.exp (-(1 / 2 : ℝ)⁻¹) * (- -(((1 / 2 : ℝ)) ^ 2)⁻¹)) (1 / 2) :=
    ((hasDerivAt_inv (by norm_num : (1 / 2 : ℝ) ≠ 0)).neg).exp
  have h2 : expNegInvGlue =ᶠ[nhds (1 / 2 : ℝ)] fun y : ℝ => Real.exp (-y⁻¹) := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    simp [expNegInvGlue, not_le.2 hy]
  have h3 := h1.congr_of_eventuallyEq h2
  rw [h3.deriv, neg_neg]
  positivity

/-- The derivative of the height of `leafLoop`. -/
theorem hasDerivAt_leafLoop_fst (t : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * Real.sin t) (2 * Real.cos t) t :=
  (Real.hasDerivAt_sin t).const_mul 2

/-- The derivative of the plane coordinate of `leafLoop`. -/
theorem hasDerivAt_leafLoop_snd (t : ℝ) :
    HasDerivAt (fun t : ℝ => ((-(10 * expNegInvGlue (1 / 2 - Real.cos t)) : ℝ) : ℂ))
      ((-(10 * (deriv expNegInvGlue (1 / 2 - Real.cos t) * Real.sin t)) : ℝ) : ℂ) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 / 2 - Real.cos t) (Real.sin t) t := by
    have := (Real.hasDerivAt_cos t).const_sub (1 / 2)
    simpa using this
  have h2 : HasDerivAt expNegInvGlue (deriv expNegInvGlue (1 / 2 - Real.cos t))
      (1 / 2 - Real.cos t) :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h3 : HasDerivAt (fun t : ℝ => 10 * expNegInvGlue (1 / 2 - Real.cos t))
      (10 * (deriv expNegInvGlue (1 / 2 - Real.cos t) * Real.sin t)) t := by
    have h4 : HasDerivAt (fun t : ℝ => expNegInvGlue (1 / 2 - Real.cos t))
        (deriv expNegInvGlue (1 / 2 - Real.cos t) * Real.sin t) t :=
      HasDerivAt.comp (h := fun t : ℝ => 1 / 2 - Real.cos t) (h₂ := expNegInvGlue) t h2 h1
    exact h4.const_mul 10
  exact h3.neg.ofReal_comp

/-- The velocity of `leafLoop` does not vanish: where the height turns, the curve moves
sideways. -/
theorem leafLoop_velocity_ne_zero (t : ℝ) :
    2 * Real.cos t ≠ 0 ∨
      ((-(10 * (deriv expNegInvGlue (1 / 2 - Real.cos t) * Real.sin t)) : ℝ) : ℂ) ≠ 0 := by
  by_cases hc : Real.cos t = 0
  · right
    have hs : Real.sin t ≠ 0 := by
      intro hs
      have := Real.sin_sq_add_cos_sq t
      rw [hs, hc] at this
      norm_num at this
    rw [hc, sub_zero, Ne, Complex.ofReal_eq_zero, neg_eq_zero]
    exact mul_ne_zero (by norm_num) (mul_ne_zero deriv_expNegInvGlue_half_ne_zero hs)
  · left
    exact mul_ne_zero two_ne_zero hc

/-- Two parameters with the same point of `leafLoop` differ by a multiple of `2π`. -/
theorem exists_int_of_leafLoop_eq {s t : ℝ} (h : leafLoop s = leafLoop t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h1 : Real.sin s = Real.sin t := by
    have := congrArg Prod.fst h
    rw [leafLoop_fst, leafLoop_fst] at this
    linarith
  have h2 : expNegInvGlue (1 / 2 - Real.cos s) = expNegInvGlue (1 / 2 - Real.cos t) := by
    have := congrArg (fun p : ℝ × ℂ => p.2.re) h
    simp only [leafLoop_snd_re] at this
    linarith
  have h3 : Real.cos s = Real.cos t := by
    by_cases hs : 1 / 2 - Real.cos s ≤ 0
    · have ht : 1 / 2 - Real.cos t ≤ 0 := by
        rw [expNegInvGlue.zero_of_nonpos hs] at h2
        exact expNegInvGlue.zero_iff_nonpos.1 h2.symm
      have e1 := Real.sin_sq_add_cos_sq s
      have e2 := Real.sin_sq_add_cos_sq t
      rw [h1] at e1
      have e3 : Real.cos s ^ 2 = Real.cos t ^ 2 := by linarith
      have hs0 : 0 ≤ Real.cos s := by linarith
      have ht0 : 0 ≤ Real.cos t := by linarith
      exact (sq_eq_sq₀ hs0 ht0).1 e3
    · have hs' : 0 < 1 / 2 - Real.cos s := not_le.1 hs
      have ht' : 0 < 1 / 2 - Real.cos t := by
        by_contra ht
        rw [expNegInvGlue.zero_of_nonpos (not_lt.1 ht)] at h2
        exact (expNegInvGlue.pos_of_pos hs').ne' h2
      have := eq_of_expNegInvGlue_eq hs' ht' h2
      linarith
  have h4 : (s : Real.Angle) = (t : Real.Angle) := Real.Angle.cos_sin_inj h3 h1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h4
  exact ⟨k, by rw [hk]; ring⟩

/-- The curve `leafLoop` meets the chart domain of the first disk-leaf only on the vertical line
over its centre. -/
theorem leafLoop_snd_eq_zero_of_mem {t : ℝ} (h : leafLoop t ∈ diskLeafDomain) :
    (leafLoop t).2 = 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨-, h2, -⟩
  · by_cases hc : 1 / 2 ≤ Real.cos t
    · rw [leafLoop_of_half_le_cos hc]
    · exfalso
      rw [leafLoop_fst, abs_lt] at h1
      rw [norm_leafLoop_snd] at h2
      have e1 := Real.sin_sq_add_cos_sq t
      have hc' : Real.cos t ≤ -(1 / 2) := by
        by_contra hgt
        nlinarith [h1.1, h1.2]
      have := three_lt_ten_mul_expNegInvGlue (x := 1 / 2 - Real.cos t) (by linarith)
      linarith
  · rw [leafLoop_snd_re] at h2
    linarith [expNegInvGlue.nonneg (1 / 2 - Real.cos t)]

/-- The image of `leafLoop` under the half turn does not meet the chart domain of the first
disk-leaf. -/
theorem stdFlip_leafLoop_notMem (t : ℝ) : stdFlip false (leafLoop t) ∉ diskLeafDomain := by
  have hf : stdFlip false (leafLoop t) = ((leafLoop t).1, 26 / 5 - (leafLoop t).2) := by
    simp [stdFlip]
  rw [hf]
  have hre : 26 / 5 ≤ (26 / 5 - (leafLoop t).2 : ℂ).re := by
    rw [Complex.sub_re, leafLoop_snd_re]
    have := expNegInvGlue.nonneg (1 / 2 - Real.cos t)
    norm_num
    linarith
  rintro (⟨-, h2⟩ | ⟨-, -, h3, -⟩)
  · have h4 : (26 / 5 - (leafLoop t).2 : ℂ).re ≤ ‖(26 / 5 - (leafLoop t).2 : ℂ)‖ :=
      Complex.re_le_norm _
    have h5 : ‖(26 / 5 - (leafLoop t).2 : ℂ)‖ < 3 := h2
    linarith
  · have h5 : (26 / 5 - (leafLoop t).2 : ℂ).re < 7 / 2 := h3
    linarith

/-- Every point of height less than `1` in absolute value over `0` lies on `leafLoop`. -/
theorem exists_leafLoop_eq {h : ℝ} (hh : |h| < 1) : ∃ t, leafLoop t = (h, 0) := by
  rw [abs_lt] at hh
  refine ⟨Real.arcsin (h / 2), ?_⟩
  have hs : Real.sin (Real.arcsin (h / 2)) = h / 2 :=
    Real.sin_arcsin (by linarith) (by linarith)
  have hc : 1 / 2 ≤ Real.cos (Real.arcsin (h / 2)) := by
    have h0 : 0 ≤ Real.cos (Real.arcsin (h / 2)) := Real.cos_arcsin_nonneg _
    have e1 := Real.sin_sq_add_cos_sq (Real.arcsin (h / 2))
    rw [hs] at e1
    by_contra hlt
    nlinarith [hh.1, hh.2]
  rw [leafLoop_of_half_le_cos hc, hs, mul_div_cancel₀ h two_ne_zero]

theorem contDiff_leafLoop : ContDiff ℝ ∞ leafLoop := by
  refine (contDiff_const.mul Real.contDiff_sin).prodMk ?_
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub Real.contDiff_cos))).neg

theorem stdFlip_false_apply (p : ℝ × ℂ) : stdFlip false p = (p.1, 26 / 5 - p.2) := by
  simp [stdFlip]

theorem stdFlip_false_involutive (p : ℝ × ℂ) : stdFlip false (stdFlip false p) = p := by
  rw [stdFlip_false_apply, stdFlip_false_apply]
  simp

/-- The link of the two loops through the disk-leaves of the standard edge: the curve `leafLoop`
and its image under the half turn `stdFlip false`. -/
def leafLoops : Knot.Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) 2 where
  toFun j t := if j = 0 then leafLoop t else stdFlip false (leafLoop t)
  contMDiff' j := by
    rw [contMDiff_iff_contDiff]
    by_cases hj : j = 0
    · simp only [hj, if_true]
      exact contDiff_leafLoop
    · simp only [hj, if_false, stdFlip_false_apply]
      exact contDiff_leafLoop.fst.prodMk (contDiff_const.sub contDiff_leafLoop.snd)
  periodic' j t := by
    show (if j = 0 then leafLoop (t + 2 * Real.pi) else stdFlip false (leafLoop (t + 2 * Real.pi)))
      = if j = 0 then leafLoop t else stdFlip false (leafLoop t)
    rw [leafLoop_periodic t]
  mfderiv_ne_zero' j t := by
    rw [mfderiv_eq_fderiv]
    have key : ∀ (g : ℝ → ℝ × ℂ) (v : ℝ × ℂ), HasDerivAt g v t → v ≠ 0 → fderiv ℝ g t ≠ 0 := by
      intro g v hg hv h0
      have h1 := hg.hasFDerivAt.fderiv
      rw [h0] at h1
      apply hv
      have h2 := congrArg (fun L : ℝ →L[ℝ] ℝ × ℂ => L 1) h1
      simpa using h2.symm
    have hX := hasDerivAt_leafLoop_fst t
    have hZ := hasDerivAt_leafLoop_snd t
    have hv := leafLoop_velocity_ne_zero t
    by_cases hj : j = 0
    · simp only [hj, if_true]
      refine key _ _ (hX.prodMk hZ) ?_
      intro h0
      rw [Prod.mk_eq_zero] at h0
      rcases hv with hv | hv
      · exact hv h0.1
      · exact hv h0.2
    · simp only [hj, if_false, stdFlip_false_apply]
      refine key _ _ (HasDerivAt.prodMk hX (hZ.const_sub (26 / 5))) ?_
      intro h0
      rw [Prod.mk_eq_zero] at h0
      rcases hv with hv | hv
      · exact hv h0.1
      · exact hv (neg_eq_zero.1 h0.2)
  injective' i j s t h := by
    have hre : ∀ u, 26 / 5 ≤ (stdFlip false (leafLoop u)).2.re := by
      intro u
      rw [stdFlip_false_apply]
      show 26 / 5 ≤ (26 / 5 - (leafLoop u).2 : ℂ).re
      rw [Complex.sub_re, leafLoop_snd_re]
      have := expNegInvGlue.nonneg (1 / 2 - Real.cos u)
      norm_num
      linarith
    have hre' : ∀ u, (leafLoop u).2.re ≤ 0 := by
      intro u
      rw [leafLoop_snd_re]
      linarith [expNegInvGlue.nonneg (1 / 2 - Real.cos u)]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · simp only [hi, hj, if_true] at h
      exact ⟨hi.trans hj.symm, exists_int_of_leafLoop_eq h⟩
    · simp only [hi, hj, if_true, if_false] at h
      have : (leafLoop s).2.re = (stdFlip false (leafLoop t)).2.re :=
        congrArg (fun p : ℝ × ℂ => p.2.re) h
      linarith [hre t, hre' s]
    · simp only [hi, hj, if_true, if_false] at h
      have : (stdFlip false (leafLoop s)).2.re = (leafLoop t).2.re :=
        congrArg (fun p : ℝ × ℂ => p.2.re) h
      linarith [hre s, hre' t]
    · simp only [hi, hj, if_false] at h
      have h' := congrArg (stdFlip false) h
      rw [stdFlip_false_involutive, stdFlip_false_involutive] at h'
      refine ⟨?_, exists_int_of_leafLoop_eq h'⟩
      omega

theorem leafLoops_zero (t : ℝ) : leafLoops 0 t = leafLoop t := rfl

theorem leafLoops_one (t : ℝ) : leafLoops 1 t = stdFlip false (leafLoop t) := rfl

/-- The half turn of the standard edge maps the link `leafLoops` onto itself. -/
theorem stdFlip_mem_carrier_leafLoops {p : ℝ × ℂ} (hp : p ∈ leafLoops.carrier) :
    stdFlip false p ∈ leafLoops.carrier := by
  obtain ⟨j, t, rfl⟩ : ∃ j t, leafLoops j t = p := by
    simpa [Knot.Link.carrier] using hp
  by_cases hj : j = 0
  · subst hj
    exact Set.mem_iUnion.2 ⟨1, t, rfl⟩
  · obtain rfl : j = 1 := by omega
    refine Set.mem_iUnion.2 ⟨0, t, ?_⟩
    rw [leafLoops_one, stdFlip_false_involutive]
    rfl

/-- The link `leafLoops` meets the chart domain of the first disk-leaf of the standard edge
exactly in the vertical segment over the centre `0`. -/
theorem mem_carrier_leafLoops_iff {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    p ∈ leafLoops.carrier ↔ p.2 = 0 := by
  constructor
  · intro h
    obtain ⟨j, t, rfl⟩ : ∃ j t, leafLoops j t = p := by
      simpa [Knot.Link.carrier] using h
    by_cases hj : j = 0
    · subst hj
      exact leafLoop_snd_eq_zero_of_mem hp
    · obtain rfl : j = 1 := by omega
      exact absurd hp (stdFlip_leafLoop_notMem t)
  · intro h
    have hh : |p.1| < 1 := by
      rcases hp with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exact h1
    obtain ⟨t, ht⟩ := exists_leafLoop_eq hh
    refine Set.mem_iUnion.2 ⟨0, t, ?_⟩
    show leafLoop t = p
    rw [ht]
    exact Prod.ext rfl h.symm

/-- The link `leafLoops` meets the chart domain of the second disk-leaf of the standard edge, the
image of `diskLeafDomain` under the half turn, exactly in the vertical segment over its centre
`26/5`. -/
theorem stdFlip_mem_carrier_leafLoops_iff {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    stdFlip false p ∈ leafLoops.carrier ↔ p.2 = 0 := by
  rw [← mem_carrier_leafLoops_iff hp]
  constructor
  · intro h
    have := stdFlip_mem_carrier_leafLoops h
    rwa [stdFlip_false_involutive] at this
  · exact stdFlip_mem_carrier_leafLoops

end Clasper
