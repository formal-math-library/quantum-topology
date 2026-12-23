/-
A rotation of the plane, depending on the height only, that untwists an odd loop.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Untwisting an odd loop by a rotation depending on the height

Let `d : ℝ → ℂ` be a continuous odd `2π`-periodic function that vanishes only at the multiples of
`π`, with non-zero derivatives at `0` and at `π`.  The two arcs `s ↦ d s` and `s ↦ d (-s) = -d s`,
`0 < s < π`, are opposite to each other, and the quotient `d s / sin s` extends to a continuous
nowhere vanishing function on `[0, π]`; it may wind around the origin.  This file shows that a
rotation of the plane by an angle that is a polynomial in the height `cos s` turns `d` into a loop
with `d s / sin s` in the open right half plane.

## Main results

* `Complex.exists_continuous_log_real`: a continuous nowhere vanishing complex function on the real
  line has a continuous logarithm.
* `Complex.exists_contDiff_rotation_of_odd`: the rotation angle, as a smooth function of the height.
-/

open scoped Real ContDiff

namespace Complex

/-- A continuous nowhere vanishing complex function on the real line has a continuous
logarithm. -/
theorem exists_continuous_log_real {w : ℝ → ℂ} (hw : Continuous w) (hne : ∀ s, w s ≠ 0) :
    ∃ F : ℝ → ℂ, Continuous F ∧ ∀ s, Complex.exp (F s) = w s := by
  have hbase : Complex.exp (Complex.log (w 0)) = (⟨w, hw⟩ : C(ℝ, ℂ)) 0 := Complex.exp_log (hne _)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts (⟨w, hw⟩ : C(ℝ, ℂ))
      (a₀ := (0 : ℝ)) (e₀ := Complex.log (w 0)) hbase (fun a => by simpa using hne a)
  exact ⟨F, F.continuous, fun s => congrFun hF s⟩

/-- The function `sinc` does not vanish at distance less than `π` from the origin. -/
theorem sinc_sub_ne_zero {c s : ℝ} (hs : |s - c| < π) : Real.sinc (s - c) ≠ 0 := by
  by_cases h : s - c = 0
  · rw [h, Real.sinc_zero]; exact one_ne_zero
  · rw [Real.sinc_of_ne_zero h]
    refine div_ne_zero ?_ h
    rw [abs_lt] at hs
    rcases lt_or_gt_of_ne h with h' | h'
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt h' hs.1).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi h' hs.2).ne'

/-- For a function `d` differentiable at `c`, the quotient of the difference quotient of `d` at `c`
by `sinc (s - c)` is continuous at every point of continuity of `d` at distance less than `π` from
`c`. -/
theorem continuousAt_dslope_div_sinc {d : ℝ → ℂ} {c s : ℝ} (hd : ContinuousAt d s)
    (hdiff : DifferentiableAt ℝ d c) (hs : |s - c| < π) :
    ContinuousAt (fun s => dslope d c s / (Real.sinc (s - c) : ℂ)) s := by
  have h1 : ContinuousAt (dslope d c) s := by
    by_cases h : s = c
    · subst h
      exact continuousAt_dslope_same.2 hdiff
    · exact (continuousAt_dslope_of_ne h).2 hd
  have h2 : ContinuousAt (fun s => (Real.sinc (s - c) : ℂ)) s := by
    have : Continuous fun s : ℝ => (Real.sinc (s - c) : ℂ) := by fun_prop
    exact this.continuousAt
  refine h1.div h2 ?_
  exact_mod_cast sinc_sub_ne_zero hs

/-- Away from a zero `c` of `d`, the quotient of the difference quotient of `d` at `c` by
`sinc (s - c)` is `d s / sin (s - c)`. -/
theorem dslope_div_sinc_of_ne {d : ℝ → ℂ} {c s : ℝ} (hc : d c = 0) (hs : s ≠ c) :
    dslope d c s / (Real.sinc (s - c) : ℂ) = d s / (Real.sin (s - c) : ℂ) := by
  have h : s - c ≠ 0 := sub_ne_zero.2 hs
  rw [dslope_of_ne _ hs, slope_def_module, hc, sub_zero, Real.sinc_of_ne_zero h]
  have h' : ((s : ℂ) - (c : ℂ)) ≠ 0 := by exact_mod_cast h
  rw [Complex.real_smul]
  push_cast
  rw [div_div_eq_mul_div, mul_assoc, mul_comm (d s), ← mul_assoc, inv_mul_cancel₀ h', one_mul]


/-- **Untwisting an odd loop.**  Let `d : ℝ → ℂ` be continuous, odd and `2π`-periodic, non-zero
wherever `sin s ≠ 0`, with non-zero derivatives `a` at `0` and `a'` at `π`.  Then there is a smooth
function `Θ` of the height `cos s` such that the rotated loop `s ↦ exp (i Θ (cos s)) * d s` lies
strictly on the side of `sin s`: its product with `sin s` has positive real part whenever
`sin s ≠ 0`, and its derivatives `exp (i Θ 1) * a` at `0` and `exp (i Θ (-1)) * a'` at `π` have
positive and negative real part. -/
theorem exists_contDiff_rotation_of_odd {d : ℝ → ℂ} (hd : Continuous d)
    (hodd : ∀ s, d (-s) = -d s) (hper : Function.Periodic d (2 * π))
    (hne : ∀ s, Real.sin s ≠ 0 → d s ≠ 0) {a a' : ℂ} (ha : HasDerivAt d a 0)
    (ha' : HasDerivAt d a' π) (ha0 : a ≠ 0) (ha'0 : a' ≠ 0) :
    ∃ Θ : ℝ → ℝ, ContDiff ℝ ∞ Θ ∧
      (∀ s, Real.sin s ≠ 0 →
        0 < ((Real.sin s : ℂ) * (Complex.exp (Θ (Real.cos s) * I) * d s)).re) ∧
      0 < (Complex.exp (Θ 1 * I) * a).re ∧ (Complex.exp (Θ (-1) * I) * a').re < 0 := by
  have hd0 : d 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    exact self_eq_neg.1 h
  have hdπ : d π = 0 := by
    have h1 : d π = d (-π) := by
      have h := hper (-π)
      rw [show -π + 2 * π = π by ring] at h
      exact h
    rw [hodd] at h1
    exact self_eq_neg.1 h1
  -- the two local forms of the quotient `d / sin`
  set w₀ : ℝ → ℂ := fun s => dslope d 0 s / (Real.sinc (s - 0) : ℂ) with hw₀
  set w₁ : ℝ → ℂ := fun s => -(dslope d π s / (Real.sinc (s - π) : ℂ)) with hw₁
  have e₀ : ∀ s, s ≠ 0 → w₀ s = d s / (Real.sin s : ℂ) := by
    intro s hs
    simp only [hw₀]
    rw [dslope_div_sinc_of_ne hd0 hs, sub_zero]
  have e₁ : ∀ s, s ≠ π → w₁ s = d s / (Real.sin s : ℂ) := by
    intro s hs
    simp only [hw₁]
    rw [dslope_div_sinc_of_ne hdπ hs, Real.sin_sub_pi]
    push_cast
    rw [div_neg, neg_neg]
  have v₀ : w₀ 0 = a := by
    simp only [hw₀]
    rw [dslope_same, ha.deriv, sub_zero, Real.sinc_zero]
    simp
  have v₁ : w₁ π = -a' := by
    simp only [hw₁]
    rw [dslope_same, ha'.deriv, sub_self, Real.sinc_zero]
    simp
  have c₀ : ∀ s, |s| < π → ContinuousAt w₀ s := by
    intro s hs
    exact continuousAt_dslope_div_sinc hd.continuousAt ha.differentiableAt (by simpa using hs)
  have c₁ : ∀ s, |s - π| < π → ContinuousAt w₁ s := by
    intro s hs
    exact (continuousAt_dslope_div_sinc hd.continuousAt ha'.differentiableAt hs).neg
  set w : ℝ → ℂ := fun s => if s < π then w₀ s else w₁ s with hw
  have hwc : ContinuousOn w (Set.Icc 0 π) := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_or_eq_of_le hs.2 with h | h
    · have h1 : w =ᶠ[nhds s] w₀ := by
        filter_upwards [Iio_mem_nhds h] with t ht
        simp only [hw, if_pos (Set.mem_Iio.1 ht)]
      refine (c₀ s ?_).congr h1.symm
      rw [abs_lt]
      exact ⟨by linarith [hs.1, Real.pi_pos], h⟩
    · have h1 : w =ᶠ[nhds s] w₁ := by
        have hpos : (0 : ℝ) < s := by rw [h]; exact Real.pi_pos
        filter_upwards [Ioi_mem_nhds hpos] with t ht
        simp only [hw]
        split_ifs with htπ
        · rw [e₀ t (Set.mem_Ioi.1 ht).ne', e₁ t htπ.ne]
        · rfl
      refine (c₁ s ?_).congr h1.symm
      rw [h, sub_self, abs_zero]
      exact Real.pi_pos
  have hwne : ∀ s ∈ Set.Icc (0 : ℝ) π, w s ≠ 0 := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with h | h
    · simp only [hw, if_pos h]
      rcases lt_or_eq_of_le hs.1 with h0 | h0
      · rw [e₀ s h0.ne']
        have hsin : Real.sin s ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 h).ne'
        exact div_ne_zero (hne s hsin) (by exact_mod_cast hsin)
      · rw [← h0, v₀]
        exact ha0
    · simp only [hw, h, lt_irrefl, if_false, v₁]
      exact neg_ne_zero.2 ha'0
  -- extend to the whole line and take a continuous logarithm
  have hclamp : Continuous fun s : ℝ => max 0 (min π s) := by fun_prop
  have hmem : ∀ s : ℝ, max 0 (min π s) ∈ Set.Icc (0 : ℝ) π := fun s =>
    ⟨le_max_left _ _, max_le Real.pi_pos.le (min_le_left _ _)⟩
  obtain ⟨F, hF, hFw⟩ := exists_continuous_log_real (w := fun s => w (max 0 (min π s)))
    (hwc.comp_continuous hclamp hmem) (fun s => hwne _ (hmem s))
  have hFw' : ∀ s ∈ Set.Icc (0 : ℝ) π, Complex.exp (F s) = w s := by
    intro s hs
    have h := hFw s
    rwa [min_eq_right hs.2, max_eq_right hs.1] at h
  -- approximate the angle by a polynomial in the height
  have hf : ContinuousOn (fun z : ℝ => -(F (Real.arccos z)).im) (Set.Icc (-1) 1) := by
    have : Continuous fun z : ℝ => -(F (Real.arccos z)).im :=
      (Complex.continuous_im.comp (hF.comp Real.continuous_arccos)).neg
    exact this.continuousOn
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 _ hf 1 one_pos
  have key : ∀ s ∈ Set.Icc (0 : ℝ) π,
      0 < (Complex.exp ((p.eval (Real.cos s) : ℝ) * I) * w s).re := by
    intro s hs
    have h1 := hp (Real.cos s) ⟨Real.neg_one_le_cos s, Real.cos_le_one s⟩
    simp only [Real.arccos_cos hs.1 hs.2, sub_neg_eq_add] at h1
    rw [← hFw' s hs, ← Complex.exp_add, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h2 : ((p.eval (Real.cos s) : ℝ) * I + F s).im = p.eval (Real.cos s) + (F s).im := by
      simp
    rw [h2]
    rw [abs_lt] at h1
    constructor <;> linarith [Real.two_le_pi]
  refine ⟨fun z => p.eval z, ?_, ?_, ?_, ?_⟩
  · simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) p ∞)
  · intro s hs
    -- reduce to the parameter in `(0, π)` with the same height
    set s' := Real.arccos (Real.cos s) with hs'
    have hcos : Real.cos s' = Real.cos s :=
      Real.cos_arccos (Real.neg_one_le_cos s) (Real.cos_le_one s)
    have hs'mem : s' ∈ Set.Icc (0 : ℝ) π := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hsin' : Real.sin s' ≠ 0 := by
      intro h0
      have h1 := Real.sin_sq_add_cos_sq s'
      have h2 := Real.sin_sq_add_cos_sq s
      rw [hcos, h0] at h1
      have : Real.sin s ^ 2 = 0 := by nlinarith
      exact hs (pow_eq_zero_iff (two_ne_zero) |>.1 this)
    have h0 : s' ≠ 0 := by
      intro h
      rw [h, Real.sin_zero] at hsin'
      exact hsin' rfl
    have hπ : s' < π := by
      refine lt_of_le_of_ne hs'mem.2 ?_
      intro h
      rw [h, Real.sin_pi] at hsin'
      exact hsin' rfl
    have hrel : (Real.sin s : ℂ) * d s = (Real.sin s' : ℂ) * d s' := by
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 hcos.symm
      · have e1 : d s' = d s := by
          rw [hk, show 2 * (k : ℝ) * π + s = s + k * (2 * π) by ring]
          exact (hper.int_mul k) s
        have e2 : Real.sin s' = Real.sin s := by
          rw [hk, show 2 * (k : ℝ) * π + s = s + k * (2 * π) by ring]
          exact Real.sin_add_int_mul_two_pi s k
        rw [e1, e2]
      · have e1 : d s' = -d s := by
          rw [hk, show 2 * (k : ℝ) * π - s = -s + k * (2 * π) by ring, (hper.int_mul k) (-s), hodd]
        have e2 : Real.sin s' = -Real.sin s := by
          rw [hk, show 2 * (k : ℝ) * π - s = -s + k * (2 * π) by ring,
            Real.sin_add_int_mul_two_pi, Real.sin_neg]
        rw [e1, e2]
        push_cast
        ring
    have hw' : w s' = d s' / (Real.sin s' : ℂ) := by
      simp only [hw, if_pos hπ]
      exact e₀ s' h0
    have hk := key s' hs'mem
    rw [hcos, hw'] at hk
    have hsinC : (Real.sin s' : ℂ) ≠ 0 := by exact_mod_cast hsin'
    have e3 : (Real.sin s : ℂ) * (Complex.exp ((p.eval (Real.cos s) : ℝ) * I) * d s) =
        ((Real.sin s' ^ 2 : ℝ) : ℂ) *
          (Complex.exp ((p.eval (Real.cos s) : ℝ) * I) * (d s' / (Real.sin s' : ℂ))) := by
      rw [mul_left_comm, hrel]
      push_cast
      field_simp
    rw [e3, Complex.re_ofReal_mul]
    exact mul_pos (by positivity) hk
  · have hk := key 0 ⟨le_rfl, Real.pi_pos.le⟩
    have hw0 : w 0 = a := by
      simp only [hw, if_pos Real.pi_pos]
      exact v₀
    rwa [Real.cos_zero, hw0] at hk
  · have hk := key π ⟨Real.pi_pos.le, le_rfl⟩
    have hwπ : w π = -a' := by
      simp only [hw, lt_irrefl, if_false]
      exact v₁
    rw [Real.cos_pi, hwπ, mul_neg, Complex.neg_re] at hk
    linarith

end Complex
