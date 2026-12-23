import Canon.BorderedFloer.DecoratedCurve
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Separation.Lemmas

/-!
# The angle of the velocity of an immersed closed curve

The velocity of an immersed closed curve has a smooth angle, which grows over a period by `2π`
times an integer, the turning of the curve.

## Main definitions

* `BorderedFloer.RegularHomotopy.rotate`: rotations of the plane.
* `BorderedFloer.RegularHomotopy.HasTurning`: curves with a given turning.

## Main results

* `BorderedFloer.RegularHomotopy.exists_hasTurning`: every immersed closed curve has a turning.
* `BorderedFloer.RegularHomotopy.hasTurning_unique`: it has only one.
-/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace BorderedFloer.RegularHomotopy

/-- The rotation of the plane by an angle. -/
def rotate (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 * Real.cos θ - v.2 * Real.sin θ, v.1 * Real.sin θ + v.2 * Real.cos θ)

/-- A rotation is additive. -/
theorem rotate_add (θ : ℝ) (v w : ℝ × ℝ) : rotate θ (v + w) = rotate θ v + rotate θ w := by
  simp [rotate]
  constructor <;> ring

/-- A rotation commutes with multiplication by a number. -/
theorem rotate_smul (θ c : ℝ) (v : ℝ × ℝ) : rotate θ (c • v) = c • rotate θ v := by
  simp [rotate]
  constructor <;> ring

/-- A rotation followed by the opposite one is the identity. -/
theorem rotate_neg_rotate (θ : ℝ) (v : ℝ × ℝ) : rotate (-θ) (rotate θ v) = v := by
  have := Real.sin_sq_add_cos_sq θ
  simp only [rotate, Real.cos_neg, Real.sin_neg]
  refine Prod.ext ?_ ?_
  · linear_combination v.1 * this
  · linear_combination v.2 * this

/-- A rotation at most doubles the supremum norm. -/
theorem norm_rotate_le (θ : ℝ) (v : ℝ × ℝ) : ‖rotate θ v‖ ≤ 2 * ‖v‖ := by
  have h1 : |v.1| ≤ ‖v‖ := norm_fst_le v
  have h2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  have h3 := Real.abs_cos_le_one θ
  have h4 := Real.abs_sin_le_one θ
  simp only [rotate, Prod.norm_def, Real.norm_eq_abs] at h1 h2 ⊢
  have b : ∀ x y : ℝ, |y| ≤ 1 → |x * y| ≤ |x| := fun x y hy => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) hy
  refine max_le ?_ ?_
  · calc _ ≤ |v.1 * Real.cos θ| + |v.2 * Real.sin θ| := abs_sub _ _
      _ ≤ _ := by linarith [b v.1 _ h3, b v.2 _ h4]
  · calc _ ≤ |v.1 * Real.sin θ| + |v.2 * Real.cos θ| := abs_add_le _ _
      _ ≤ _ := by linarith [b v.1 _ h4, b v.2 _ h3]

/-- A rotation at most halves the supremum norm. -/
theorem norm_le_two_mul_norm_rotate (θ : ℝ) (v : ℝ × ℝ) : ‖v‖ ≤ 2 * ‖rotate θ v‖ :=
  le_of_eq_of_le (by rw [rotate_neg_rotate]) (norm_rotate_le (-θ) (rotate θ v))

/-- A rotation by a smooth angle of a smooth vector. -/
theorem hasDerivAt_rotate {θ : ℝ → ℝ} {v : ℝ → ℝ × ℝ} {θ' : ℝ} {v' : ℝ × ℝ} {t : ℝ}
    (hθ : HasDerivAt θ θ' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => rotate (θ s) (v s))
      (rotate (θ t) v' + θ' • rotate (θ t) (-(v t).2, (v t).1)) t := by
  have h1 : HasDerivAt (fun s => (v s).1) v'.1 t := hv.hasFDerivAt.fst.hasDerivAt.congr_deriv
    (by simp)
  have h2 : HasDerivAt (fun s => (v s).2) v'.2 t := hv.hasFDerivAt.snd.hasDerivAt.congr_deriv
    (by simp)
  have ha : HasDerivAt (fun s => (v s).1 * Real.cos (θ s) - (v s).2 * Real.sin (θ s)) _ t :=
    (h1.mul hθ.cos).sub (h2.mul hθ.sin)
  have hb : HasDerivAt (fun s => (v s).1 * Real.sin (θ s) + (v s).2 * Real.cos (θ s)) _ t :=
    (h1.mul hθ.sin).add (h2.mul hθ.cos)
  have h : HasDerivAt (fun s => rotate (θ s) (v s)) _ t := HasDerivAt.prodMk ha hb
  refine h.congr_deriv ?_
  simp [rotate, Prod.ext_iff]
  constructor <;> ring

/-- Rotation is continuous in the angle and the vector together. -/
theorem continuous_rotate : Continuous fun p : ℝ × (ℝ × ℝ) => rotate p.1 p.2 := by
  unfold rotate
  fun_prop

/-- The curve turns `m` times: its velocity has a smooth angle that grows by `2πm` over a
period. -/
def HasTurning (γ : ℝ → ℝ × ℝ) (m : ℤ) : Prop :=
  ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ t, ∃ a : ℝ, 0 < a ∧ deriv γ t = rotate (θ t) (a, 0)) ∧
    ∀ t, θ (t + 1) = θ t + 2 * Real.pi * m

/-- The velocity of a closed curve is periodic. -/
theorem deriv_add_one {γ : ℝ → ℝ × ℝ} {p : ℤ × ℤ} (hp : ∀ t, γ (t + 1) = γ t + latticePoint p)
    (t : ℝ) : deriv γ (t + 1) = deriv γ t := by
  rw [← deriv_comp_add_const, show (fun s => γ (s + 1)) = fun s => γ s + latticePoint p from
    funext hp, deriv_add_const]

/-- An angle is unique up to a constant multiple of `2π`. -/
theorem angle_sub_eq {θ θ' : ℝ → ℝ} (hθ : Continuous θ) (hθ' : Continuous θ')
    (h : ∀ t, ∃ a a' : ℝ, 0 < a ∧ 0 < a' ∧ rotate (θ t) (a, 0) = rotate (θ' t) (a', 0)) (s t : ℝ) :
    θ s - θ' s = θ t - θ' t := by
  have hr : ∀ t, θ t - θ' t ∈ range fun n : ℤ => (n : ℝ) * (2 * Real.pi) := fun t => by
    obtain ⟨a, a', ha, ha', e⟩ := h t
    simp [rotate, Prod.ext_iff] at e
    have hcos : a * Real.cos (θ t - θ' t) = a' := by
      rw [Real.cos_sub]
      linear_combination Real.cos (θ' t) * e.1 + Real.sin (θ' t) * e.2 +
        a' * Real.sin_sq_add_cos_sq (θ' t)
    have hsin : a * Real.sin (θ t - θ' t) = 0 := by
      rw [Real.sin_sub]
      linear_combination Real.cos (θ' t) * e.2 - Real.sin (θ' t) * e.1
    have hs := (mul_eq_zero.1 hsin).resolve_left ha.ne'
    have hc : Real.cos (θ t - θ' t) = 1 := by
      rcases Real.sin_eq_zero_iff_cos_eq.1 hs with hc | hc
      · exact hc
      · rw [hc] at hcos; linarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc
    exact ⟨n, hn⟩
  have hss := ((countable_range _).mono (range_subset_iff.2 hr)).isTotallyDisconnected _ subset_rfl
    (isPreconnected_range (hθ.sub hθ'))
  exact hss (mem_range_self s) (mem_range_self t)

/-- An immersed curve has at most one turning. -/
theorem hasTurning_unique {γ : ℝ → ℝ × ℝ} {m m' : ℤ} (h : HasTurning γ m) (h' : HasTurning γ m') :
    m = m' := by
  obtain ⟨θ, hθ, hv, hp⟩ := h
  obtain ⟨θ', hθ', hv', hp'⟩ := h'
  have e := angle_sub_eq hθ.continuous hθ'.continuous (fun t => by
    obtain ⟨a, ha, e⟩ := hv t
    obtain ⟨a', ha', e'⟩ := hv' t
    exact ⟨a, a', ha, ha', e.symm.trans e'⟩) 1 0
  have e1 := hp 0
  have e1' := hp' 0
  rw [zero_add] at e1 e1'
  rw [e1, e1'] at e
  have h2 : (2 * Real.pi) * ((m : ℝ) - m') = 0 := by linarith
  have h3 := (mul_eq_zero.1 h2).resolve_left (by positivity)
  exact_mod_cast sub_eq_zero.1 h3

/-- Every smooth curve with a periodic velocity that never vanishes has a turning. -/
theorem exists_hasTurning_of_periodic {γ : ℝ → ℝ × ℝ} (hsm : ContDiff ℝ ∞ γ)
    (hne : ∀ t, deriv γ t ≠ 0) (hper : ∀ t, deriv γ (t + 1) = deriv γ t) :
    ∃ m, HasTurning γ m := by
  let v : ℝ → ℂ := fun t => Complex.equivRealProdCLM.symm (deriv γ t)
  have hv : ContDiff ℝ ∞ v :=
    Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_infty_iff_deriv.1 hsm).2
  have hv0 : ∀ t, v t ≠ 0 := fun t e => hne t (by simpa [v] using e)
  have hvper : ∀ t, v (t + 1) = v t := fun t => by simp only [v, hper]
  have hq : ContDiff ℝ ∞ fun t => deriv v t / v t := by
    have : ContDiff ℝ ∞ fun t => deriv v t * (v t)⁻¹ :=
      (contDiff_infty_iff_deriv.1 hv).2.mul (hv.inv hv0)
    exact this
  let L : ℝ → ℂ := fun t => Complex.log (v 0) + ∫ s in (0 : ℝ)..t, deriv v s / v s
  have hL : ∀ t, HasDerivAt L (deriv v t / v t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hq.continuous.intervalIntegrable _ _)
      hq.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hq.continuous.continuousAt).const_add _
  have hconst : ∀ t, v t * Complex.exp (-L t) = 1 := by
    have hd : ∀ t, HasDerivAt (fun s => v s * Complex.exp (-L s)) 0 t := fun t => by
      refine (((hv.differentiable (by simp)).differentiableAt.hasDerivAt).mul
        ((hL t).neg.cexp)).congr_deriv ?_
      have := hv0 t
      simp only [Pi.neg_apply]
      field_simp
      ring
    intro t
    rw [is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0]
    simp [L, Complex.exp_neg, Complex.exp_log (hv0 0), hv0 0]
  have hexp : ∀ t, Complex.exp (L t) = v t := fun t => by
    have := hconst t
    rw [Complex.exp_neg, mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero _), one_mul] at this
    exact this.symm
  have hLs : ContDiff ℝ ∞ L := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun t => (hL t).differentiableAt,
      by rw [show deriv L = _ from funext fun t => (hL t).deriv]; exact hq⟩
  have hshift : ∀ t, L (t + 1) - L t = L 1 - L 0 := fun t => by
    have hd : ∀ t, HasDerivAt (fun s => L (s + 1) - L s) 0 t := fun t => by
      have e : deriv v (t + 1) = deriv v t := by
        rw [← deriv_comp_add_const, funext hvper]
      refine ((hL (t + 1)).comp_add_const.sub (hL t)).congr_deriv ?_
      rw [e, hvper, sub_self]
    simpa using is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, L 1 - L 0 = m * (2 * Real.pi * Complex.I) := by
    refine Complex.exp_eq_one_iff.1 ?_
    rw [Complex.exp_sub, hexp, hexp, show v 1 = v 0 by simpa using hvper 0]
    exact div_self (hv0 0)
  refine ⟨m, fun t => (L t).im, Complex.imCLM.contDiff.comp hLs, fun t => ?_, fun t => ?_⟩
  · refine ⟨Real.exp (L t).re, Real.exp_pos _, ?_⟩
    have h1 : (v t).re = (deriv γ t).1 := by simp [v]
    have h2 : (v t).im = (deriv γ t).2 := by simp [v]
    rw [← hexp, Complex.exp_re] at h1
    rw [← hexp, Complex.exp_im] at h2
    simp [rotate, Prod.ext_iff, ← h1, ← h2]
  · have := congrArg Complex.im ((hshift t).trans hm)
    simp at this
    linarith

/-- Every immersed closed curve has a turning. -/
theorem exists_hasTurning {γ : ℝ → ℝ × ℝ} (h : IsImmersedCurve γ) : ∃ m, HasTurning γ m := by
  obtain ⟨⟨-, ⟨p, hp⟩, -⟩, hsm, hne⟩ := h
  exact exists_hasTurning_of_periodic hsm hne (deriv_add_one hp)

end BorderedFloer.RegularHomotopy
