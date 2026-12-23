import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.PlanePull
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The horseshoe

For heights `a < b` put `z = 2 (y - b) / (b - a)`.  The map of the plane
`(x, y) ↦ (-z e^{x/2}, a + (b - a) (1 - log (z² + e^{-x})))` takes the band between `a` and `b`
back to a band bent into a horseshoe on `-1 < x` between the heights `a` and `2 b - a`.
Compressing `x` into `(3, 4)` cuts the horseshoe at the height `b` into two straight legs; the
lower one moves linearly to the band itself.

## Main definitions

* `CobordismProgram.Delooping.bendMap`: bending, with compression at the time one.
* `CobordismProgram.Delooping.straightenMap`: straightening the lower leg.

## Main results

* `CobordismProgram.Delooping.isPlaneChange_bendMap`, `isPlaneChange_straightenMap`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Delooping

/-- A diffeomorphism of the line onto the interval between `3` and `4`. -/
def squeezeLine (x : ℝ) : ℝ := 7 / 2 + Real.arctan x / Real.pi

/-- The line compressed into the interval by the amount `c`. -/
def compressLine (c x : ℝ) : ℝ := (1 - c) * x + c * squeezeLine x

/-- The squeezed line lies in `(3, 4)`. -/
theorem squeezeLine_mem (x : ℝ) : squeezeLine x ∈ Ioo 3 4 := by
  have hπ := Real.pi_pos
  have h₁ : -(1 / 2) < Real.arctan x / Real.pi := by
    rw [lt_div_iff₀ hπ]
    linarith [Real.neg_pi_div_two_lt_arctan x]
  have h₂ : Real.arctan x / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hπ]
    linarith [Real.arctan_lt_pi_div_two x]
  exact ⟨by unfold squeezeLine; linarith, by unfold squeezeLine; linarith⟩

/-- The squeeze of the line is smooth. -/
theorem contDiff_squeezeLine : ContDiff ℝ ∞ squeezeLine :=
  contDiff_const.add (Real.contDiff_arctan.div_const _)

/-- The derivative of the squeeze of the line. -/
theorem hasDerivAt_squeezeLine (x : ℝ) :
    HasDerivAt squeezeLine (1 / (1 + x ^ 2) / Real.pi) x :=
  ((Real.hasDerivAt_arctan x).div_const _).const_add _

/-- The derivative of the compression of the line. -/
theorem hasDerivAt_compressLine (c x : ℝ) :
    HasDerivAt (compressLine c) (1 - c + c * (1 / (1 + x ^ 2) / Real.pi)) x := by
  have h := ((hasDerivAt_id x).const_mul (1 - c)).add ((hasDerivAt_squeezeLine x).const_mul c)
  rw [mul_one] at h
  exact h

/-- The compression of the line has positive derivative. -/
theorem compressLine_deriv_pos {c : ℝ} (hc : c ∈ Icc 0 1) (x : ℝ) :
    0 < 1 - c + c * (1 / (1 + x ^ 2) / Real.pi) := by
  have hk : 0 < 1 / (1 + x ^ 2) / Real.pi := by positivity
  rcases hc.1.eq_or_lt with h | h
  · simp [← h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hc.2) (mul_pos h hk)

variable (a b : ℝ)

/-- The height above `b`, with `a` put at `-2`. -/
def legHeight (y : ℝ) : ℝ := 2 * (y - b) / (b - a)

/-- The map of the plane whose inverse image of the band from `a` to `b` is the horseshoe. -/
def horseshoe (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(legHeight a b p.2 * Real.exp (p.1 / 2)),
    a + (b - a) * (1 - Real.log (legHeight a b p.2 ^ 2 + Real.exp (-p.1))))

/-- Bending, compressed by the time. -/
def bendMap (q : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  horseshoe a b (compressLine (Real.smoothTransition q.2) q.1.1, q.1.2)

/-- Straightening the lower leg by the time. -/
def straightenMap (q : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  (1 - Real.smoothTransition q.2) • horseshoe a b (squeezeLine q.1.1, q.1.2) +
    Real.smoothTransition q.2 • q.1

/-- At the end the straightening is the identity. -/
theorem straightenMap_one (z : ℝ × ℝ) : straightenMap a b (z, 1) = z := by
  simp [straightenMap]

/-- At the start the straightening is the bent map. -/
theorem straightenMap_zero (z : ℝ × ℝ) : straightenMap a b (z, 0) = bendMap a b (z, 1) := by
  simp [straightenMap, bendMap, compressLine]

variable {a b}

/-- The horseshoe is smooth. -/
theorem contDiff_horseshoe : ContDiff ℝ ∞ (horseshoe a b) := by
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => legHeight a b p.2 :=
    (contDiff_const.mul (contDiff_snd.sub contDiff_const)).div_const _
  refine (hz.mul (contDiff_fst.div_const _).exp).neg.prodMk (contDiff_const.add
    (contDiff_const.mul (contDiff_const.sub (ContDiff.log ((hz.pow 2).add contDiff_fst.neg.exp)
      fun p => ?_))))
  positivity

/-- A linear map of the plane with non-zero determinant is injective. -/
theorem injective_prod_combination {p q r s : ℝ} (h : p * s - q * r ≠ 0) :
    Function.Injective ((p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (r • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
  simp at h₁ h₂
  have e₁ : (p * s - q * r) * v.1 = 0 := by linear_combination s * h₁ - q * h₂
  have e₂ : (p * s - q * r) * v.2 = 0 := by linear_combination p * h₂ - r * h₁
  exact Prod.ext ((mul_eq_zero_iff_left h).1 e₁) ((mul_eq_zero_iff_left h).1 e₂)

/-- The derivative of the horseshoe map after a change of the first variable. -/
theorem hasFDerivAt_horseshoe_comp {k : ℝ → ℝ} {k' : ℝ} {z : ℝ × ℝ} (hk : HasDerivAt k k' z.1) :
    HasFDerivAt (fun w : ℝ × ℝ => horseshoe a b (k w.1, w.2))
      ((-(legHeight a b z.2 * Real.exp (k z.1 / 2) * k' / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          -(2 * Real.exp (k z.1 / 2) / (b - a)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (((b - a) * Real.exp (-k z.1) * k' / (legHeight a b z.2 ^ 2 + Real.exp (-k z.1))) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          -((b - a) * 2 * legHeight a b z.2 * (2 / (b - a)) /
              (legHeight a b z.2 ^ 2 + Real.exp (-k z.1))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  have hx : HasFDerivAt (fun w : ℝ × ℝ => k w.1) (k' • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hk.comp_hasFDerivAt z hasFDerivAt_fst
  have hy : HasFDerivAt (fun w : ℝ × ℝ => legHeight a b w.2)
      ((2 / (b - a)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have h : HasDerivAt (legHeight a b) (2 / (b - a)) z.2 := by
      have h := (((hasDerivAt_id z.2).sub_const b).const_mul 2).div_const (b - a)
      rw [mul_one] at h
      exact h
    exact h.comp_hasFDerivAt z hasFDerivAt_snd
  have hS : legHeight a b z.2 ^ 2 + Real.exp (-k z.1) ≠ 0 := by positivity
  refine ((hy.mul ((hx.mul_const (2⁻¹ : ℝ)).exp)).neg.prodMk
    ((HasFDerivAt.log ((hy.pow 2).add hx.neg.exp) hS).const_sub 1 |>.const_mul
      (b - a) |>.const_add a)
      ).congr_fderiv ?_
  ext <;> simp <;> field_simp

/-- The smooth transition has values in the unit interval. -/
theorem smoothTransition_mem (t : ℝ) : Real.smoothTransition t ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

/-- Where the horseshoe map takes values in the band. -/
theorem horseshoe_bounds (hab : a < b) {p : ℝ × ℝ} (h : (horseshoe a b p).2 ∈ Ioo a b) :
    p.2 ∈ Ioo a (b + (b - a)) ∧ -1 < p.1 := by
  have hba : 0 < b - a := sub_pos.2 hab
  set Z := legHeight a b p.2 with hZ
  set S := Z ^ 2 + Real.exp (-p.1) with hS
  have hS0 : 0 < S := by positivity
  obtain ⟨h₁, h₂⟩ : a < a + (b - a) * (1 - Real.log S) ∧ a + (b - a) * (1 - Real.log S) < b := h
  have hlog : Real.log S < 1 := by nlinarith
  have hSe : S < Real.exp 1 := by
    rw [← Real.exp_log hS0]
    exact Real.exp_lt_exp.2 hlog
  have hx : -1 < p.1 := by
    have : Real.exp (-p.1) < Real.exp 1 := lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg Z)) hSe
    linarith [Real.exp_lt_exp.1 this]
  have hZ2 : Z ^ 2 < 2 ^ 2 := by
    linarith [Real.exp_one_lt_d9, Real.exp_pos (-p.1)]
  obtain ⟨hl, hr⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq hZ2 two_pos.le)
  rw [hZ, legHeight, lt_div_iff₀ hba] at hl
  rw [hZ, legHeight, div_lt_iff₀ hba] at hr
  exact ⟨⟨by linarith, by linarith⟩, hx⟩

/-- On the line `b` the compressed horseshoe map stays above the band. -/
theorem le_horseshoe_squeezeLine (hab : a < b) (x : ℝ) :
    b ≤ (horseshoe a b (squeezeLine x, b)).2 := by
  simp only [horseshoe, legHeight, sub_self, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, Real.log_exp]
  nlinarith [(squeezeLine_mem x).1]

/-- Bending the strip is a change of plane. -/
theorem isPlaneChange_bendMap (hab : a < b) :
    IsPlaneChange univ (bendMap a b) a b a (b + (b - a)) where
  isOpen := isOpen_univ
  contDiff := contDiff_horseshoe.comp (((((contDiff_const.sub
      (Real.smoothTransition.contDiff.comp contDiff_snd)).mul (contDiff_fst.comp contDiff_fst)).add
    ((Real.smoothTransition.contDiff.comp contDiff_snd).mul
      (contDiff_squeezeLine.comp (contDiff_fst.comp contDiff_fst))))).prodMk
        (contDiff_snd.comp contDiff_fst))
  injective q _ := by
    rw [show (fun z => bendMap a b (z, q.2)) = fun w => horseshoe a b
        (compressLine (Real.smoothTransition q.2) w.1, w.2) from rfl,
      (hasFDerivAt_horseshoe_comp (hasDerivAt_compressLine _ q.1.1)).fderiv]
    refine injective_prod_combination ?_
    set k := compressLine (Real.smoothTransition q.2) q.1.1
    set k' := _ + Real.smoothTransition q.2 * _
    set Z := legHeight a b q.1.2
    have hk' : 0 < k' := compressLine_deriv_pos (smoothTransition_mem _) _
    have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
    have hS : Z ^ 2 + Real.exp (-k) ≠ 0 := by positivity
    refine ne_of_gt (lt_of_lt_of_eq (mul_pos (mul_pos two_pos (Real.exp_pos (k / 2))) hk') ?_)
    field_simp
    ring
  out _ _ h := (h trivial).elim
  slot _ _ h := (horseshoe_bounds hab h).1

/-- Straightening is a change of plane below the upper end. -/
theorem isPlaneChange_straightenMap (hab : a < b) :
    IsPlaneChange {q | q.1.2 < b} (straightenMap a b) a b a b where
  isOpen := isOpen_lt (continuous_snd.comp continuous_fst) continuous_const
  contDiff := ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_snd)).smul
    (contDiff_horseshoe.comp ((contDiff_squeezeLine.comp (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst)))).add
    ((Real.smoothTransition.contDiff.comp contDiff_snd).smul contDiff_fst)
  injective q hq := by
    have hba : 0 < b - a := sub_pos.2 hab
    have hq' : q.1.2 < b := hq
    set c := Real.smoothTransition q.2 with hc
    have hc' : c ∈ Icc 0 1 := smoothTransition_mem _
    let k' := 1 / (1 + q.1.1 ^ 2) / Real.pi
    set k := squeezeLine q.1.1
    set Z := legHeight a b q.1.2
    have hk' : 0 < k' := by positivity
    have hZ : Z < 0 := div_neg_of_neg_of_pos (by linarith) hba
    let p := -(Z * Real.exp (k / 2) * k' / 2)
    let q' := -(2 * Real.exp (k / 2) / (b - a))
    let r := (b - a) * Real.exp (-k) * k' / (Z ^ 2 + Real.exp (-k))
    let s := -((b - a) * 2 * Z * (2 / (b - a)) / (Z ^ 2 + Real.exp (-k)))
    have hD : HasFDerivAt (fun z => straightenMap a b (z, q.2))
        ((((1 - c) * p + c) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            ((1 - c) * q') • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (((1 - c) * r) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            ((1 - c) * s + c) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q.1 := by
      refine (((hasFDerivAt_horseshoe_comp (hasDerivAt_squeezeLine q.1.1)).const_smul
        (1 - c)).add ((hasFDerivAt_id q.1).const_smul c)).congr_fderiv ?_
      ext <;> simp [p, q', r, s, k', k, Z]
    rw [hD.fderiv]
    refine injective_prod_combination (ne_of_gt ?_)
    have hp : 0 < p := by
      have : 0 < -Z * Real.exp (k / 2) * k' / 2 := by have := neg_pos.2 hZ; positivity
      simp only [p]; linarith
    have hq'' : q' < 0 := neg_neg_of_pos (by positivity)
    have hr : 0 < r := by positivity
    have hs : 0 < s := by
      have h : 0 < (b - a) * 2 * -Z * (2 / (b - a)) / (Z ^ 2 + Real.exp (-k)) := by
        have := neg_pos.2 hZ; positivity
      simp only [s]; simpa only [mul_neg, neg_mul, neg_div] using h
    have hpos : ∀ {u}, 0 < u → 0 < (1 - c) * u + c := fun {u} hu => by
      nlinarith [hc'.1, hc'.2, mul_nonneg (sub_nonneg.2 hc'.2) hu.le]
    nlinarith [mul_pos (hpos hp) (hpos hs), mul_nonneg (mul_nonneg (sq_nonneg (1 - c)) hr.le)
      (neg_nonneg.2 hq''.le)]
  out q hq hq' := fun h => by
    have hle : q.1.2 ≤ b := closure_minimal (fun (r : (ℝ × ℝ) × ℝ) (h : r.1.2 < b) => h.le)
      (isClosed_le (continuous_snd.comp continuous_fst) continuous_const) hq
    have hb : q.1.2 = b := le_antisymm hle (not_lt.1 hq')
    obtain ⟨z, t⟩ := q
    obtain ⟨x, y⟩ := z
    obtain rfl : y = b := hb
    have hc' := smoothTransition_mem t
    have := le_horseshoe_squeezeLine hab x
    have h2 : (1 - Real.smoothTransition t) * (horseshoe a y (squeezeLine x, y)).2 +
      Real.smoothTransition t * y < y := h.2
    nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 hc'.2)]
  slot q hq h := by
    refine ⟨lt_of_not_ge fun hle => ?_, hq⟩
    have hba : 0 < b - a := sub_pos.2 hab
    have hc' := smoothTransition_mem q.2
    have hZ : legHeight a b q.1.2 ≤ -2 := by
      rw [legHeight, div_le_iff₀ hba]
      linarith
    have hlog : 1 ≤ Real.log (legHeight a b q.1.2 ^ 2 + Real.exp (-squeezeLine q.1.1)) := by
      rw [← Real.log_exp 1]
      refine Real.log_le_log (Real.exp_pos 1) ?_
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (-squeezeLine q.1.1)]
    have h1 : a < (1 - Real.smoothTransition q.2) * (a + (b - a) *
      (1 - Real.log (legHeight a b q.1.2 ^ 2 + Real.exp (-squeezeLine q.1.1)))) +
        Real.smoothTransition q.2 * q.1.2 := h.1
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hc'.2) hba.le) (sub_nonneg.2 hlog),
      mul_le_mul_of_nonneg_left hle hc'.1]

end CobordismProgram.Delooping
