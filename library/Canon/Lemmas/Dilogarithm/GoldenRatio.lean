/-
Values of the dilogarithm at the golden ratio.
-/
import Canon.Lemmas.ExtendedBloch.Reflection
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The dilogarithm at the golden ratio

The reflection formula, Landen's identity and the duplication formula give the values of the
dilogarithm at the inverse of the golden ratio `φ` and at its conjugate.

## Main results

* `Complex.dilog_landen`: Landen's identity.
* `Complex.dilog_inv_goldenRatio`: `Li₂(1/φ) = π² / 10 - log² φ` and
  `Li₂(-1/φ) = -π² / 15 + log² φ / 2`.
-/

noncomputable section

open Filter Set Topology

open scoped goldenRatio Real

namespace Complex

/-- A function that is constant on an interval has the same value at an end where it is
continuous. -/
theorem eq_of_hasDerivAt_zero {f : ℝ → ℂ} {a b x : ℝ} (hx : x ∈ Ioo a b)
    (hf : ∀ y ∈ Ioo a b, HasDerivAt f 0 y) (ha : ContinuousAt f a) : f x = f a := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
    (ha.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
  filter_upwards [Ioo_mem_nhdsGT (hx.1.trans hx.2)] with y hy
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hf z hz).deriv)
    hx hy

/-- At a real number below `1` the dilogarithm has derivative `-log (1 - x) / x`. -/
theorem hasDerivAt_dilog_ofReal {x : ℝ} (h0 : x ≠ 0) (h1 : x < 1) :
    HasDerivAt (fun s : ℝ => dilog s) (-(Real.log (1 - x) / x : ℝ)) x := by
  have h := (hasDerivAt_dilog_of_one_sub_mem_slitPlane (ofReal_ne_zero.2 h0)
    (by rw [← ofReal_one, ← ofReal_sub]; exact ofReal_mem_slitPlane.2 (sub_pos.2 h1))).comp_ofReal
  refine h.congr_deriv ?_
  rw [← ofReal_one, ← ofReal_sub, ← ofReal_log (sub_pos.2 h1).le]
  push_cast
  ring

/-- The dilogarithm is continuous along the real line below `1`. -/
theorem continuousAt_dilog_ofReal {x : ℝ} (h1 : x < 1) : ContinuousAt (fun s : ℝ => dilog s) x :=
  (differentiableAt_dilog (by
    rw [← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.2 (sub_pos.2 h1))).continuousAt.comp continuous_ofReal.continuousAt

/-- **Landen's identity** `Li₂(1 - 1/x) + Li₂(1 - x) = -log² x / 2` for `x > 1`. -/
theorem dilog_landen {x : ℝ} (hx : 1 < x) :
    dilog (1 - x⁻¹ : ℝ) + dilog (1 - x : ℝ) = (-(Real.log x ^ 2 / 2) : ℝ) := by
  have h := eq_of_hasDerivAt_zero (b := x + 1)
    (f := fun s : ℝ => dilog (1 - s⁻¹ : ℝ) + dilog (1 - s : ℝ) + (Real.log s ^ 2 / 2 : ℝ))
    ⟨hx, lt_add_one x⟩ (fun y hy => ?_) ?_
  · have h0 : dilog 0 = 0 := by simp [dilog]
    simp only [inv_one, sub_self, ofReal_zero, h0, Real.log_one, zero_pow two_ne_zero, zero_div,
      add_zero] at h
    push_cast at h ⊢
    linear_combination h
  · have h0 : (0 : ℝ) < y := one_pos.trans hy.1
    have hi : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy.1
    have d1 := (hasDerivAt_dilog_ofReal (x := 1 - y⁻¹) (sub_pos.2 hi).ne'
      (sub_lt_self 1 (inv_pos.2 h0))).scomp y ((hasDerivAt_inv h0.ne').const_sub 1)
    have d2 := (hasDerivAt_dilog_ofReal (x := 1 - y) (sub_neg.2 hy.1).ne
      (sub_lt_self 1 h0)).scomp y ((hasDerivAt_id y).const_sub 1)
    have d3 := (((Real.hasDerivAt_log h0.ne').pow 2).div_const 2).ofReal_comp
    refine ((d1.add d2).add d3).congr_deriv ?_
    have e1 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
    have e2 : (y : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.2 hy.1).ne'
    simp only [sub_sub_cancel, Real.log_inv, real_smul]
    push_cast
    have e3 : 1 - (y : ℂ) ≠ 0 := by rw [← neg_ne_zero, neg_sub]; exact e2
    field_simp
    ring
  · have c1 : ContinuousAt (fun s : ℝ => dilog (1 - s⁻¹ : ℝ)) 1 :=
      (continuousAt_dilog_ofReal (x := 1 - (1 : ℝ)⁻¹) (by norm_num)).comp
        (f := fun s : ℝ => 1 - s⁻¹) (continuousAt_const.sub (continuousAt_inv₀ one_ne_zero))
    have c2 : ContinuousAt (fun s : ℝ => dilog (1 - s : ℝ)) 1 :=
      (continuousAt_dilog_ofReal (x := 1 - (1 : ℝ)) (by norm_num)).comp (f := fun s : ℝ => 1 - s)
        (by fun_prop)
    exact (c1.add c2).add (continuous_ofReal.continuousAt.comp
      (((Real.continuousAt_log one_ne_zero).pow 2).div_const 2))

/-- **The duplication formula** `Li₂(x²) = 2 (Li₂(x) + Li₂(-x))` for `0 < x < 1`. -/
theorem dilog_duplication {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    dilog (x ^ 2 : ℝ) = 2 * (dilog (x : ℝ) + dilog (-x : ℝ)) := by
  have h := eq_of_hasDerivAt_zero
    (f := fun s : ℝ => dilog (s ^ 2 : ℝ) - 2 * (dilog (s : ℝ) + dilog (-s : ℝ)))
    ⟨h0, h1⟩ (fun y hy => ?_) ?_
  · have h0 : dilog 0 = 0 := by simp [dilog]
    simpa [h0, sub_eq_zero] using h
  · have hy2 : y ^ 2 < 1 := pow_lt_one₀ hy.1.le hy.2 two_ne_zero
    have d1 := (hasDerivAt_dilog_ofReal (x := y ^ 2) (pow_pos hy.1 2).ne' hy2).scomp
      (h := fun s : ℝ => s ^ 2) y (hasDerivAt_pow 2 y)
    have d2 := hasDerivAt_dilog_ofReal hy.1.ne' hy.2
    have d3 := (hasDerivAt_dilog_ofReal (x := -y) (neg_neg_of_pos hy.1).ne
      (by linarith [hy.1])).scomp y (hasDerivAt_neg y)
    refine (d1.sub ((d2.add d3).const_mul 2)).congr_deriv ?_
    have hl : Real.log (1 - y ^ 2) = Real.log (1 - y) + Real.log (1 - -y) := by
      rw [← Real.log_mul (by linarith [hy.2]) (by linarith [hy.1])]
      congr 1
      ring
    have e1 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.1.ne'
    rw [hl]
    simp only [real_smul]
    push_cast
    field_simp
    ring
  · have c (g : ℝ → ℝ) (hg : Continuous g) (h : g 0 = 0) :
        ContinuousAt (fun s : ℝ => dilog (g s : ℝ)) 0 :=
      (continuousAt_dilog_ofReal (x := g 0) (by rw [h]; exact one_pos)).comp hg.continuousAt
    exact (c _ (continuous_pow 2) (by simp)).sub (continuousAt_const.mul
      ((c _ continuous_id rfl).add (c _ continuous_neg neg_zero)))

/-- The dilogarithm at the inverse of the golden ratio and at the opposite number. -/
theorem dilog_inv_goldenRatio :
    dilog (φ⁻¹ : ℝ) = (π ^ 2 / 10 - Real.log φ ^ 2 : ℝ) ∧
      dilog (-φ⁻¹ : ℝ) = (-(π ^ 2 / 15) + Real.log φ ^ 2 / 2 : ℝ) := by
  have h1 := Real.one_lt_goldenRatio
  have hφ := Real.goldenRatio_sq
  generalize Real.goldenRatio = g at h1 hφ ⊢
  have h0 : 0 < g := one_pos.trans h1
  have hi : 0 < g⁻¹ := inv_pos.2 h0
  have hi1 : g⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hx : 1 - g⁻¹ = g⁻¹ ^ 2 := by
    field_simp
    linear_combination hφ
  have hx' : 1 - g = -g⁻¹ := by
    field_simp
    linear_combination -hφ
  have e1 := dilog_duplication hi hi1
  have e2 := dilog_landen h1
  have e3 := RogersSheets.principal_add_principal_one_sub (z := (g⁻¹ : ℝ))
    (ofReal_mem_slitPlane.2 hi)
    (by rw [← ofReal_one, ← ofReal_sub]; exact ofReal_mem_slitPlane.2 (sub_pos.2 hi1))
  have hs : 1 - ((g⁻¹ : ℝ) : ℂ) = ((g⁻¹ ^ 2 : ℝ) : ℂ) := by rw [← hx]; push_cast; ring
  have hs' : 1 - ((g⁻¹ ^ 2 : ℝ) : ℂ) = (g⁻¹ : ℝ) := by rw [← hx]; push_cast; ring
  have l1 : log ((g⁻¹ : ℝ) : ℂ) = -(Real.log g : ℂ) := by
    rw [← ofReal_log hi.le, Real.log_inv, ofReal_neg]
  have l2 : log ((g⁻¹ ^ 2 : ℝ) : ℂ) = -(2 * Real.log g : ℂ) := by
    rw [← ofReal_log (pow_pos hi 2).le, Real.log_pow, Real.log_inv]
    push_cast
    ring
  rw [hx, hx'] at e2
  simp only [RogersSheets.principal, hs, hs', l1, l2] at e3
  generalize dilog (g⁻¹ ^ 2 : ℝ) = b at e1 e2 e3
  generalize dilog (g⁻¹ : ℝ) = a at e1 e3 ⊢
  generalize dilog (-g⁻¹ : ℝ) = c at e1 e2 ⊢
  push_cast at e2 ⊢
  constructor
  · linear_combination -(1 / 5) * e1 - (2 / 5) * e2 + (3 / 5) * e3
  · linear_combination -(1 / 5) * e1 + (3 / 5) * e2 - (2 / 5) * e3

end Complex
