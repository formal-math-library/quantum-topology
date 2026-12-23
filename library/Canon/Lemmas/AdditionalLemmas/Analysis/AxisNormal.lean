import Canon.Lemmas.AdditionalLemmas.Analysis.AxisGerm

/-!
# Coordinates with a given normal direction along an axis

Vectors `c u` are given along the first coordinate axis of `ℝ⁴`, transverse to the plane of the
first two coordinates at the point `u₀`.  There are coordinates near this point that keep the axis
and the plane and carry these vectors into the third unit vector.  They are regular on the whole
hyperplane `y₀ = u₀`, and are the identity there if `c u₀` is the third unit vector.

## Main results

* `AdditionalLemmas.exists_axisNormal`: the coordinates.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas

open NormalDiscs (E₄)

section Normal

variable (c : ℝ → E₄) (κ : ℝ)

/-- The real part of the quotient of `y₂ + i y₃` by `c₂ + i c₃`. -/
def quotRe (y : E₄) : ℝ := (y 2 * c (y 0) 2 + y 3 * c (y 0) 3) / (c (y 0) 2 ^ 2 + c (y 0) 3 ^ 2)

/-- The imaginary part of the quotient of `y₂ + i y₃` by `c₂ + i c₃`. -/
def quotIm (y : E₄) : ℝ := (y 3 * c (y 0) 2 - y 2 * c (y 0) 3) / (c (y 0) 2 ^ 2 + c (y 0) 3 ^ 2)

/-- A bounded function that agrees with the identity to first order at zero. -/
def saturate (x : ℝ) : ℝ := x / (1 + κ ^ 2 * x ^ 2)

/-- The coordinates in which the vectors `c` along the axis become the third unit vector. -/
def axisNormal (y : E₄) : E₄ := !₂[y 0 - c (y 0) 0 * saturate κ (quotRe c y),
  y 1 - c (y 0) 1 * quotRe c y, quotRe c y, quotIm c y]

variable {c κ}

/-- This function is smooth. -/
theorem contDiff_saturate : ContDiff ℝ ∞ (saturate κ) :=
  contDiff_id.div (by fun_prop) fun x => by positivity

/-- The bound of this function. -/
theorem abs_saturate_le (hκ : 0 < κ) (x : ℝ) : |saturate κ x| ≤ 1 / (2 * κ) := by
  have h : (0 : ℝ) < 1 + κ ^ 2 * x ^ 2 := by positivity
  rw [saturate, abs_div, abs_of_pos h, div_le_div_iff₀ h (by positivity)]
  nlinarith [sq_nonneg (κ * |x| - 1), sq_abs x]

/-- The quotient is smooth where it is defined. -/
theorem contDiffAt_quot (hc : ContDiff ℝ ∞ c) {y : E₄} (hy : c (y 0) 2 ^ 2 + c (y 0) 3 ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ (quotRe c) y ∧ ContDiffAt ℝ ∞ (quotIm c) y := by
  have h (i : Fin (3 + 1)) : ContDiff ℝ ∞ fun y : E₄ => c (y 0) i :=
    (pr i).contDiff.comp (hc.comp (pr 0).contDiff)
  have h' (i : Fin (3 + 1)) : ContDiff ℝ ∞ fun y : E₄ => y i := (pr i).contDiff
  exact ⟨(((h' 2).mul (h 2)).add ((h' 3).mul (h 3))).contDiffAt.div
    (((h 2).pow 2).add ((h 3).pow 2)).contDiffAt hy,
    (((h' 3).mul (h 2)).sub ((h' 2).mul (h 3))).contDiffAt.div
    (((h 2).pow 2).add ((h 3).pow 2)).contDiffAt hy⟩

/-- The new coordinates are smooth where the vectors are transverse to the plane. -/
theorem contDiffAt_axisNormal (hc : ContDiff ℝ ∞ c) {y : E₄}
    (hy : c (y 0) 2 ^ 2 + c (y 0) 3 ^ 2 ≠ 0) : ContDiffAt ℝ ∞ (axisNormal c κ) y := by
  have h (i : Fin (3 + 1)) : ContDiff ℝ ∞ fun y : E₄ => c (y 0) i :=
    (pr i).contDiff.comp (hc.comp (pr 0).contDiff)
  obtain ⟨h1, h2⟩ := contDiffAt_quot hc hy
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · exact (pr 0).contDiff.contDiffAt.sub
      ((h 0).contDiffAt.mul (contDiff_saturate.contDiffAt.comp y h1))
  · exact (pr 1).contDiff.contDiffAt.sub ((h 1).contDiffAt.mul h1)
  · exact h1
  · exact h2

/-- The differential of the new coordinates. -/
theorem fderiv_axisNormal (hc : ContDiff ℝ ∞ c) {y : E₄} (hy : c (y 0) 2 ^ 2 + c (y 0) 3 ^ 2 ≠ 0)
    (v : E₄) :
    v 2 = fderiv ℝ (axisNormal c κ) y v 2 * c (y 0) 2 + quotRe c y * (deriv c (y 0) 2 * v 0) -
        (fderiv ℝ (axisNormal c κ) y v 3 * c (y 0) 3 + quotIm c y * (deriv c (y 0) 3 * v 0)) ∧
      v 3 = fderiv ℝ (axisNormal c κ) y v 2 * c (y 0) 3 + quotRe c y * (deriv c (y 0) 3 * v 0) +
        (fderiv ℝ (axisNormal c κ) y v 3 * c (y 0) 2 + quotIm c y * (deriv c (y 0) 2 * v 0)) ∧
      fderiv ℝ (axisNormal c κ) y v 0 = v 0 - (deriv c (y 0) 0 * v 0 * saturate κ (quotRe c y) +
        c (y 0) 0 * (deriv (saturate κ) (quotRe c y) * fderiv ℝ (axisNormal c κ) y v 2)) ∧
      fderiv ℝ (axisNormal c κ) y v 1 = v 1 - (deriv c (y 0) 1 * v 0 * quotRe c y +
        c (y 0) 1 * fderiv ℝ (axisNormal c κ) y v 2) := by
  have hd (i : Fin (3 + 1)) : HasFDerivAt (fun y => axisNormal c κ y i)
      ((pr i).comp (fderiv ℝ (axisNormal c κ) y)) y :=
    (pr i).hasFDerivAt.comp y ((contDiffAt_axisNormal hc hy).differentiableAt (by simp)).hasFDerivAt
  have h (i : Fin (3 + 1)) : HasFDerivAt (fun y : E₄ => c (y 0) i) (deriv c (y 0) i • pr 0) y := by
    have h1 : HasDerivAt (fun u => c u i) (deriv c (y 0) i) (y 0) :=
      (pr i).hasFDerivAt.comp_hasDerivAt _ (hc.differentiable (by simp) (y 0)).hasDerivAt
    exact h1.comp_hasFDerivAt y (pr 0).hasFDerivAt
  have h2 : HasFDerivAt (quotRe c) ((pr 2).comp (fderiv ℝ (axisNormal c κ) y)) y := hd 2
  have h3 : HasFDerivAt (quotIm c) ((pr 3).comp (fderiv ℝ (axisNormal c κ) y)) y := hd 3
  have hn : ∀ᶠ z in 𝓝 y, c (z 0) 2 ^ 2 + c (z 0) 3 ^ 2 ≠ 0 :=
    (((h 2).continuousAt.pow 2).add ((h 3).continuousAt.pow 2)).eventually_ne hy
  have e2 := (pr 2).hasFDerivAt.unique (((h2.mul (h 2)).sub (h3.mul (h 3))).congr_of_eventuallyEq
    (hn.mono fun z hz => by
      show z 2 = quotRe c z * c (z 0) 2 - quotIm c z * c (z 0) 3
      rw [quotRe, quotIm]
      field_simp
      ring))
  have e3 := (pr 3).hasFDerivAt.unique (((h2.mul (h 3)).add (h3.mul (h 2))).congr_of_eventuallyEq
    (hn.mono fun z hz => by
      show z 3 = quotRe c z * c (z 0) 3 + quotIm c z * c (z 0) 2
      rw [quotRe, quotIm]
      field_simp
      ring))
  have h4 := ((contDiff_saturate (κ := κ)).differentiable (by simp) (quotRe c y)).hasDerivAt
  have e0 := (hd 0).unique ((pr 0).hasFDerivAt.sub ((h 0).mul (h4.comp_hasFDerivAt y h2)))
  have e1 := (hd 1).unique ((pr 1).hasFDerivAt.sub ((h 1).mul h2))
  have e0 := congrArg (fun f : E₄ →L[ℝ] ℝ => f v) e0
  have e1 := congrArg (fun f : E₄ →L[ℝ] ℝ => f v) e1
  have e2 := congrArg (fun f : E₄ →L[ℝ] ℝ => f v) e2
  have e3 := congrArg (fun f : E₄ →L[ℝ] ℝ => f v) e3
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, sub_apply, add_apply, smul_apply,
    smul_eq_mul] at e0 e1 e2 e3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination e2
  · linear_combination e3
  · linear_combination e0
  · linear_combination e1

/-- On the axis the quotient vanishes. -/
theorem quot_axisPoint (u : ℝ) : quotRe c (axisPoint u) = 0 ∧ quotIm c (axisPoint u) = 0 := by
  simp [quotRe, quotIm, axisPoint]

/-- The derivative at zero. -/
theorem deriv_saturate_zero : deriv (saturate κ) 0 = 1 := by
  have h : HasDerivAt (fun x : ℝ => 1 + κ ^ 2 * x ^ 2) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (κ ^ 2)).const_add 1
  have h1 := (hasDerivAt_id (0 : ℝ)).div h (by simp)
  have h2 : deriv (saturate κ) 0 = _ := h1.deriv
  simpa using h2

end Normal

/-- **Coordinates with a given normal direction along an axis.**  They keep the axis and the plane
of the first two coordinates and carry the given vectors along the axis into the third unit
vector. -/
theorem exists_axisNormal {c : ℝ → E₄} (hc : ContDiff ℝ ∞ c) {u₀ : ℝ}
    (h : c u₀ 2 ^ 2 + c u₀ 3 ^ 2 ≠ 0) :
    ∃ Φ : E₄ → E₄, (∀ y, y 0 = u₀ → (∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ Φ z) ∧
        Function.Injective (fderiv ℝ Φ y)) ∧
      (∀ y, y 2 = 0 → y 3 = 0 → Φ y 2 = 0 ∧ Φ y 3 = 0) ∧ (∀ u, Φ (axisPoint u) = axisPoint u) ∧
      (∀ᶠ u in 𝓝 u₀, fderiv ℝ Φ (axisPoint u) (c u) = EuclideanSpace.single 2 1) ∧
      (c u₀ = EuclideanSpace.single 2 1 → (∀ y, y 0 = u₀ → Φ y = y) ∧
        ∀ y, y 0 = u₀ → ∀ᶠ z in 𝓝 y, |Φ z 0 - z 0| ≤ |z 0 - u₀| / 2) := by
  have h0 (i : Fin (3 + 1)) : Continuous fun u => c u i := (pr i).continuous.comp hc.continuous
  have hn : ∀ᶠ u in 𝓝 u₀, c u 2 ^ 2 + c u 3 ^ 2 ≠ 0 :=
    (((h0 2).pow 2).add ((h0 3).pow 2)).continuousAt.eventually_ne h
  have hn' (y : E₄) (hy : y 0 = u₀) : ∀ᶠ z in 𝓝 y, c (z 0) 2 ^ 2 + c (z 0) 3 ^ 2 ≠ 0 := by
    rw [← hy] at hn
    exact (pr 0).continuous.continuousAt.eventually hn
  let μ : ℝ := |deriv c u₀ 0|
  have hμ : 0 ≤ μ := abs_nonneg _
  have hfl (x : ℝ) : |saturate (μ + 1) x| ≤ 1 / (2 * (μ + 1)) := abs_saturate_le (by positivity) x
  refine ⟨axisNormal c (μ + 1), fun y hy => ⟨?_, ?_⟩, fun y h2 h3 => ?_, fun u => ?_, ?_,
    fun he => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · exact (hn' y hy).mono fun z hz => contDiffAt_axisNormal hc hz
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨e2, e3, e0, e1⟩ := fderiv_axisNormal (κ := μ + 1) hc (hn' y hy).self_of_nhds v
    rw [hv] at e0 e1 e2 e3
    simp only [PiLp.zero_apply] at e0 e1 e2 e3
    have h1 : |deriv c u₀ 0 * saturate (μ + 1) (quotRe c y)| < 1 := by
      rw [abs_mul]
      calc _ ≤ μ * (1 / (2 * (μ + 1))) := mul_le_mul_of_nonneg_left (hfl _) hμ
        _ < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]
          linarith
    have h2 : v 0 = 0 := by
      have h3 : v 0 * (1 - deriv c u₀ 0 * saturate (μ + 1) (quotRe c y)) = 0 := by
        rw [hy] at e0
        linear_combination -e0
      refine (mul_eq_zero.1 h3).resolve_right fun h4 => ?_
      rw [← sub_eq_zero.1 h4] at h1
      simp at h1
    rw [h2] at e1 e2 e3
    ext i
    fin_cases i
    · exact h2
    · show v 1 = 0
      linear_combination -e1
    · show v 2 = 0
      linear_combination e2
    · show v 3 = 0
      linear_combination e3
  · simp [axisNormal, quotRe, quotIm, h2, h3]
  · ext i
    fin_cases i <;> simp [axisNormal, saturate, axisPoint, quotRe, quotIm]
  · filter_upwards [hn] with u hu
    have h1 : axisPoint u 0 = u := by simp [axisPoint]
    obtain ⟨e2, e3, e0, e1⟩ :=
      fderiv_axisNormal (κ := μ + 1) hc (y := axisPoint u) (by rwa [h1]) (c u)
    have h2 : saturate (μ + 1) 0 = 0 := by simp [saturate]
    rw [(quot_axisPoint u).1, (quot_axisPoint u).2, h1] at e2 e3
    rw [(quot_axisPoint u).1, h1] at e0 e1
    rw [h2, deriv_saturate_zero] at e0
    set w := fderiv ℝ (axisNormal c (μ + 1)) (axisPoint u) (c u)
    have h3 : w 2 = 1 := by
      have h4 : (w 2 - 1) * (c u 2 ^ 2 + c u 3 ^ 2) = 0 := by
        linear_combination -c u 2 * e2 - c u 3 * e3
      linear_combination (mul_eq_zero.1 h4).resolve_right hu
    have h5 : w 3 = 0 := by
      have h4 : w 3 * (c u 2 ^ 2 + c u 3 ^ 2) = 0 := by
        linear_combination c u 3 * e2 - c u 2 * e3
      exact (mul_eq_zero.1 h4).resolve_right hu
    ext i
    fin_cases i
    · show w 0 = _
      simp [e0, h3]
    · show w 1 = _
      simp [e1, h3]
    · show w 2 = _
      simp [h3]
    · show w 3 = _
      simp [h5]
  · ext i
    fin_cases i <;> simp [axisNormal, quotRe, quotIm, hy, he]
  · have h1 : HasDerivAt (fun u => c u 0) (deriv c u₀ 0) u₀ :=
      (pr 0).hasFDerivAt.comp_hasDerivAt _ (hc.differentiable (by simp) u₀).hasDerivAt
    have h2 := (hasDerivAt_iff_isLittleO.1 h1).bound one_pos
    rw [← hy] at h2
    filter_upwards [(pr 0).continuous.continuousAt.eventually h2] with z hz
    have h3 : |c (z 0) 0| ≤ (μ + 1) * |z 0 - u₀| := by
      have h4 : |c (z 0) 0 - (z 0 - u₀) * deriv c u₀ 0| ≤ |z 0 - u₀| := by
        simpa [hy, he] using hz
      calc |c (z 0) 0| = |(c (z 0) 0 - (z 0 - u₀) * deriv c u₀ 0) + (z 0 - u₀) * deriv c u₀ 0| := by
            rw [sub_add_cancel]
        _ ≤ |z 0 - u₀| + |z 0 - u₀| * μ := (abs_add_le _ _).trans (by rw [abs_mul]; gcongr)
        _ = (μ + 1) * |z 0 - u₀| := by ring
    have h4 : axisNormal c (μ + 1) z 0 - z 0 = -(c (z 0) 0 * saturate (μ + 1) (quotRe c z)) := by
      simp [axisNormal]
    rw [h4, abs_neg, abs_mul]
    calc _ ≤ (μ + 1) * |z 0 - u₀| * (1 / (2 * (μ + 1))) :=
          mul_le_mul h3 (hfl _) (abs_nonneg _) (by positivity)
      _ = |z 0 - u₀| / 2 := by field_simp

end AdditionalLemmas
