import Canon.Lemmas.ExtendedBloch.Reflection
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The five-term identity of the Rogers dilogarithm on the unit interval

With `L` the principal Rogers dilogarithm, normalised to vanish at `1`, and `0 < x, y < 1`,
`L(x) + L(y) = L(xy) + L(x(1 - y) / (1 - xy)) + L(y(1 - x) / (1 - xy)) + π² / 6`.

## Main results

* `RogersSheets.hasDerivAt_principal_ofReal`
* `RogersSheets.principal_five_term`
-/

noncomputable section

open Filter Topology Set Complex
open scoped Real

namespace RogersSheets

/-- The derivative of the principal Rogers dilogarithm along the unit interval. -/
theorem hasDerivAt_principal_ofReal {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (fun s : ℝ => principal s)
      (((-(Real.log (1 - t) / t + Real.log t / (1 - t)) / 2 : ℝ) : ℂ)) t := by
  have hz : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 h0
  have hz' : 1 - (t : ℂ) ∈ slitPlane := by
    rw [← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.2 (sub_pos.2 h1)
  have hs : HasDerivAt (fun u : ℂ => 1 - u) (-1) (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_sub 1
  have hd := hasDerivAt_dilog_of_one_sub_mem_slitPlane (slitPlane_ne_zero hz) hz'
  have h := ((hd.add (((hasDerivAt_log hz).mul (hs.clog hz')).div_const 2)).sub_const
    ((π : ℂ) ^ 2 / 6)).comp_ofReal
  refine h.congr_deriv ?_
  have e1 : log (t : ℂ) = (Real.log t : ℂ) := (ofReal_log h0.le).symm
  have e2 : log (1 - (t : ℂ)) = (Real.log (1 - t) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_log (sub_pos.2 h1).le]
  have := slitPlane_ne_zero hz
  have := slitPlane_ne_zero hz'
  rw [e1, e2]
  push_cast
  field_simp
  ring

/-- **The five-term identity** of the Rogers dilogarithm between `0` and `1`. -/
theorem principal_five_term {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    principal x + principal y = principal (x * y : ℝ) +
      principal (x * (1 - y) / (1 - x * y) : ℝ) + principal (y * (1 - x) / (1 - x * y) : ℝ) +
        (π : ℂ) ^ 2 / 6 := by
  obtain ⟨hy0, hy1⟩ := hy
  set f : ℝ → ℂ := fun u => principal u + principal y - principal (u * y : ℝ) -
    principal (u * (1 - y) / (1 - u * y) : ℝ) - principal (y * (1 - u) / (1 - u * y) : ℝ) with hf
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 u := by
    intro u ⟨hu0, hu1⟩
    have huy : 0 < 1 - u * y := by nlinarith
    have hu' : 0 < 1 - u := by linarith
    have hy' : 0 < 1 - y := by linarith
    have d0 : HasDerivAt (fun v => v * y) y u := by simpa using (hasDerivAt_id u).mul_const y
    have d1 : HasDerivAt (fun v => v * (1 - y) / (1 - v * y)) ((1 - y) / (1 - u * y) ^ 2) u := by
      refine (((hasDerivAt_id u).mul_const (1 - y)).div (d0.const_sub 1) huy.ne').congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    have d2 : HasDerivAt (fun v => y * (1 - v) / (1 - v * y))
        (-y * (1 - y) / (1 - u * y) ^ 2) u := by
      refine ((((hasDerivAt_id u).const_sub 1).const_mul y).div (d0.const_sub 1)
        huy.ne').congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    have m1 : 0 < u * (1 - y) / (1 - u * y) ∧ u * (1 - y) / (1 - u * y) < 1 :=
      ⟨by positivity, by rw [div_lt_one huy]; nlinarith⟩
    have m2 : 0 < y * (1 - u) / (1 - u * y) ∧ y * (1 - u) / (1 - u * y) < 1 :=
      ⟨by positivity, by rw [div_lt_one huy]; nlinarith⟩
    have h := ((((hasDerivAt_principal_ofReal hu0 hu1).add_const (principal y)).sub
      ((hasDerivAt_principal_ofReal (mul_pos hu0 hy0) (by nlinarith : u * y < 1)).scomp u d0)).sub
      ((hasDerivAt_principal_ofReal m1.1 m1.2).scomp u d1)).sub
      ((hasDerivAt_principal_ofReal m2.1 m2.2).scomp u d2)
    refine h.congr_deriv ?_
    have e1 : 1 - u * (1 - y) / (1 - u * y) = (1 - u) / (1 - u * y) := by
      rw [sub_div' huy.ne']; ring
    have e2 : 1 - y * (1 - u) / (1 - u * y) = (1 - y) / (1 - u * y) := by
      rw [sub_div' huy.ne']; ring
    rw [e1, e2, Real.log_mul hu0.ne' hy0.ne', Real.log_div (by positivity) huy.ne',
      Real.log_div (by positivity) huy.ne', Real.log_div (by positivity) huy.ne',
      Real.log_div (by positivity) huy.ne', Real.log_mul hu0.ne' hy'.ne',
      Real.log_mul hy0.ne' hu'.ne']
    simp only [Complex.real_smul, ← ofReal_mul, ← ofReal_sub]
    rw [ofReal_eq_zero]
    field_simp
    ring
  have hconst : ∀ u ∈ Ioo (0 : ℝ) 1, f u = f x := fun u hu =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun v hv => (hderiv v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (hderiv v hv).deriv) hu hx
  have hzero : ∀ g : ℝ → ℝ, ContinuousAt g 0 → g 0 = 0 → (∀ᶠ u in 𝓝[>] 0, 0 < g u) →
      Tendsto g (𝓝[>] 0) (𝓝[>] 0) := fun g hg hg0 hg' =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [hg0] using hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) hg'
  have hmem : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have t0 : Tendsto (fun u : ℝ => principal (u * y : ℝ)) (𝓝[>] 0) (𝓝 (-((π : ℂ) ^ 2 / 6))) := by
    refine tendsto_principal_zero.comp (hzero _ (by fun_prop) (by simp) ?_)
    filter_upwards [hmem] with u hu
    exact mul_pos hu.1 hy0
  have t1 : Tendsto (fun u : ℝ => principal (u * (1 - y) / (1 - u * y) : ℝ)) (𝓝[>] 0)
      (𝓝 (-((π : ℂ) ^ 2 / 6))) := by
    refine tendsto_principal_zero.comp
      (hzero _ (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)) (by simp) ?_)
    filter_upwards [hmem] with u hu
    exact div_pos (mul_pos hu.1 (sub_pos.2 hy1)) (by nlinarith [hu.1, hu.2])
  have t2 : Tendsto (fun u : ℝ => principal (y * (1 - u) / (1 - u * y) : ℝ)) (𝓝[>] 0)
      (𝓝 (principal y)) := by
    have hc : Tendsto (fun u : ℝ => y * (1 - u) / (1 - u * y)) (𝓝[>] 0) (𝓝 y) := by
      have h : ContinuousAt (fun u : ℝ => y * (1 - u) / (1 - u * y)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
      simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact (hasDerivAt_principal_ofReal hy0 hy1).continuousAt.tendsto.comp hc
  have hlim := (((tendsto_principal_zero.add_const (principal y)).sub t0).sub t1).sub t2
  have hfx : f x = (π : ℂ) ^ 2 / 6 := by
    have h := tendsto_nhds_unique (tendsto_const_nhds.congr'
      (by filter_upwards [hmem] with u hu using (hconst u hu).symm)) hlim
    rw [h]
    ring
  rw [hf] at hfx
  linear_combination hfx

end RogersSheets

end
