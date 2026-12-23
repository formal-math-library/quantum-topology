/-
The inverse of the coordinates of the one-holed torus is continuous off the curve.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Chart

/-!
# Continuity of the inverse coordinates

The inverse of the coordinates is given by a formula whose denominators vanish only on the
curve `u = -1`.

## Main results

* `BordismPresentation.OneHoledTorus.continuousOn_back`
-/

open Set Surface Surface.Planar

noncomputable section

namespace BordismPresentation.OneHoledTorus

/-- Off the curve a point of the circle has real part above `-1`. -/
theorem neg_one_lt_re {u : Circle} (h : (u : ℂ) ≠ -1) : -1 < (u : ℂ).re := by
  refine lt_of_le_of_ne (abs_le.1 (abs_circle_re_le u)).1 fun e => h ?_
  have hu := circle_re_im u
  rw [← e] at hu
  refine Complex.ext (by simpa using e.symm) ?_
  have : (u : ℂ).im * (u : ℂ).im = 0 := by linarith
  simpa using this

/-- The inverse of the coordinates is continuous on the surface off the curve. -/
theorem continuousOn_back :
    ContinuousOn back {p | 0 ≤ level (coords p) ∧ (p.1 : ℂ) ≠ -1} := by
  set U := {p : Circle × Circle | 0 ≤ level (coords p) ∧ (p.1 : ℂ) ≠ -1}
  have hd : ∀ p ∈ U, 0 < 4 - (3 - ((straighten.symm p).1 : ℂ).re) ∧
      (3 - ((straighten.symm p).1 : ℂ).re) - 2 * ((straighten.symm p).2 : ℂ).re ≠ 0 := by
    intro p hp
    refine ⟨?_, fun h => ?_⟩
    · rw [straighten_symm_fst]
      linarith [neg_one_lt_re hp.2]
    · obtain ⟨h1, -, h3⟩ := back_spec hp.1 hp.2
      have hc := coords_raw h1
      rw [h3] at hc
      simp only [coords, Prod.mk.injEq] at hc
      rw [hc.1, hc.2] at h
      simp only [rawU, rawW, radial] at h
      have := spread_pos h1
      field_simp at h
      linarith
  have hc1 : Continuous fun p : Circle × Circle => ((straighten.symm p).1 : ℂ) :=
    continuous_subtype_val.comp (continuous_fst.comp straighten.symm.continuous)
  have hc2 : Continuous fun p : Circle × Circle => ((straighten.symm p).2 : ℂ) :=
    continuous_subtype_val.comp (continuous_snd.comp straighten.symm.continuous)
  have hq : Continuous fun p : Circle × Circle => 3 - ((straighten.symm p).1 : ℂ).re :=
    continuous_const.sub (Complex.continuous_re.comp hc1)
  have hN : ContinuousOn (fun p : Circle × Circle => 3 / ((3 - ((straighten.symm p).1 : ℂ).re) -
      2 * ((straighten.symm p).2 : ℂ).re)) U :=
    continuousOn_const.div
      (hq.sub (continuous_const.mul (Complex.continuous_re.comp hc2))).continuousOn
      fun p hp => (hd p hp).2
  refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
  · refine ContinuousOn.div (((Complex.continuous_im.comp hc1).continuousOn.mul hN).mul
      (hq.add continuous_const).continuousOn.sqrt)
      (continuousOn_const.mul (continuous_const.sub hq).continuousOn.sqrt) fun p hp => ?_
    exact mul_ne_zero (by positivity) (Real.sqrt_pos.2 (hd p hp).1).ne'
  · exact ((hN.mul (Complex.continuous_im.comp hc2).continuousOn).neg).div_const _

end BordismPresentation.OneHoledTorus
