/-
The residue of an analytic function over `1 - exp (-2πi (z - δ))` at a pole of the kernel.
-/
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Residues against the lattice kernel

The kernel `1 / (1 - exp (-2πi (z - δ)))` has a simple pole of residue `1 / (2πi)` at the points
of `δ + ℤ`, so `2πi` times the residue of its product with an analytic function is the value.

## Main results

* `ChernSimons.two_pi_I_mul_residue_expKernel`
-/

noncomputable section

open Complex Filter Topology
open scoped Real

namespace ChernSimons

/-- At a point of `δ + ℤ`, `2πi` times the residue of `g / (1 - exp (-2πi (z - δ)))` is `g`. -/
theorem two_pi_I_mul_residue_expKernel {g : ℂ → ℂ} {δ a : ℂ} (m : ℤ) (ha : a - δ = m)
    (hg : AnalyticAt ℂ g a) :
    2 * π * I * TopologicalRecursion.residue
      (fun w => g w / (1 - exp (-(2 * π * I) * (w - δ)))) a = g a := by
  set D : ℂ → ℂ := fun w => 1 - exp (-(2 * π * I) * (w - δ)) with hD
  have hexp : exp (-(2 * π * I) * (a - δ)) = 1 := by
    rw [ha, exp_eq_one_iff]
    exact ⟨-m, by push_cast; ring⟩
  have hD0 : D a = 0 := by simp only [hD, hexp, sub_self]
  have hda : HasDerivAt D (2 * π * I) a := by
    have h := (((hasDerivAt_id a).sub_const δ).const_mul (-(2 * π * I))).cexp.const_sub 1
    simp only [id_eq, mul_one, hexp, one_mul, neg_neg] at h
    exact h
  have hDan : AnalyticAt ℂ D a := by
    rw [hD]
    fun_prop
  have hK : AnalyticAt ℂ (dslope D a) a := by
    obtain ⟨p, hp⟩ := hDan
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  have hKa : dslope D a a = 2 * π * I := by rw [dslope_same, hda.deriv]
  have hpi : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have he : (fun w => g w / D w) =ᶠ[𝓝[≠] a] fun w => g w / dslope D a w / (w - a) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w - a ≠ 0 := sub_ne_zero.2 hw
    rw [dslope_of_ne _ hw, slope_def_field, hD0, sub_zero, div_div_eq_mul_div, div_div,
      mul_div_mul_right _ _ hw']
  rw [TopologicalRecursion.residue_congr he,
    TopologicalRecursion.residue_div_sub (g := fun w => g w / dslope D a w)
      (hg.div hK (hKa ▸ hpi)), hKa, mul_div_cancel₀ _ hpi]

end ChernSimons

end
