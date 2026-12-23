import Canon.Analysis.Calculus.PlaneCurveCurvature
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

noncomputable section

open scoped RealInnerProductSpace

open Module ParametrizedSurface

namespace PrincipalCurvaturesWidening

/-- The parabola `s ↦ s + s² i` in `ℂ`, read as a patch `ℝ → ℂ`: a parameter space of dimension
`1` and an ambient space of dimension `2`.

See more: Clay Math. Proc. 4 (Milne, Introduction to Shimura varieties), §1 (Curvature), unnumbered,
p. 270 (pdf p. 282), prose.
Catalogue: nt-def-principal-curvatures. -/
def parabolaPatch (s : ℝ) : ℂ :=
  s • (1 : ℂ) + s ^ 2 • Complex.I

/-- The velocity and the acceleration at `0` of the parameter line of the parabola patch at `0` in
the direction `v`, namely `v` and `2 • (v² • i)`. The line is `t ↦ t • v + t² • (v² • i)`; that
closed form is in the proof, not in the statement.

See more: Clay Math. Proc. 4 (Milne, Introduction to Shimura varieties), §1 (Curvature), unnumbered,
p. 270 (pdf p. 282), prose.
Catalogue: nt-def-principal-curvatures. -/
theorem parabolaPatch_line_derivs (v : ℝ) :
    deriv (fun t : ℝ ↦ parabolaPatch (0 + t • v)) 0 = v • (1 : ℂ) ∧
      deriv (deriv fun t : ℝ ↦ parabolaPatch (0 + t • v)) 0 = (2 : ℝ) • (v ^ 2 • Complex.I) := by
  have hc : (fun t : ℝ ↦ parabolaPatch (0 + t • v)) =
      fun t : ℝ ↦ t • (v • (1 : ℂ)) + t ^ 2 • (v ^ 2 • Complex.I) := by
    funext t
    simp only [parabolaPatch, zero_add, smul_eq_mul, mul_pow]
    module
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ t • (v • (1 : ℂ)) + t ^ 2 • (v ^ 2 • Complex.I))
      (v • (1 : ℂ) + (2 * t) • (v ^ 2 • Complex.I)) t := fun t ↦ by
    have h := ((hasDerivAt_id' (x := t)).smul_const (v • (1 : ℂ))).fun_add
      ((hasDerivAt_pow 2 t).smul_const (v ^ 2 • Complex.I))
    simp only [one_smul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
    exact h
  have h2 : HasDerivAt (fun t : ℝ ↦ v • (1 : ℂ) + (2 * t) • (v ^ 2 • Complex.I))
      ((2 : ℝ) • (v ^ 2 • Complex.I)) 0 := by
    have h := (((hasDerivAt_id' (x := (0 : ℝ))).const_mul 2).smul_const
      (v ^ 2 • Complex.I)).const_add (v • (1 : ℂ))
    simp only [mul_one] at h
    exact h
  rw [hc]
  refine ⟨?_, ?_⟩
  · rw [(h1 0).deriv]
    simp only [mul_zero, zero_smul, add_zero]
  · rw [show (deriv fun t : ℝ ↦ t • (v • (1 : ℂ)) + t ^ 2 • (v ^ 2 • Complex.I)) =
      fun t ↦ v • (1 : ℂ) + (2 * t) • (v ^ 2 • Complex.I) from funext fun t ↦ (h1 t).deriv,
      h2.deriv]

/-- Not degenerate: in every direction `v ≠ 0` the parabola patch is immersive at `0`
(`dX₀ v = v ≠ 0`) and the normal `i` is orthogonal to `dX₀ v`; only the dimensions of the
parameter space and of the ambient space are off the source's.
See more: Clay Math. Proc. 4 (Milne, Introduction to Shimura varieties), §1 (Curvature), unnumbered,
p. 270 (pdf p. 282), prose.
Catalogue: nt-def-principal-curvatures. -/
theorem parabolaPatch_immersive_normal (v : ℝ) (hv : v ≠ 0) :
    deriv (fun t : ℝ ↦ parabolaPatch (0 + t • v)) 0 ≠ 0 ∧
      ⟪deriv (fun t : ℝ ↦ parabolaPatch (0 + t • v)) 0, Complex.I⟫ = 0 := by
  rw [(parabolaPatch_line_derivs v).1]
  refine ⟨?_, ?_⟩
  · simpa only [ne_eq, smul_eq_zero, one_ne_zero, or_false] using hv
  · rw [real_inner_smul_left, Complex.inner]
    simp only [map_one, mul_one, Complex.I_re, mul_zero]

/-- (1) The declarations evaluated off the surfaces in 3-space: relative to the normal `i`, the
parabola patch `ℝ → ℂ` has normal curvature `2` at `0` in every direction `v ≠ 0`, and principal
curvatures `(2, 2)`, the curvature `2` of the parabola `y = x²` at its vertex, not the
fallback `0`.
See more: Clay Math. Proc. 4 (Milne, Introduction to Shimura varieties), §1 (Curvature), unnumbered,
p. 270 (pdf p. 282), prose.
Catalogue: nt-def-principal-curvatures. -/
theorem principalCurvatures_parabolaPatch :
    (∀ v : ℝ, v ≠ 0 → normalCurvature parabolaPatch 0 Complex.I v = 2) ∧
      principalCurvatures parabolaPatch 0 Complex.I = (2, 2) := by
  have key : ∀ v : ℝ, v ≠ 0 → normalCurvature parabolaPatch 0 Complex.I v = 2 := fun v hv ↦ by
    unfold normalCurvature
    simp only []
    rw [(parabolaPatch_line_derivs v).1, (parabolaPatch_line_derivs v).2, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, Complex.norm_I, norm_smul, norm_one,
      Real.norm_eq_abs]
    simp only [one_pow, mul_one, one_mul, sq_abs]
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
    field_simp
  refine ⟨key, ?_⟩
  have : Nonempty {v : ℝ // v ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  have key' : ∀ v : {v : ℝ // v ≠ 0}, normalCurvature parabolaPatch 0 Complex.I v = 2 :=
    fun v ↦ key v v.2
  unfold principalCurvatures
  simp only [key', ciSup_const, ciInf_const]

/-- (2) The source's standing assumption fails at the same instance: the parameter space `ℝ` of
the parabola patch is not of dimension `2`, and its ambient space `ℂ` is not of dimension `3`; it
is no surface in 3-space.
See more: Clay Math. Proc. 4 (Milne, Introduction to Shimura varieties), §1 (Curvature), unnumbered,
p. 270 (pdf p. 282), prose.
Catalogue: nt-def-principal-curvatures. -/
theorem parabolaPatch_dims : finrank ℝ ℝ ≠ 2 ∧ finrank ℝ ℂ ≠ 3 := by
  rw [Module.finrank_self, Complex.finrank_real_complex]
  norm_num

end PrincipalCurvaturesWidening

end
