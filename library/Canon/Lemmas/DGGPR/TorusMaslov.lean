/-
The Maslov index of three lines of the torus.
-/
import Canon.Lemmas.CGP.TorusCylinder
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Maslov index of three lines of the torus

`DGGPR.maslovIndex_winding_nonpos`: the lines of the first winding class, of the second and of
their sum have an index which is not positive.
-/

namespace DGGPR

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Manifold Manifold.FlatTorus LinearMap.BilinForm QuadraticMap

/-- The Maslov index, for the period form of the torus, of the lines of the first winding class,
of the second and of their sum is not positive: on the pairs `(a x, a y)` the quadratic form is
`-a²`. -/
theorem maslovIndex_winding_nonpos :
    (periodForm ℝ).maslovIndexB (Submodule.span ℝ {windingClassOne ℝ})
      (Submodule.span ℝ {windingClassTwo ℝ})
      (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}) ≤ 0 := by
  have hxy := periodForm_windingClassOne_windingClassTwo ℝ
  have hyx := periodForm_windingClassTwo_windingClassOne ℝ
  have hmem : ∀ p ∈ maslovDomain (Submodule.span ℝ {windingClassOne ℝ})
      (Submodule.span ℝ {windingClassTwo ℝ})
      (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}),
      ∃ a : ℝ, p = (a • windingClassOne ℝ, a • windingClassTwo ℝ) := by
    intro p hp
    have hp' : p.1 ∈ Submodule.span ℝ {windingClassOne ℝ} ∧
        p.2 ∈ Submodule.span ℝ {windingClassTwo ℝ} ∧
        p.1 + p.2 ∈ Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ} := by
      simpa [maslovDomain, Submodule.mem_prod, and_assoc] using hp
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := by simpa only [Submodule.mem_span_singleton] using hp'
    rw [← ha, ← hb] at hc
    have h1 := congrArg (fun v => periodForm ℝ v (windingClassTwo ℝ)) hc
    have h2 := congrArg (fun v => periodForm ℝ (windingClassOne ℝ) v) hc
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hxy,
      periodForm_self, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    refine ⟨a, Prod.ext ha.symm ?_⟩
    rw [← hb, ← h1, h2]
  have hdom : maslovDomain (Submodule.span ℝ {windingClassOne ℝ})
      (Submodule.span ℝ {windingClassTwo ℝ})
      (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}) ≤
      Submodule.span ℝ {((windingClassOne ℝ, windingClassTwo ℝ) :
        singularCohomologyB ℝ (FlatTorus 2) ℝ 1 × singularCohomologyB ℝ (FlatTorus 2) ℝ 1)} := by
    intro p hp
    obtain ⟨a, rfl⟩ := hmem p hp
    exact Submodule.mem_span_singleton.2 ⟨a, rfl⟩
  have hfin : FiniteDimensional ℝ (maslovDomain (Submodule.span ℝ {windingClassOne ℝ})
      (Submodule.span ℝ {windingClassTwo ℝ})
      (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ})) :=
    Submodule.finiteDimensional_of_le hdom
  have hval : ∀ p : maslovDomain (Submodule.span ℝ {windingClassOne ℝ})
      (Submodule.span ℝ {windingClassTwo ℝ})
      (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}),
      maslovForm (periodForm ℝ) _ _ _ p ≤ 0 := by
    intro p
    obtain ⟨a, ha⟩ := hmem p.1 p.2
    have h1 : maslovForm (periodForm ℝ) _ _ _ p = periodForm ℝ p.1.2 (p.1.1 + p.1.2) := by
      simp [maslovForm]
    rw [h1, ha]
    simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, hyx, periodForm_self]
    nlinarith [mul_self_nonneg a]
  have hpos : sigPos (maslovForm (periodForm ℝ) (Submodule.span ℝ {windingClassOne ℝ})
      (Submodule.span ℝ {windingClassTwo ℝ})
      (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ})) = 0 := by
    have := QuadraticForm.sigPos_add_finrank_le_of_nonpos
      (Q := maslovForm (periodForm ℝ) (Submodule.span ℝ {windingClassOne ℝ})
        (Submodule.span ℝ {windingClassTwo ℝ})
        (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ})) (V := ⊤)
      fun x _ => hval x
    rw [finrank_top] at this
    omega
  rw [maslovIndexB, hpos]
  simp

end DGGPR
