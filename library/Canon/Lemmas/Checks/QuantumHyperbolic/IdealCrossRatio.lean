/-
The moduli of the idealization of a tetrahedron are its cross-ratios.
-/
import Canon.QuantumHyperbolic.StateSum
import Canon.RingTheory.KTheory.PreBloch
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The cross-ratios of the idealization of a tetrahedron

The values of the cocycle on the edges from the first vertex of a tetrahedron move the point `0` of
`ℂ ∪ {∞}` to the four vertices of an ideal tetrahedron of hyperbolic space.  The quotients
`-p (j+1) / p (j+2)` of the numerators are the cross-ratios of these four points.

## Main results

* `Checks.QuantumHyperbolic.smul_zero_eq_idealPoint`: the four points, as images of `0`.
* `Checks.QuantumHyperbolic.neg_numerator_div_numerator`: their cross-ratios.
-/

namespace Checks.QuantumHyperbolic

open _root_.QuantumHyperbolic Matrix

open scoped OnePoint

variable {W : Type*} [TopologicalSpace W] {L : Set W} {x₀ : W}
  {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ)

/-- A Moebius transformation with the value of the cocycle on the edge from the first vertex to
another one moves `0` to the point of the idealization at the second end. -/
theorem smul_zero_eq_idealPoint (t : T.tri.Tet) (k : Fin 4) (g : SpecialLinearGroup (Fin 2) ℂ)
    (hg : (QuotientGroup.mk g : PSL2) = T.z t (T.vertex t 0) (T.vertex t k)) :
    (g : GL (Fin 2) ℂ) • ((0 : ℂ) : OnePoint ℂ) = (T.idealPoint t k : OnePoint ℂ) := by
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ)) g
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 c.2
  have h : ∀ i, moveVec (QuotientGroup.mk g) ![0, 1] i = r * g i 1 := fun i => by
    simp only [moveVec, show (QuotientGroup.mk g : PSL2).out = g * c from hc,
      Matrix.SpecialLinearGroup.coe_mul, ← hr]
    fin_cases i <;> simp [mul_comm]
  have h₁ : r * g 1 1 ≠ 0 := h 1 ▸ hg ▸ T.ne_infty t k
  rw [OnePoint.smul_some_eq_ite, if_neg, DTriangulation.idealPoint, imageOfZero, ← hg, h, h,
    mul_div_mul_left _ _ (left_ne_zero_of_mul h₁)]
  · simp
  · simpa using right_ne_zero_of_mul h₁

/-- The quotients of the numerators of a tetrahedron are the cross-ratios of the four points of
`ℂ ∪ {∞}` to which `0` is moved by the values of the cocycle on the edges from the first vertex. -/
theorem neg_numerator_div_numerator (t : T.tri.Tet) (g : Fin 4 → SpecialLinearGroup (Fin 2) ℂ)
    (hg : ∀ k, (QuotientGroup.mk (g k) : PSL2) = T.z t (T.vertex t 0) (T.vertex t k))
    {u : Fin 4 → OnePoint ℂ} (hu : ∀ k, u k = (g k : GL (Fin 2) ℂ) • ((0 : ℂ) : OnePoint ℂ)) :
    -numerator T t 1 / numerator T t 2 = PreBloch.crossRatio (u 0) (u 1) (u 2) (u 3) ∧
      -numerator T t 2 / numerator T t 0 = PreBloch.crossRatio (u 0) (u 3) (u 1) (u 2) ∧
      -numerator T t 0 / numerator T t 1 = PreBloch.crossRatio (u 0) (u 2) (u 3) (u 1) := by
  have hu : ∀ k, u k = (T.idealPoint t k : OnePoint ℂ) := fun k =>
    (hu k).trans (smul_zero_eq_idealPoint T t k (g k) (hg k))
  have h₀ := numerator_apply_ne_zero T t 0
  have h₁ := numerator_apply_ne_zero T t 1
  have h₂ := numerator_apply_ne_zero T t 2
  simp only [hu, T.idealPoint_zero t, PreBloch.crossRatio, PreBloch.det, PreBloch.coord, numerator,
    Matrix.cons_val, mul_one, one_mul, sub_zero] at h₀ h₁ h₂ ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_div_iff h₂ fun h => h₂ (by linear_combination -h)]
    ring
  · rw [div_eq_div_iff h₀ fun h => h₀ (by linear_combination -h)]
    ring
  · rw [div_eq_div_iff h₁ fun h => h₁ (by linear_combination -h)]
    ring

end Checks.QuantumHyperbolic
