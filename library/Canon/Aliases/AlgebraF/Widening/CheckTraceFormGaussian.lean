import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Trace.Defs
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

namespace Aliases.AlgebraF

open Module

/-- The trace form of `ℤ[i]` over `ℤ`, `T(x, y) = Tr(xy)`, is symmetric, separates points on the
left (every `r ≠ 0` has an `s` with `T(r, s) ≠ 0`), and takes the value `T(i, i) = Tr(-1) = -2`.
Catalogue: qt-def-nondegenerate-symmetric-bilinear-pairing. -/
theorem traceForm_gaussianInt :
    (let T : LinearMap.BilinForm ℤ GaussianInt := Algebra.traceForm ℤ GaussianInt
    T.IsSymm ∧ T.SeparatingLeft ∧ T Zsqrtd.sqrtd Zsqrtd.sqrtd = -2) := by
  let e : GaussianInt ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun z => ![z.re, z.im]
      invFun := fun v => ⟨v 0, v 1⟩
      map_add' := fun z w => by ext i; fin_cases i <;> simp
      map_smul' := fun c z => by ext i; fin_cases i <;> simp [zsmul_eq_mul]
      left_inv := fun z => by simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }
  have htr : ∀ x : GaussianInt, Algebra.trace ℤ GaussianInt x = 2 * x.re := by
    intro x
    rw [Algebra.trace_eq_matrix_trace (Basis.ofEquivFun e), Matrix.trace_fin_two,
      Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
    simp [e, Basis.coe_ofEquivFun]
    ring
  refine ⟨Algebra.traceForm_isSymm ℤ, fun x hx => ?_, ?_⟩
  · have h1 := hx 1
    have h2 := hx Zsqrtd.sqrtd
    simp only [Algebra.traceForm_apply, htr, Zsqrtd.re_mul, mul_one, Zsqrtd.re_sqrtd,
      Zsqrtd.im_sqrtd] at h1 h2
    ext <;> simp <;> linarith
  · simp [Algebra.traceForm_apply, htr]

/-- For a bilinear form `T` on a `C`-algebra `R`, Mathlib's `IsSymm` is `T r s = T s r` for all
`r, s`, and `SeparatingLeft` is: every `r ≠ 0` has an `s` with `T r s ≠ 0`.
Catalogue: qt-def-nondegenerate-symmetric-bilinear-pairing. -/
theorem bilinForm_isSymm_separatingLeft_iff {C R : Type*} [CommRing C] [Ring R] [Algebra C R] :
    ∀ T : LinearMap.BilinForm C R, (T.IsSymm ↔ ∀ r s, T r s = T s r) ∧
      (T.SeparatingLeft ↔ ∀ r ≠ 0, ∃ s, T r s ≠ 0) := by
  intro T
  refine ⟨LinearMap.BilinForm.isSymm_def, ⟨fun h r hr => ?_, fun h r hr => ?_⟩⟩
  · by_contra hc
    exact hr (h r fun s => by_contra fun hs => hc ⟨s, hs⟩)
  · by_contra hc
    obtain ⟨s, hs⟩ := h r hc
    exact hs (hr s)

end Aliases.AlgebraF
