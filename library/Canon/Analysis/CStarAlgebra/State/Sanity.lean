import Canon.Analysis.CStarAlgebra.State
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests of states
-/

noncomputable section

open InnerProductSpace
open scoped ComplexOrder CStarAlgebra

namespace StateSanity

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vector functional `T ↦ ⟪x, T x⟫`. -/
def vectorFunctional (x : H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun T := ⟪x, T x⟫_ℂ
  map_add' S T := by simp [inner_add_right]
  map_smul' c T := by simp [inner_smul_right]

/-- A unit vector gives a state of `B(H)`. -/
theorem isState_vectorFunctional (x : H) (hx : ‖x‖ = 1) :
    CStarAlgebra.IsState (vectorFunctional x) := by
  refine ⟨fun T => ?_, ?_⟩
  · change (0 : ℂ) ≤ ⟪x, (star T * T) x⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    exact pow_nonneg (Complex.zero_le_real.2 (norm_nonneg (T x))) 2
  · change ⟪x, (1 : H →L[ℂ] H) x⟫_ℂ = 1
    simp [inner_self_eq_norm_sq_to_K, hx]

/-- A vector of norm two gives a positive functional that is no state. -/
theorem not_isState_vectorFunctional (x : H) (hx : ‖x‖ = 2) :
    ¬CStarAlgebra.IsState (vectorFunctional x) := by
  intro h
  have h' : ⟪x, (1 : H →L[ℂ] H) x⟫_ℂ = 1 := h.apply_one
  simp [inner_self_eq_norm_sq_to_K, hx] at h'
  norm_num at h'

/-- A unital functional that is negative on a projection is no state. -/
theorem not_isState_signed : ¬CStarAlgebra.IsState
    ((2 : ℂ) • LinearMap.proj 0 - LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) := by
  intro h
  have := h.apply_star_mul_self_nonneg ![0, 1]
  simp at this
  norm_num [Complex.nonneg_iff] at this

/-- The values on every `a* a` must be real: a unital functional with nonnegative real part on
them is no state. -/
theorem not_isState_imaginary : ¬CStarAlgebra.IsState
    ((1 + Complex.I) • LinearMap.proj 0 - Complex.I • LinearMap.proj 1 :
      (Fin 2 → ℂ) →ₗ[ℂ] ℂ) := by
  intro h
  have := h.apply_star_mul_self_nonneg ![1, 0]
  simp [Complex.nonneg_iff] at this

/-- A state is also nonnegative on every `a a*`. -/
theorem apply_mul_star_self_nonneg {A : Type} [CStarAlgebra A] {φ : A →ₗ[ℂ] ℂ}
    (h : CStarAlgebra.IsState φ) (a : A) : 0 ≤ φ (a * star a) := by
  simpa using h.apply_star_mul_self_nonneg (star a)

end StateSanity

end
