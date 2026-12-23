/-
The two actions of a graded bimodule commute.
-/
import Canon.GradedModule.GradedBimodule
import Mathlib.Data.Matrix.Basis

/-!
# The two actions of a graded bimodule

The actions of the two algebras on a graded bimodule commute.  So an algebra on which it acts by
multiplication from the left, and which its opposite algebra acts on in the same way, is a graded
bimodule only if it is commutative; the matrices of size two are not one.
-/

open MulOpposite RightGradedModuleCat

namespace Checks.GradedBimoduleActions

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  {ℬ : ℤ → Submodule k Aᵐᵒᵖ} {Λ : Type*} [AddCommGroupWithOne Λ] [DecidableEq Λ]

/-- An algebra with the multiplication from the left as both of its actions is a graded bimodule
only if it is commutative. -/
theorem mul_comm_of_left_mul (G : GradedBimodule 𝒜 ℬ Λ) (e : G.carrier ≃+ A)
    (hl : ∀ a p, e (a • p) = a * e p) (hr : ∀ b p, e (op (op b) • p) = b * e p) (a b : A) :
    a * b = b * a := by
  simpa [hl, hr] using congrArg e (smul_comm a (op (op b)) (e.symm 1))

/-- The matrices of size two with two actions by multiplication from the left are no graded
bimodule. -/
theorem not_exists_matrix {𝒜 : ℤ → Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)}
    {ℬ : ℤ → Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ} (G : GradedBimodule 𝒜 ℬ Λ) :
    ¬ ∃ e : G.carrier ≃+ Matrix (Fin 2) (Fin 2) ℚ,
      (∀ a p, e (a • p) = a * e p) ∧ ∀ b p, e (op (op b) • p) = b * e p := by
  rintro ⟨e, hl, hr⟩
  have h := congrFun₂ (mul_comm_of_left_mul G e hl hr (.single 0 1 1) (.single 1 0 1)) 0 0
  simp at h

end Checks.GradedBimoduleActions
