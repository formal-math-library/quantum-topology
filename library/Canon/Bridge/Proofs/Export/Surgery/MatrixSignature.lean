import Canon.Bridge.Proofs.LMO.Geometry
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FlatResidue

/-!
# The signature of an integer matrix, read in both parts of the library

The signature of a symmetric integer matrix counted by the eigenvalues of the matrix with real
entries is the signature of its real form, so a form that vanishes on a coordinate subspace and on
the orthogonal of that subspace has signature zero.

## Main results

* `Export.signature_map_intCast_eq_integralFormSignature`: the two signatures agree.
* `Export.signature_map_intCast_eq_zero_of_isotropic`: the vanishing criterion.
-/

noncomputable section

open Matrix

namespace Export

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a symmetric integer matrix, the eigenvalue count of the matrix with real entries is the
signature of its real quadratic form. -/
theorem signature_map_intCast_eq_integralFormSignature {A : Matrix n n ℤ} (hA : A.IsSymm) :
    (A.map (Int.cast : ℤ → ℝ)).signature = Canon.IntegralForm.signature A := by
  rw [Matrix.signature, Canon.IntegralForm.posInertia_map_intCast hA,
    Canon.IntegralForm.negInertia_map_intCast hA]
  rfl

/-- A symmetric integer matrix with a vanishing block on `s`, whose form vanishes on the vectors
whose image vanishes on `s`, has signature zero. -/
theorem signature_map_intCast_eq_zero_of_isotropic {A : Matrix n n ℤ} (hA : A.IsSymm)
    (s : Finset n) (h₀ : ∀ i ∈ s, ∀ j ∈ s, A i j = 0)
    (h : ∀ x : n → ℝ, (∀ i ∈ s, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i = 0) →
      x ⬝ᵥ (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = 0) :
    (A.map (Int.cast : ℤ → ℝ)).signature = 0 := by
  rw [signature_map_intCast_eq_integralFormSignature hA]
  refine Canon.IntegralForm.signature_eq_zero_of_isotropic hA s h₀ fun x hx => ?_
  rw [Canon.IntegralForm.realForm_eq_dotProduct]
  exact h x hx

end Export
