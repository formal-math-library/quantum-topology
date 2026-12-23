import Canon.Bridge.Proofs.Export.Surgery.MatrixSignature
import Canon.Export.Surgery.SignatureIsotropic.Statements

/-!
# Signature zero from an isotropic coordinate subspace: proof
-/

open Matrix

namespace Export

/-- A symmetric integer matrix with a vanishing diagonal block on `S`, whose real form vanishes on
the orthogonal of the coordinate subspace on `S`, has signature zero.

Route: the eigenvalue count of the matrix with real entries is the difference of the two indices
of inertia of its real form (`Export.signature_map_intCast_eq_integralFormSignature`, by
Sylvester's law), which vanishes by `Canon.IntegralForm.signature_eq_zero_of_isotropic`: the form
splits as its restrictions to the coordinate subspace and to its orthogonal, both zero. -/
theorem signature_eq_zero_of_isotropic_proved {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (hA : A.IsSymm) (S : Finset n)
    (hS : ∀ i ∈ S, ∀ j ∈ S, A i j = 0)
    (hW : ∀ x : n → ℝ, (∀ i ∈ S, (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i = 0) →
      x ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) = 0) :
    (A.map (Int.cast : ℤ → ℝ)).signature = 0 :=
  signature_map_intCast_eq_zero_of_isotropic hA S hS hW

end Export
