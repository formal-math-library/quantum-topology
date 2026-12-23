import Canon.Lemmas.QuantumTorus.FractionField
import Mathlib.Data.Matrix.Mul

/-!
# The standard toric frame of an integer matrix

For a commutative domain `k` with a unit `v` and a square integer matrix `Λ` indexed by a finite
type `ι`, the quantum torus of the lattice `ι → ℤ` with the form `(α, β) ↦ α ⬝ᵥ Λ *ᵥ β` embeds in
its skew field of fractions. The images `monomial v Λ α` of its generators multiply by the rule
`monomial α * monomial β = v ^ (α ⬝ᵥ Λ *ᵥ β) • monomial (α + β)`, are linearly independent over
`k`, and every element of the skew field is a left fraction of elements of their span. These are
the properties asked of the toric frame of a quantum seed, so that every compatible pair has a
quantum seed.

## Main definitions and results

* `Cluster.TorusModel.form Λ`: the biadditive form with Gram matrix `Λ`.
* `Cluster.TorusModel.monomial v Λ α`: the monomial of the lattice vector `α`.
* `Cluster.TorusModel.monomial_mul`, `Cluster.TorusModel.linearIndependent_monomial`,
  `Cluster.TorusModel.exists_fraction`: the three properties above.
-/

namespace Cluster

namespace TorusModel

open Matrix Skein

variable {ι : Type*} [Fintype ι]

/-- The biadditive form `(α, β) ↦ α ⬝ᵥ Λ *ᵥ β` on the lattice `ι → ℤ`, whose Gram matrix in the
standard basis is the integer matrix `Λ`. -/
def form (Λ : Matrix ι ι ℤ) : (ι → ℤ) →+ (ι → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun α => AddMonoidHom.mk' (fun β => α ⬝ᵥ Λ *ᵥ β)
    fun β γ => by rw [mulVec_add, dotProduct_add])
    fun α β => by
      ext γ
      simp [add_dotProduct]

/-- The value of the form of a matrix. -/
@[simp]
theorem form_apply (Λ : Matrix ι ι ℤ) (α β : ι → ℤ) : form Λ α β = α ⬝ᵥ Λ *ᵥ β :=
  rfl

/-- On the standard basis the form of a matrix takes the entries of the matrix. -/
theorem form_single [DecidableEq ι] (Λ : Matrix ι ι ℤ) (i j : ι) :
    form Λ (Pi.single i 1) (Pi.single j 1) = Λ i j := by
  simp [form_apply]

variable {k : Type*} [CommRing k] [IsDomain k] (v : kˣ) (Λ : Matrix ι ι ℤ)

/-- The monomial of a lattice vector `α` in the skew field of fractions of the quantum torus of
the matrix `Λ`: the image of the generator attached to `α`. -/
noncomputable def monomial (α : ι → ℤ) : QuantumTorus.FractionField k v (form Λ) :=
  QuantumTorus.toFractionField v (form Λ) (QuantumTorus.e v (form Λ) α)

/-- Monomials multiply by the rule of the quantum torus:
`monomial α * monomial β = v ^ (α ⬝ᵥ Λ *ᵥ β) • monomial (α + β)`. -/
theorem monomial_mul (α β : ι → ℤ) :
    monomial v Λ α * monomial v Λ β = (v ^ (α ⬝ᵥ Λ *ᵥ β)) • monomial v Λ (α + β) := by
  rw [monomial, monomial, ← map_mul, QuantumTorus.e_mul_e, map_smul, Units.smul_def]
  rfl

/-- The monomial of the zero vector is `1`. -/
theorem monomial_zero : monomial v Λ 0 = 1 := by
  rw [monomial, QuantumTorus.e_zero, map_one]

/-- The monomials are linearly independent over the ground ring. -/
theorem linearIndependent_monomial : LinearIndependent k (monomial v Λ) :=
  (QuantumTorus.linearIndependent_e (q := v) (ω := form Λ)).map_injOn
    (QuantumTorus.toFractionField v (form Λ)).toLinearMap
    QuantumTorus.toFractionField_injective.injOn

/-- The span of the monomials is the image of the quantum torus in its skew field of
fractions. -/
theorem span_range_monomial :
    Submodule.span k (Set.range (monomial v Λ)) =
      LinearMap.range (QuantumTorus.toFractionField (R := k) v (form Λ)).toLinearMap := by
  have h : Set.range (monomial v Λ) =
      (QuantumTorus.toFractionField (R := k) v (form Λ)).toLinearMap ''
        Set.range (QuantumTorus.e v (form Λ)) := by
    rw [← Set.range_comp]
    rfl
  rw [h, Submodule.span_image, QuantumTorus.span_e, Submodule.map_top]

/-- Every element of the skew field of fractions of the quantum torus of a matrix is a left
fraction `a⁻¹ * b` of elements of the span of the monomials. -/
theorem exists_fraction (x : QuantumTorus.FractionField k v (form Λ)) :
    ∃ a ∈ Submodule.span k (Set.range (monomial v Λ)),
      ∃ b ∈ Submodule.span k (Set.range (monomial v Λ)), a ≠ 0 ∧ x = a⁻¹ * b := by
  obtain ⟨P, Q, hQ, rfl⟩ := QuantumTorus.FractionField.exists_eq_inv_mul x
  refine ⟨QuantumTorus.toFractionField v (form Λ) Q, ?_,
    QuantumTorus.toFractionField v (form Λ) P, ?_, QuantumTorus.toFractionField_ne_zero hQ, rfl⟩
  · rw [span_range_monomial]
    exact ⟨_, rfl⟩
  · rw [span_range_monomial]
    exact ⟨_, rfl⟩

end TorusModel

end Cluster
