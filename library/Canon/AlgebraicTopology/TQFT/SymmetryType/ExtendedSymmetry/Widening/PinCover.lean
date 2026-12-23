/-
The covering of the orthogonal group by the group `Pin⁺`: surjectivity and kernel.
-/
import Canon.Lemmas.SymmetryType.PinReflection
import Canon.AlgebraicTopology.TQFT.SymmetryType.Basic.Widening.FurtherChecks2

/-!
# The covering `Pin⁺ₙ → O(n)` is onto, with kernel `{1, -1}`

The homomorphism `pinPlusCover n : Pin⁺ₙ → O(n)` is the twisted adjoint action of `Pin⁺ₙ` on `ℝⁿ`
in matrix form.  By the Cartan–Dieudonné theorem it is surjective
(`CliffordAlgebra.pinPlusCover_surjective`); its kernel is `{1, -1}`
(`CliffordAlgebra.pinPlusCover_eq_one_iff`); and `Spinₙ` maps onto the matrices of determinant
`1` (`CliffordAlgebra.exists_spin_pinPlusCover_eq`).
-/

open Matrix

noncomputable section

namespace CliffordAlgebra

variable {n : ℕ}

/-- The matrix covered by an element of `Pin⁺ₙ` is the matrix of its twisted adjoint action. -/
theorem toLin'_pinPlusCover (u : pinPlus n) :
    Matrix.toLin' (pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ) =
      (PinTwistedAdjoint.twistedAdjoint (sumSquaresForm n) u : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
  change Matrix.toLin' (LinearMap.toMatrix'
    (PinTwistedAdjoint.twistLin (sumSquaresForm n)
      (u : (CliffordAlgebra (sumSquaresForm n))ˣ))) = _
  rw [Matrix.toLin'_toMatrix']
  rfl

/-- The homomorphism `Pin⁺ₙ → O(n)` is surjective: every orthogonal matrix is a product of
reflections, and a reflection is covered by a unit vector. -/
theorem pinPlusCover_surjective (n : ℕ) : Function.Surjective (pinPlusCover n) := by
  intro A
  have h1 : (A : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin n) ℝ).1 A.2
  have h2 : (A : Matrix (Fin n) (Fin n) ℝ)ᵀ * (A : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (mem_orthogonalGroup_iff' (Fin n) ℝ).1 A.2
  let f : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℝ))
      (Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℝ)ᵀ)
      (by rw [← Matrix.toLin'_mul, h1, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, h2, Matrix.toLin'_one])
  have hf : ∀ v, sumSquaresForm n (f v) = sumSquaresForm n v := fun v => by
    change sumSquaresForm n ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) = _
    rw [sumSquaresForm_apply, sumSquaresForm_apply, dotProduct_mulVec, ← mulVec_transpose,
      mulVec_mulVec, h2, one_mulVec]
  obtain ⟨u, hu⟩ := PinTwistedAdjoint.mem_range_twistedAdjoint n 1 (Or.inl rfl) f hf
  refine ⟨u, Subtype.ext ?_⟩
  apply Matrix.toLin'.injective
  rw [toLin'_pinPlusCover]
  exact congrArg (fun g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) => (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) hu

/-- The kernel of the homomorphism `Pin⁺ₙ → O(n)` is `{1, -1}`. -/
theorem pinPlusCover_eq_one_iff (u : pinPlus n) :
    pinPlusCover n u = 1 ↔ u = 1 ∨ u = pinPlusNegOne n := by
  constructor
  · intro hu
    have hker : u ∈ (PinTwistedAdjoint.twistedAdjoint (sumSquaresForm n)).ker := by
      rw [MonoidHom.mem_ker]
      apply LinearEquiv.toLinearMap_injective
      rw [← toLin'_pinPlusCover, hu, OneMemClass.coe_one, Matrix.toLin'_one]
      rfl
    rcases PinTwistedAdjoint.eq_one_or_neg_of_mem_ker n (Or.inl rfl) u hker with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (rfl | rfl)
    · exact map_one _
    · exact MonoidHom.mem_ker.mp (pinPlusNegOne n).2

/-- The group `Spinₙ` maps onto the orthogonal matrices of determinant `1`. -/
theorem exists_spin_pinPlusCover_eq (A : orthogonalGroup (Fin n) ℝ)
    (hA : (A : Matrix (Fin n) (Fin n) ℝ).det = 1) :
    ∃ g : spinOfPinPlus n, pinPlusCover n g = A := by
  obtain ⟨u, rfl⟩ := pinPlusCover_surjective n A
  exact ⟨⟨u, (mem_spinOfPinPlus_iff_det u).mpr hA⟩, rfl⟩

end CliffordAlgebra
