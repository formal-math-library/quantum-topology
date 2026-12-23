import Canon.Lemmas.ComplementaryLemmas.WeylCharacter.GLThree
import Canon.Lemmas.ComplementaryLemmas.WeylCharacter.Uniqueness

/-!
# The character of the adjoint representation of `GL₃`

The adjoint representation of `GL₃` on the matrices of trace zero has the highest weight
`(1, 0, -1)`.  Its character is the sum of the six roots and twice the weight zero, so the
multiplicity of the weight zero is two.
-/

open AddMonoidAlgebra (single)
open LaurentPolynomial RootPairing RootPairingExamples

namespace ComplementaryLemmas.GLThree

/-- The character of the matrices of trace zero: the six roots, and twice the weight zero. -/
noncomputable def adjointCharacter : ℤ × ℤ × ℤ →₀ ℤ :=
  .single (0, 0, 0) 2 + .single (1, -1, 0) 1 + .single (0, 1, -1) 1 + .single (1, 0, -1) 1 +
    .single (-1, 1, 0) 1 + .single (0, -1, 1) 1 + .single (-1, 0, 1) 1

/-- The sum of the roots and twice the weight zero satisfies Weyl's character formula. -/
theorem isWeylCharacter_adjointCharacter :
    IsWeylCharacter gl3Base (1, 0, -1) adjointCharacter := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have hi : i = 0 ∨ i = 1 := by simpa [gl3Base] using hi
    rcases hi with rfl | rfl <;> decide
  · have h : (adjointCharacter.sum fun μ n => single μ (n : ℤ[T;T⁻¹])) =
        single (0, 0, 0) 2 + single (1, -1, 0) 1 + single (0, 1, -1) 1 + single (1, 0, -1) 1 +
          single (-1, 1, 0) 1 + single (0, -1, 1) 1 + single (-1, 0, 1) 1 := by
      let f : (ℤ × ℤ × ℤ →₀ ℤ) →+ AddMonoidAlgebra ℤ[T;T⁻¹] (ℤ × ℤ × ℤ) :=
        Finsupp.liftAddHom fun μ => (AddMonoidAlgebra.singleAddHom μ).comp (Int.castAddHom _)
      have hf (μ : ℤ × ℤ × ℤ) (n : ℤ) : f (.single μ n) = single μ (n : ℤ[T;T⁻¹]) :=
        Finsupp.liftAddHom_apply_single ..
      change f adjointCharacter = _
      simp only [adjointCharacter, map_add, hf, Int.cast_one, Int.cast_ofNat]
    have h₂ (x : ℤ × ℤ × ℤ) : single x (2 : ℤ[T;T⁻¹]) = single x 1 + single x 1 := by
      rw [← AddMonoidAlgebra.single_add, one_add_one_eq_two]
    rw [h, h₂, show (0 : ℤ × ℤ × ℤ) = (0, 0, 0) from rfl, weylAlternant_eq, weylAlternant_eq]
    simp only [add_mul, mul_add, mul_sub, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk]
    norm_num
    abel

/-- **The multiplicity of the weight zero** in the adjoint representation of `GL₃` is two. -/
theorem weightMultiplicity_adjoint_zero : weightMultiplicity gl3Base (1, 0, -1) 0 = 2 :=
  (isWeylCharacter_adjointCharacter.weightMultiplicity_eq 0).trans (by
    rw [show (0 : ℤ × ℤ × ℤ) = (0, 0, 0) from rfl]
    simp [adjointCharacter])

end ComplementaryLemmas.GLThree
