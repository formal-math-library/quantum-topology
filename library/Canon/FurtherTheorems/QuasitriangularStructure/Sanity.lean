/-
Tests for quasitriangular structures for a product and a coproduct.
-/
import Canon.Hopf.Quasitriangular.Sanity
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Lemmas.FurtherTheorems.DrinfeldDouble.HopfAlgebraOfEquiv
import Canon.FurtherTheorems.QuasitriangularStructure

/-!
# Tests for quasitriangular structures

For a Hopf algebra these are its universal R-matrices, such as the one of the Drinfeld double.  In
general they make the product and the coproduct fit together, and they satisfy the laws of a
universal R-matrix and the Yang-Baxter equation.  The space `ℚ × ℚ`, with the product of two copies
of the field and the coproduct of their direct sum, has none.
-/

namespace FurtherTheorems.QuasitriangularStructureSanity

open Hopf TensorProduct

/-- For a Hopf algebra the quasitriangular structures are the universal R-matrices. -/
theorem isQuasitriangularStructure_iff {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} : IsQuasitriangularStructure k R ↔ IsUniversalRMatrix k R := by
  refine ⟨fun ⟨B, _, _, φ, hR⟩ => ?_, fun hR => ⟨A, inferInstance, inferInstance,
    BialgEquiv.refl k A, isUniversalRMatrix_map_equiv _ hR⟩⟩
  have h := isUniversalRMatrix_map_equiv φ.symm hR
  rwa [← LinearMap.comp_apply, ← TensorProduct.map_comp,
    show ((φ.symm : B ≃ₐc[k] A) : B →ₗ[k] A) ∘ₗ (φ : A →ₗ[k] B) = LinearMap.id from
      LinearMap.ext φ.symm_apply_apply, TensorProduct.map_id] at h

section Laws

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] [Coalgebra k A] {R : A ⊗[k] A}

/-- The coproduct is multiplicative and unital, and so is the counit. -/
theorem comul_counit_mul (h : IsQuasitriangularStructure k R) :
    (∀ a b : A, Coalgebra.comul (R := k) (a * b) =
      Coalgebra.comul (R := k) a * Coalgebra.comul (R := k) b) ∧
    Coalgebra.comul (R := k) (1 : A) = 1 ∧
    (∀ a b : A, Coalgebra.counit (R := k) (a * b) =
      Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) b) ∧
    Coalgebra.counit (R := k) (1 : A) = 1 := by
  obtain ⟨B, _, _, φ, -⟩ := h
  let _ : HopfAlgebra k A := hopfAlgebraOfEquiv φ.symm
  exact ⟨Bialgebra.comul_mul, Bialgebra.comul_one, Bialgebra.counit_mul, Bialgebra.counit_one⟩

/-- There is an antipode: `∑ S(a₁) a₂ = ε(a) = ∑ a₁ S(a₂)`. -/
theorem exists_antipode (h : IsQuasitriangularStructure k R) :
    ∃ S : A →ₗ[k] A, ∀ a : A,
      LinearMap.mul' k A (S.rTensor A (Coalgebra.comul a)) =
        algebraMap k A (Coalgebra.counit a) ∧
      LinearMap.mul' k A (S.lTensor A (Coalgebra.comul a)) =
        algebraMap k A (Coalgebra.counit a) := by
  obtain ⟨B, _, _, φ, -⟩ := h
  let _ : HopfAlgebra k A := hopfAlgebraOfEquiv φ.symm
  exact ⟨HopfAlgebra.antipode k, fun a => ⟨HopfAlgebra.mul_antipode_rTensor_comul_apply a,
    HopfAlgebra.mul_antipode_lTensor_comul_apply a⟩⟩

/-- The laws of a universal R-matrix: `R` is invertible, `R Δ(x) = Δᵒᵖ(x) R`,
`(Δ ⊗ id)(R) = R₁₃ R₂₃` and `(id ⊗ Δ)(R) = R₁₃ R₁₂`. -/
theorem laws (h : IsQuasitriangularStructure k R) :
    IsUnit R ∧
    (∀ x : A, R * Coalgebra.comul (R := k) x =
      TensorProduct.comm k A A (Coalgebra.comul (R := k) x) * R) ∧
    (Coalgebra.comul (R := k) (A := A)).rTensor A R =
      Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) (AlgHom.id k A) R *
      Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) (AlgHom.id k A) R ∧
    (TensorProduct.assoc k A A A).symm ((Coalgebra.comul (R := k) (A := A)).lTensor A R) =
      Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) (AlgHom.id k A) R *
      R ⊗ₜ[k] (1 : A) := by
  have h' := h
  obtain ⟨B, _, _, φ, -⟩ := h'
  let _ : HopfAlgebra k A := hopfAlgebraOfEquiv φ.symm
  have hR : IsUniversalRMatrix k R := isQuasitriangularStructure_iff.mp h
  exact ⟨hR.isUnit, hR.mul_comul, hR.comul_fst, hR.comul_snd⟩

/-- The Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`. -/
theorem yangBaxter (h : IsQuasitriangularStructure k R) :
    R ⊗ₜ[k] (1 : A) *
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) (AlgHom.id k A) R *
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) (AlgHom.id k A) R =
      Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) (AlgHom.id k A) R *
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) (AlgHom.id k A) R *
        R ⊗ₜ[k] (1 : A) := by
  have h' := h
  obtain ⟨B, _, _, φ, -⟩ := h'
  let _ : HopfAlgebra k A := hopfAlgebraOfEquiv φ.symm
  exact yangBaxter_of_isUniversalRMatrix (isQuasitriangularStructure_iff.mp h)

/-- These laws are all that is asked for: if the coproduct and the counit are multiplicative and
unital, if there is an antipode, and if `R` satisfies the laws of a universal R-matrix, then `R` is
a quasitriangular structure. -/
theorem isQuasitriangularStructure_of_laws
    (comul_mul : ∀ a b : A, Coalgebra.comul (R := k) (a * b) =
      Coalgebra.comul (R := k) a * Coalgebra.comul (R := k) b)
    (comul_one : Coalgebra.comul (R := k) (1 : A) = 1)
    (counit_mul : ∀ a b : A, Coalgebra.counit (R := k) (a * b) =
      Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) b)
    (counit_one : Coalgebra.counit (R := k) (1 : A) = 1) (S : A →ₗ[k] A)
    (left : ∀ a : A, LinearMap.mul' k A (S.rTensor A (Coalgebra.comul a)) =
      algebraMap k A (Coalgebra.counit a))
    (right : ∀ a : A, LinearMap.mul' k A (S.lTensor A (Coalgebra.comul a)) =
      algebraMap k A (Coalgebra.counit a))
    (isUnit : IsUnit R)
    (mul_comul : ∀ x : A, R * Coalgebra.comul (R := k) x =
      TensorProduct.comm k A A (Coalgebra.comul (R := k) x) * R)
    (comul_fst : (Coalgebra.comul (R := k) (A := A)).rTensor A R =
      Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) (AlgHom.id k A) R *
      Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) (AlgHom.id k A) R)
    (comul_snd : (TensorProduct.assoc k A A A).symm
        ((Coalgebra.comul (R := k) (A := A)).lTensor A R) =
      Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) (AlgHom.id k A) R *
      R ⊗ₜ[k] (1 : A)) :
    IsQuasitriangularStructure k R := by
  let _ : HopfAlgebra k A :=
    { Bialgebra.mk' k A counit_one (counit_mul _ _) comul_one (comul_mul _ _) with
      antipode := S
      mul_antipode_rTensor_comul := LinearMap.ext left
      mul_antipode_lTensor_comul := LinearMap.ext right }
  exact isQuasitriangularStructure_iff.mpr ⟨isUnit, mul_comul, comul_fst, comul_snd⟩

end Laws

/-! ### Examples -/

/-- The canonical element `∑ (ε ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` is a quasitriangular structure on the Drinfeld
double of a finite-dimensional Hopf algebra. -/
theorem isQuasitriangularStructure_rMatrix (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : IsQuasitriangularStructure k (DrinfeldDouble.rMatrix k H) :=
  isQuasitriangularStructure_iff.mpr (DrinfeldDouble.isUniversalRMatrix_rMatrix k H)

/-- The group algebra of the group of order two has two quasitriangular structures: `1 ⊗ 1` and
`½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)`. -/
theorem isQuasitriangularStructure_cyclicTwo :
    IsQuasitriangularStructure ℚ (1 : MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ) ∧
      IsQuasitriangularStructure ℚ cyclicTwoRMatrix ∧ cyclicTwoRMatrix ≠ 1 :=
  ⟨isQuasitriangularStructure_iff.mpr (isUniversalRMatrix_one_iff_cocomm.mpr
      fun x => Coalgebra.comm_comul ℚ x),
    isQuasitriangularStructure_iff.mpr isUniversalRMatrix_cyclicTwoRMatrix, cyclicTwoRMatrix_ne_one⟩

/-- The functions on the symmetric group on three letters have none. -/
theorem not_isQuasitriangularStructure_dual_perm
    (R : Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) ⊗[ℚ]
      Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) : ¬ IsQuasitriangularStructure ℚ R :=
  fun h => not_isUniversalRMatrix_dual_perm R (isQuasitriangularStructure_iff.mp h)

/-- Zero is none, unless the ground ring is zero. -/
theorem not_isQuasitriangularStructure_zero {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    [Nontrivial k] : ¬ IsQuasitriangularStructure k (0 : A ⊗[k] A) :=
  fun h => not_isUniversalRMatrix_zero (isQuasitriangularStructure_iff.mp h)

/-- The product and the coproduct must fit together: `ℚ × ℚ`, with the product of two copies of the
field and the coproduct of their direct sum, has no quasitriangular structure.  The counit of its
unit is `2`. -/
theorem not_isQuasitriangularStructure_prod (R : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) :
    ¬ IsQuasitriangularStructure ℚ R := fun h => by
  have h1 := (comul_counit_mul h).2.2.2
  rw [Prod.counit_apply] at h1
  norm_num at h1

end FurtherTheorems.QuasitriangularStructureSanity
