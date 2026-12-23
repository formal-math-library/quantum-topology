import Canon.AlgebraicTopology.OrthogonalSpace.Clifford
import Mathlib.Analysis.InnerProductSpace.l2Space

open CliffordAlgebra InnerProductSpace
open scoped lp TensorProduct

noncomputable section

namespace CliffordPincInfinite

/-- The space `ℓ²(ℕ, ℝ)` is not finite-dimensional: its standard Hilbert basis is a linearly
independent family indexed by the infinite type `ℕ`. This negates, at the instance of this file,
the standing assumption of the source that inner product spaces are finite-dimensional.
See more: Schwede, Global homotopy theory, p. 140, prose (within Example 2.3.10).
Catalogue: ht-def-pin-c-group. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ ℓ²(ℕ, ℝ) := fun _ =>
  have := (default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)).orthonormal.linearIndependent.finite
  not_finite ℕ

/-- For a unit vector `v` of any real inner product space `V`, `Pin^c(V)` holds an element with
value `1 ⊗ [v]`, and that element is not in `Spin^c(V)` (its grading involution is `-1 ⊗ [v]`).
See more: Schwede, Global homotopy theory, p. 140, prose (within Example 2.3.10).

Catalogue: ht-def-pin-c-group. -/
theorem exists_vec_mem_pinc {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : V)
    (hv : ‖v‖ = 1) :
    ∃ x ∈ pinc V, (x : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) = 1 ⊗ₜ ι _ v ∧ x ∉ spinc V := by
  have hsq : ι (negNormSq V) v * ι (negNormSq V) v = -1 := by
    have hQ : negNormSq V v = -1 := by simp [negNormSq, hv]
    rw [ι_sq_scalar, hQ, map_neg, map_one]
  let u : (ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V))ˣ :=
    ⟨(1 : ℂ) ⊗ₜ[ℝ] ι _ v, (-1 : ℂ) ⊗ₜ[ℝ] ι _ v,
      by rw [Algebra.TensorProduct.tmul_mul_tmul, hsq, one_mul, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg, neg_neg, Algebra.TensorProduct.one_def],
      by rw [Algebra.TensorProduct.tmul_mul_tmul, hsq, mul_one, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg, neg_neg, Algebra.TensorProduct.one_def]⟩
  refine ⟨u, Subgroup.subset_closure (Or.inr ⟨v, hv, rfl⟩), rfl, ?_⟩
  rintro ⟨-, h⟩
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have h2 : (1 : ℂ) ⊗ₜ[ℝ] (-ι (negNormSq V) v) = 1 ⊗ₜ ι (negNormSq V) v := by
    simpa [u] using congrArg Units.val h
  have h3 : -ι (negNormSq V) v = ι (negNormSq V) v :=
    Algebra.TensorProduct.includeRight_injective (A := ℂ) (algebraMap ℝ ℂ).injective h2
  have h4 := congrArg (· * ι (negNormSq V) v) h3
  simp only [neg_mul, hsq, neg_neg] at h4
  have := (algebraMap ℝ (CliffordAlgebra (negNormSq V))).injective
    (show algebraMap ℝ _ (-1) = algebraMap ℝ _ 1 by rw [map_neg, map_one]; exact h4.symm)
  norm_num at this

/-- At `V = ℓ²(ℕ, ℝ)`, which is not finite-dimensional, `Pin^c(V)` holds the element
`1 ⊗ [e₀]`, for the vector `e₀` at index 0 of the `default` Hilbert basis, and that element is not
in
`Spin^c(V)`.
See more: Schwede, Global homotopy theory, p. 140, prose (within Example 2.3.10).
Catalogue: ht-def-pin-c-group. -/
theorem pinc_l2_unit_vector :
    ¬ FiniteDimensional ℝ ℓ²(ℕ, ℝ) ∧
      ∃ x ∈ pinc ℓ²(ℕ, ℝ),
        (x : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq ℓ²(ℕ, ℝ))) =
            1 ⊗ₜ ι _ ((default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) 0) ∧
          x ∉ spinc ℓ²(ℕ, ℝ) :=
  ⟨not_finiteDimensional_l2, exists_vec_mem_pinc _ ((HilbertBasis.orthonormal _).1 0)⟩

/-- The printed case given back: at `ℝ¹`, which is finite-dimensional, `Pin^c(ℝ¹)` holds
`1 ⊗ [e₀]`, which is not in `Spin^c(ℝ¹)`.
See more: Schwede, Global homotopy theory, p. 140, prose (within Example 2.3.10).
Catalogue: ht-def-pin-c-group. -/
theorem pinc_euclidean_one_unit_vector :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)) ∧
      ∃ x ∈ pinc (EuclideanSpace ℝ (Fin 1)),
        (x : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin 1)))) =
            1 ⊗ₜ ι _ (EuclideanSpace.single 0 1) ∧
          x ∉ spinc (EuclideanSpace ℝ (Fin 1)) :=
  ⟨inferInstance, exists_vec_mem_pinc _ (by rw [PiLp.norm_single, norm_one])⟩

end CliffordPincInfinite
