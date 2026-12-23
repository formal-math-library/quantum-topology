import Canon.AlgebraicTopology.OrthogonalSpace.Clifford
import Mathlib.Analysis.InnerProductSpace.l2Space

open CliffordAlgebra InnerProductSpace
open scoped lp TensorProduct RealInnerProductSpace

noncomputable section

namespace CliffordSpincInfinite

/-- The space `ℓ²(ℕ, ℝ)` is not finite-dimensional: its standard Hilbert basis is a linearly
independent family indexed by the infinite type `ℕ`. This negates, at the instance of this file,
the standing assumption of the source that inner product spaces are finite-dimensional.
See more: Schwede, Global homotopy theory, p. 140, prose (within Example 2.3.10).
Catalogue: ht-def-spin-c-group. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ ℓ²(ℕ, ℝ) := fun _ =>
  have := (default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)).orthonormal.linearIndependent.finite
  not_finite ℕ

/-- For orthogonal unit vectors `a, b` of any real inner product space `V`, `Spin^c(V)` holds an
element with value `1 ⊗ [a][b]`, and that value is no scalar `z ⊗ 1`: the reversal of `Cl(V)`
fixes the scalars but sends `[a][b]` to `[b][a] = -[a][b]`.
See more: Schwede, Global homotopy theory, p. 140, prose (within Example 2.3.10).

Catalogue: ht-def-spin-c-group. -/
theorem exists_mem_spinc_of_orthonormal {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    ∃ x ∈ spinc V, (x : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) = 1 ⊗ₜ (ι _ a * ι _ b) ∧
      ∀ z : ℂ, (x : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) ≠ z ⊗ₜ 1 := by
  have hsq : ∀ v : V, ‖v‖ = 1 → ι (negNormSq V) v * ι (negNormSq V) v = -1 := fun v hv => by
    have hQ : negNormSq V v = -1 := by simp [negNormSq, hv]
    rw [ι_sq_scalar, hQ, map_neg, map_one]
  let u : ∀ v : V, ‖v‖ = 1 → (ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V))ˣ := fun v hv =>
    ⟨(1 : ℂ) ⊗ₜ[ℝ] ι _ v, (-1 : ℂ) ⊗ₜ[ℝ] ι _ v,
      by rw [Algebra.TensorProduct.tmul_mul_tmul, hsq v hv, one_mul, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg, neg_neg, Algebra.TensorProduct.one_def],
      by rw [Algebra.TensorProduct.tmul_mul_tmul, hsq v hv, mul_one, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg, neg_neg, Algebra.TensorProduct.one_def]⟩
  have hx : ((u a ha * u b hb : (ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V))ˣ) :
      ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) = 1 ⊗ₜ (ι _ a * ι _ b) := by
    rw [Units.val_mul]
    change ((1 : ℂ) ⊗ₜ[ℝ] ι _ a) * ((1 : ℂ) ⊗ₜ[ℝ] ι _ b) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hpol : QuadraticMap.polar (negNormSq V) a b = 0 := by
    simp only [negNormSq, QuadraticMap.polar, neg_apply,
      LinearMap.BilinMap.toQuadraticMap_apply, innerₗ_apply_apply, inner_add_left,
      inner_add_right, real_inner_comm a b, hab]
    ring
  have hanti : ι (negNormSq V) b * ι _ a = -(ι _ a * ι _ b) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ι_mul_ι_add_swap, hpol, map_zero]
  refine ⟨u a ha * u b hb, ⟨mul_mem (Subgroup.subset_closure (Or.inr ⟨a, ha, rfl⟩))
    (Subgroup.subset_closure (Or.inr ⟨b, hb, rfl⟩)), Units.ext ?_⟩, hx, ?_⟩
  · rw [Units.coe_map, MonoidHom.coe_coe, MonoidHom.id_apply, hx,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_mul, involute_ι, involute_ι,
      neg_mul_neg]
  · intro z hz
    have hR := congrArg (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
      (reverse (Q := negNormSq V))) (hx.symm.trans hz)
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply,
      reverse.map_mul, reverse_ι, reverse_ι, reverse.map_one, hanti, ← hz, hx] at hR
    have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    have h3 : -(ι (negNormSq V) a * ι _ b) = ι _ a * ι _ b :=
      Algebra.TensorProduct.includeRight_injective (A := ℂ) (algebraMap ℝ ℂ).injective hR
    have hwc : ι (negNormSq V) a * ι _ b * (ι _ b * ι _ a) = 1 := by
      rw [mul_assoc, ← mul_assoc (ι _ b), hsq b hb, neg_one_mul, mul_neg, hsq a ha, neg_neg]
    have h4 := congrArg (· * (ι (negNormSq V) b * ι _ a)) h3
    simp only [neg_mul, hwc] at h4
    have := (algebraMap ℝ (CliffordAlgebra (negNormSq V))).injective
      (show algebraMap ℝ _ (-1) = algebraMap ℝ _ 1 by rw [map_neg, map_one]; exact h4)
    norm_num at this

/-- At `V = ℓ²(ℕ, ℝ)`, which is not finite-dimensional, `Spin^c(V)` holds the element
`1 ⊗ [e₀][e₁]`, for the first two vectors of the standard Hilbert basis, and it is no scalar.
See more: Schwede, Global homotopy theory, p. 140, prose (within Example 2.3.10).
Catalogue: ht-def-spin-c-group. -/
theorem spinc_l2_even_element :
    ¬ FiniteDimensional ℝ ℓ²(ℕ, ℝ) ∧
      ∃ x ∈ spinc ℓ²(ℕ, ℝ),
        (x : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq ℓ²(ℕ, ℝ))) =
            1 ⊗ₜ (ι _ ((default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) 0) *
              ι _ ((default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) 1)) ∧
          ∀ z : ℂ, (x : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq ℓ²(ℕ, ℝ))) ≠ z ⊗ₜ 1 :=
  ⟨not_finiteDimensional_l2, exists_mem_spinc_of_orthonormal _ _
    ((HilbertBasis.orthonormal _).1 0) ((HilbertBasis.orthonormal _).1 1)
    ((HilbertBasis.orthonormal _).2 (by decide : (0 : ℕ) ≠ 1))⟩

/-- The same statement at a finite-dimensional instance: at `ℝ²`, `Spin^c(ℝ²)` holds
`1 ⊗ [e₀][e₁]`, which is no scalar.
See more: Schwede, Global homotopy theory, p. 140, prose (within Example 2.3.10).
Catalogue: ht-def-spin-c-group. -/
theorem spinc_euclidean_two_even_element :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ x ∈ spinc (EuclideanSpace ℝ (Fin 2)),
        (x : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin 2)))) =
            1 ⊗ₜ (ι _ (EuclideanSpace.single 0 1) * ι _ (EuclideanSpace.single 1 1)) ∧
          ∀ z : ℂ, (x : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin 2)))) ≠
            z ⊗ₜ 1 :=
  ⟨inferInstance, exists_mem_spinc_of_orthonormal _ _
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0)
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1)
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).2 (by decide : (0 : Fin 2) ≠ 1))⟩

end CliffordSpincInfinite
