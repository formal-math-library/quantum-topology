import Canon.AlgebraicTopology.OrthogonalSpace.Clifford
import Mathlib.Analysis.InnerProductSpace.l2Space

open CliffordAlgebra InnerProductSpace
open scoped lp

noncomputable section

namespace CliffordPinInfinite

/-- The space `ℓ²(ℕ, ℝ)` is not finite-dimensional: its standard Hilbert basis is a linearly
independent family indexed by the infinite type `ℕ`. This negates, at the instance of this file,
the standing assumption of the source that inner product spaces are finite-dimensional.
See more: Schwede, Global homotopy theory, p. 139, prose (within Example 2.3.10).
Catalogue: ht-def-pin-group. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ ℓ²(ℕ, ℝ) := fun _ =>
  have := (default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)).orthonormal.linearIndependent.finite
  not_finite ℕ

/-- In `Cl(V)` a unit vector `[v]` is no real scalar `r · 1`, for any real inner product space
`V`: its square is `-1`, and no real number squares to `-1`.
See more: Schwede, Global homotopy theory, p. 139, prose (within Example 2.3.10).

Catalogue: ht-def-pin-group. -/
theorem ι_ne_algebraMap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : V)
    (hv : ‖v‖ = 1) (r : ℝ) :
    ι (negNormSq V) v ≠ algebraMap ℝ (CliffordAlgebra (negNormSq V)) r := by
  intro h
  have hsq : ι (negNormSq V) v * ι (negNormSq V) v =
      algebraMap ℝ (CliffordAlgebra (negNormSq V)) (-1) := by
    rw [ι_sq_scalar]
    congr 1
    simp [negNormSq, hv]
  rw [h, ← map_mul] at hsq
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have h' := congrArg (equivExterior (negNormSq V)) hsq
  simp only [equivExterior, changeFormEquiv_apply, changeForm_algebraMap] at h'
  have hr := (ExteriorAlgebra.algebraMap_leftInverse (R := ℝ) V).injective h'
  nlinarith [mul_self_nonneg r]

/-- At `V = ℓ²(ℕ, ℝ)`, which is not finite-dimensional, `Pin(V)` holds an element whose value
in `Cl(V)` is `[e₀]`, for the first vector `e₀` of the standard Hilbert basis, and that value
is no real scalar: `Pin(ℓ²(ℕ, ℝ))` is more than `{±1}`.
See more: Schwede, Global homotopy theory, p. 139, prose (within Example 2.3.10).
Catalogue: ht-def-pin-group. -/
theorem pin_l2_unit_vector :
    ¬ FiniteDimensional ℝ ℓ²(ℕ, ℝ) ∧
      ∃ x ∈ pin ℓ²(ℕ, ℝ),
        (x : CliffordAlgebra (negNormSq ℓ²(ℕ, ℝ))) =
            ι _ ((default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) 0) ∧
          ∀ r : ℝ, (x : CliffordAlgebra (negNormSq ℓ²(ℕ, ℝ))) ≠ algebraMap ℝ _ r := by
  set v := (default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) 0
  have hv : ‖v‖ = 1 := (HilbertBasis.orthonormal _).1 0
  have hsq : ι (negNormSq ℓ²(ℕ, ℝ)) v * ι (negNormSq ℓ²(ℕ, ℝ)) v = -1 := by
    have hQ : negNormSq ℓ²(ℕ, ℝ) v = -1 := by simp [negNormSq, hv]
    rw [ι_sq_scalar, hQ, map_neg, map_one]
  let u : (CliffordAlgebra (negNormSq ℓ²(ℕ, ℝ)))ˣ :=
    ⟨ι _ v, -ι _ v, by rw [mul_neg, hsq, neg_neg], by rw [neg_mul, hsq, neg_neg]⟩
  exact ⟨not_finiteDimensional_l2, u, Subgroup.subset_closure (Or.inr ⟨v, hv, rfl⟩), rfl,
    ι_ne_algebraMap v hv⟩

/-- `Pin(φ)` evaluated at `V = W = ℓ²(ℕ, ℝ)` (not finite-dimensional) and the isometry `φ = -1`:
it sends the element `[e₀]` of `Pin(ℓ²(ℕ, ℝ))` to `[-e₀] = -[e₀]`, and `-[e₀] ≠ [e₀]`.
See more: Schwede, Global homotopy theory, p. 139, prose (within Example 2.3.10).
Catalogue: ht-def-pin-group. -/
theorem pinMap_neg_l2 :
    ¬ FiniteDimensional ℝ ℓ²(ℕ, ℝ) ∧
      ∃ x : pin ℓ²(ℕ, ℝ),
        ((x : (CliffordAlgebra (negNormSq ℓ²(ℕ, ℝ)))ˣ) :
            CliffordAlgebra (negNormSq ℓ²(ℕ, ℝ))) =
            ι _ ((default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) 0) ∧
          ((pinMap ℓ²(ℕ, ℝ) (LinearIsometryEquiv.neg ℝ).toLinearIsometry x :
              (CliffordAlgebra (negNormSq ℓ²(ℕ, ℝ)))ˣ) :
            CliffordAlgebra (negNormSq ℓ²(ℕ, ℝ))) =
            -ι _ ((default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) 0) ∧
          -ι (negNormSq ℓ²(ℕ, ℝ)) ((default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) 0) ≠
            ι _ ((default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) 0) := by
  obtain ⟨-, y, hy, hyv, -⟩ := pin_l2_unit_vector
  refine ⟨not_finiteDimensional_l2, ⟨y, hy⟩, hyv, ?_, ?_⟩
  · change CliffordAlgebra.map _ (y : CliffordAlgebra (negNormSq ℓ²(ℕ, ℝ))) = _
    rw [hyv, map_apply_ι]
    exact (map_neg _ _)
  · intro h
    have h2 : (2 : ℝ) • ι (negNormSq ℓ²(ℕ, ℝ)) ((default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) 0) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h]
      exact neg_add_cancel _
    rw [smul_eq_zero] at h2
    rcases h2 with h2 | h2
    · norm_num at h2
    · exact ι_ne_algebraMap _ ((HilbertBasis.orthonormal _).1 0) 0 (by rw [h2, map_zero])

/-- The printed case given back: at `ℝ¹`, which is finite-dimensional, `Pin(ℝ¹)` holds the unit
vector `[e₀]`, which is no real scalar.
See more: Schwede, Global homotopy theory, p. 139, prose (within Example 2.3.10).
Catalogue: ht-def-pin-group. -/
theorem pin_euclidean_one_unit_vector :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)) ∧
      ∃ x ∈ pin (EuclideanSpace ℝ (Fin 1)),
        (x : CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin 1)))) =
            ι _ (EuclideanSpace.single 0 1) ∧
          ∀ r : ℝ, (x : CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin 1)))) ≠
            algebraMap ℝ _ r := by
  have hv : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  have hsq : ι (negNormSq (EuclideanSpace ℝ (Fin 1))) (EuclideanSpace.single 0 1) *
      ι (negNormSq (EuclideanSpace ℝ (Fin 1))) (EuclideanSpace.single 0 1) = -1 := by
    have hQ : negNormSq (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 1) = -1 := by
      simp [negNormSq, hv]
    rw [ι_sq_scalar, hQ, map_neg, map_one]
  let u : (CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin 1))))ˣ :=
    ⟨ι _ (EuclideanSpace.single 0 1), -ι _ (EuclideanSpace.single 0 1),
      by rw [mul_neg, hsq, neg_neg], by rw [neg_mul, hsq, neg_neg]⟩
  exact ⟨inferInstance, u, Subgroup.subset_closure (Or.inr ⟨_, hv, rfl⟩), rfl,
    ι_ne_algebraMap _ hv⟩

end CliffordPinInfinite
