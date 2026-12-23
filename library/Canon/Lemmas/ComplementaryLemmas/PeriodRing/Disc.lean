import Canon.Lemmas.ComplementaryLemmas.PeriodRing.CompletedTensor
import Canon.Lemmas.ComplementaryLemmas.PeriodRing.Restricted
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# The completed tensor product with the ring of the closed disc

Let `R` be a `p`-adically complete algebra over `W`, and let `W⟨T⟩` be the `p`-adic completion of
`W[T]`. The `p`-adic completion of `W⟨T⟩ ⊗ R` has the coordinate `T ⊗ 1 - 1 ⊗ a` over `R`, for
every `a` in `R`: it is the ring `R⟨T⟩` of restricted power series.
-/

open Polynomial TensorProduct

namespace ComplementaryLemmas.PeriodRing

variable (W R : Type*) [CommRing W] [CommRing R] [Algebra W R] (p : ℕ)

/-- The ring `W⟨T⟩` of the closed disc: the `p`-adic completion of the polynomial ring `W[T]`. -/
abbrev Disc : Type _ := AdicCompletion (Ideal.span {(p : W[X])}) W[X]

/-- The `p`-adic completion of `W⟨T⟩ ⊗ R`. -/
abbrev DiscTensor : Type _ := CompletedTensor W W[X] R p

/-- The map from `R` to the `p`-adic completion of `W⟨T⟩ ⊗ R`, `r ↦ 1 ⊗ r`. -/
noncomputable abbrev discTensorMap : R →+* DiscTensor W R p := completedTensorMap W W[X] R p

/-- For `R` `p`-adically complete and `a` in `R`, the element `T ⊗ 1 - 1 ⊗ a` is a coordinate over
`R` of the `p`-adic completion of `W⟨T⟩ ⊗ R`. -/
theorem isCoordinate_discTensor [IsAdicComplete (Ideal.span {(p : R)}) R] (a : R) :
    IsCoordinate (discTensorMap W R p)
      (algebraMap (Disc W p ⊗[W] R) (DiscTensor W R p)
        (algebraMap W[X] (Disc W p) X ⊗ₜ 1 - 1 ⊗ₜ a)) := by
  rw [← toCompletedTensor_sub]
  refine .completedTensor p ?_
  let e : R[X] ≃ₐ[W] W[X] ⊗[W] R :=
    (polyEquivTensor W R).trans (Algebra.TensorProduct.comm W R W[X])
  have hC (r : R) : e (Polynomial.C r) = 1 ⊗ₜ r := by
    simp [e, polyEquivTensor_apply]
  have hX : e X = X ⊗ₜ 1 := by
    simp [e, polyEquivTensor_apply]
  have h := (isCoordinate_X_sub_C a).comp_ringEquiv e.toRingEquiv
  rwa [show (e.toRingEquiv : R[X] →+* W[X] ⊗[W] R).comp Polynomial.C =
      (Algebra.TensorProduct.includeRight : R →ₐ[W] W[X] ⊗[W] R).toRingHom from RingHom.ext hC,
    show e.toRingEquiv (X - Polynomial.C a) = X ⊗ₜ 1 - 1 ⊗ₜ a by
      rw [← hC, ← hX]; exact map_sub e _ _] at h

end ComplementaryLemmas.PeriodRing
