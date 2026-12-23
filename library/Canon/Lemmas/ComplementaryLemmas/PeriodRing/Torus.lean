import Canon.Lemmas.ComplementaryLemmas.PeriodRing.CompletedTensor
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-!
# The completed tensor product with the ring of the torus

Let `R` be a `p`-adically complete algebra over `W`, and let `W⟨T, T⁻¹⟩` be the `p`-adic completion
of the ring of Laurent polynomials over `W`. The `p`-adic completion of `W⟨T, T⁻¹⟩ ⊗ R` has the
coordinate `T ⊗ 1 - 1 ⊗ a` over `R`, for every unit `a` of `R`.
-/

open LaurentPolynomial TensorProduct

namespace ComplementaryLemmas.PeriodRing

/-- For a unit `a`, `T - a` is a coordinate of the ring of Laurent polynomials in `T`. -/
theorem isCoordinate_T_sub_C {R : Type*} [CommRing R] (a : Rˣ) :
    IsCoordinate C (T 1 - C (a : R)) where
  exists_eq f := by
    have hT : (T 1 * T (-1) : R[T;T⁻¹]) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
    have ha : C (a : R) * C ((a⁻¹ : Rˣ) : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    induction f using LaurentPolynomial.induction_on with
    | h_C r => exact ⟨r, 0, by rw [mul_zero, add_zero]⟩
    | h_add hf hg =>
      obtain ⟨b, c, rfl⟩ := hf
      obtain ⟨b', c', rfl⟩ := hg
      exact ⟨b + b', c + c', by rw [map_add]; ring⟩
    | h_C_mul_T n r h =>
      obtain ⟨b, c, h⟩ := h
      refine ⟨b * a, C b + c * T 1, ?_⟩
      rw [T_add, ← mul_assoc, h, map_mul]
      ring
    | h_C_mul_T_Z n r h =>
      obtain ⟨b, c, h⟩ := h
      refine ⟨b * (a⁻¹ : Rˣ), (c - C b * C ((a⁻¹ : Rˣ) : R)) * T (-1), ?_⟩
      rw [sub_eq_add_neg, T_add, ← mul_assoc, h, map_mul]
      linear_combination (C b * C ((a⁻¹ : Rˣ) : R)) * hT - C b * T (-1) * ha
  eq_zero {b c} h := by
    have hb : b = 0 := by simpa using congrArg (LaurentPolynomial.eval₂ (RingHom.id R) a) h
    rw [hb, map_zero, zero_add] at h
    obtain ⟨n, f, hf⟩ := exists_T_pow c
    have h1 : Polynomial.toLaurent ((Polynomial.X - Polynomial.C (a : R)) * f) = 0 := by
      rw [map_mul, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, hf, ← mul_assoc, h,
        zero_mul]
    rw [Polynomial.toLaurent_eq_zero,
      (Polynomial.monic_X_sub_C (a : R)).mul_right_eq_zero_iff] at h1
    rw [h1, map_zero] at hf
    exact ⟨hb, (isUnit_T _).mul_left_eq_zero.1 hf.symm⟩

variable (W R : Type*) [CommRing W] [CommRing R] [Algebra W R] (p : ℕ)

/-- The ring `W⟨T, T⁻¹⟩` of the torus: the `p`-adic completion of the ring of Laurent
polynomials. -/
abbrev Torus : Type _ := AdicCompletion (Ideal.span {(p : W[T;T⁻¹])}) W[T;T⁻¹]

/-- For `R` `p`-adically complete and a unit `a` of `R`, the element `T ⊗ 1 - 1 ⊗ a` is a coordinate
over `R` of the `p`-adic completion of `W⟨T, T⁻¹⟩ ⊗ R`. -/
theorem isCoordinate_torusTensor [IsAdicComplete (Ideal.span {(p : R)}) R] (a : Rˣ) :
    IsCoordinate (completedTensorMap W W[T;T⁻¹] R p)
      (algebraMap (Torus W p ⊗[W] R) (CompletedTensor W W[T;T⁻¹] R p)
        (algebraMap W[T;T⁻¹] (Torus W p) (T 1) ⊗ₜ 1 - 1 ⊗ₜ (a : R))) := by
  rw [← toCompletedTensor_sub]
  refine .completedTensor p ?_
  let e : R[T;T⁻¹] ≃+* W[T;T⁻¹] ⊗[W] R :=
    (AddMonoidAlgebra.scalarTensorEquiv (M := ℤ) W R).symm.toRingEquiv.trans
      (Algebra.TensorProduct.comm W R W[T;T⁻¹]).toRingEquiv
  have he (n : ℤ) (r : R) : e (.single n r) = T n ⊗ₜ r := by
    change Algebra.TensorProduct.comm W R W[T;T⁻¹]
      ((AddMonoidAlgebra.scalarTensorEquiv W R).symm (.single n r)) = _
    rw [AddMonoidAlgebra.scalarTensorEquiv_symm_single]
    rfl
  have h := (isCoordinate_T_sub_C a).comp_ringEquiv e
  rwa [show (e : R[T;T⁻¹] →+* W[T;T⁻¹] ⊗[W] R).comp C =
      (Algebra.TensorProduct.includeRight : R →ₐ[W] W[T;T⁻¹] ⊗[W] R).toRingHom from
        RingHom.ext (he 0),
    show e (T 1 - C (a : R)) = T 1 ⊗ₜ 1 - 1 ⊗ₜ (a : R) from
      (map_sub e _ _).trans (congrArg₂ _ (he 1 1) (he 0 a))] at h

end ComplementaryLemmas.PeriodRing
