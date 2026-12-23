import Canon.AlgebraicGeometry.RapoportZink.ReducedNorm
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The reduced norm form is unique

Two isomorphisms of an algebra with a matrix algebra differ by a conjugation, so the determinant of
a linear combination of elements does not depend on the isomorphism.
-/

open TensorProduct

namespace ComplementaryLemmas

/-- Every automorphism of a matrix algebra over a field is a conjugation. -/
theorem exists_matrix_conj {K : Type*} [Field K] {n : ℕ}
    (w : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K) :
    ∃ M N : Matrix (Fin n) (Fin n) K, M * N = 1 ∧ ∀ A, w A = M * A * N := by
  obtain ⟨T, hT⟩ := AlgEquiv.eq_linearEquivConjAlgEquiv
    ((Matrix.toLinAlgEquiv'.symm.trans w).trans (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)))
  refine ⟨LinearMap.toMatrix' T.toLinearMap, LinearMap.toMatrix' T.symm.toLinearMap, ?_,
    fun A => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  · have h := DFunLike.congr_fun hT (Matrix.toLinAlgEquiv' A)
    simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h
    have h' := congrArg LinearMap.toMatrix' h
    rw [LinearEquiv.conjAlgEquiv_apply, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp] at h'
    exact (LinearMap.toMatrix'_toLin' _).symm.trans (h'.trans ((congrArg (_ * · )
      (congrArg (· * _) (LinearMap.toMatrix'_toLin' A))).trans (Matrix.mul_assoc _ _ _).symm))

/-- The reduced norm form of a family of elements is unique. -/
theorem IsReducedNormForm.unique {O D : Type*} [CommRing O] [IsDomain O] [Ring D] [Algebra O D]
    {n m : ℕ} {b : Fin m → D} {P Q : MvPolynomial (Fin m) O} (hP : IsReducedNormForm O n b P)
    (hQ : IsReducedNormForm O n b Q) : P = Q := by
  obtain ⟨u, hu⟩ := hP
  obtain ⟨v, hv⟩ := hQ
  obtain ⟨M, N, hMN, h⟩ := exists_matrix_conj (u.symm.trans v)
  have inj : Function.Injective (algebraMap O (AlgebraicClosure (FractionRing O))) := by
    rw [IsScalarTower.algebraMap_eq O (FractionRing O) (AlgebraicClosure (FractionRing O))]
    exact (algebraMap (FractionRing O) _).injective.comp (IsFractionRing.injective O _)
  refine MvPolynomial.map_injective _ inj ?_
  rw [hu, hv]
  have e : ∀ i, (v (1 ⊗ₜ b i)).map (MvPolynomial.C (σ := Fin m)) =
      M.map MvPolynomial.C * (u (1 ⊗ₜ b i)).map MvPolynomial.C * N.map MvPolynomial.C := fun i => by
    have := h (u (1 ⊗ₜ b i))
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at this
    rw [this, Matrix.map_mul, Matrix.map_mul]
  have hdet : (M.map (MvPolynomial.C (σ := Fin m))).det * (N.map MvPolynomial.C).det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.map_mul, hMN, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.det_one]
  have hsum : (∑ i, (MvPolynomial.X i : MvPolynomial (Fin m) (AlgebraicClosure (FractionRing O))) •
      (v (1 ⊗ₜ b i)).map (MvPolynomial.C (σ := Fin m))) =
      M.map MvPolynomial.C * (∑ i, (MvPolynomial.X i :
        MvPolynomial (Fin m) (AlgebraicClosure (FractionRing O))) •
          (u (1 ⊗ₜ b i)).map (MvPolynomial.C (σ := Fin m))) * N.map MvPolynomial.C := by
    simp only [e, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hsum, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet, one_mul]

/-- The reduced norm form does not change under isomorphisms of algebras. -/
theorem IsReducedNormForm.map_algEquiv {O D D' : Type*} [CommRing O] [IsDomain O] [Ring D]
    [Algebra O D] [Ring D'] [Algebra O D'] (e : D ≃ₐ[O] D') {n m : ℕ} {b : Fin m → D}
    {P : MvPolynomial (Fin m) O} (h : IsReducedNormForm O n b P) :
    IsReducedNormForm O n (fun i => e (b i)) P := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(Algebra.TensorProduct.congr .refl e.symm).trans u, hu.trans ?_⟩
  simp

end ComplementaryLemmas
