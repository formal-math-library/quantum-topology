import Canon.Algebra.Homology.MatrixFactorization.GradedCohomology.Sanity

namespace GradedCohomologyRegimeTrial

open GradedMatrixFactorization

/-- If the kernel of the reduced `d₀` is `0`, every `H^{0,j}` has dimension `0`. -/
theorem finrank_gradedCohomologyZero_eq_zero_of_ker {R : Type} [CommRing R] {σ : Type}
    [SetLike σ R] {𝒜 : ℤ → σ} {δ : ℤ} {w : R} {K : Type} [Field K] (ε : R →+* K)
    (hw : ε w = 0) (M : GradedMatrixFactorization.{0} 𝒜 δ w)
    (h : ∀ y ∈ LinearMap.ker (M.reduction ε hw).d₀, y = 0) (j : ℤ) :
    Module.finrank K (M.gradedCohomologyZero ε hw j) = 0 := by
  have : Subsingleton (LinearMap.ker (M.reduction ε hw).d₀) :=
    ⟨fun a b => Subtype.ext ((h a.1 a.2).trans (h b.1 b.2).symm)⟩
  have : Subsingleton (M.reduction ε hw).cohomologyZero :=
    (Submodule.mkQ_surjective _).subsingleton
  exact Module.finrank_zero_of_subsingleton

/-- If the reduced `d₀` is onto, every `H^{1,j}` has dimension `0`. -/
theorem finrank_gradedCohomologyOne_eq_zero_of_surjective {R : Type} [CommRing R] {σ : Type}
    [SetLike σ R] {𝒜 : ℤ → σ} {δ : ℤ} {w : R} {K : Type} [Field K] (ε : R →+* K)
    (hw : ε w = 0) (M : GradedMatrixFactorization.{0} 𝒜 δ w)
    (h : Function.Surjective (M.reduction ε hw).d₀) (j : ℤ) :
    Module.finrank K (M.gradedCohomologyOne ε hw j) = 0 := by
  have : Subsingleton (M.reduction ε hw).cohomologyOne := by
    refine Submodule.Quotient.subsingleton_iff.mpr ?_
    rw [LinearMap.range_eq_top.mpr h, Submodule.comap_top]
  exact Module.finrank_zero_of_subsingleton

/-- In the printed regime, along `constantCoeff : ℚ[x] → ℚ` (the quotient by the maximal
homogeneous ideal), `dim H^{0,j}({x, 0})` is `1` for `j = 0` and `0` otherwise.
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
theorem finrank_gradedCohomologyZero_koszulPair_X_zero_constantCoeff
    (hw : MvPolynomial.constantCoeff (MvPolynomial.X 0 * 0 : MvPolynomial (Fin 1) ℚ) = 0)
    (j : ℤ) :
    Module.finrank ℚ ((GradedMatrixFactorization.koszulPair (δ := 1)
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) 0
      ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
        (MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Fin 1 => (((1 : ℕ+) : ℕ) : ℤ)) 0))
      (zero_mem (MvPolynomial.positiveGrading ℚ (fun _ : Fin 1 => 1) 1)) rfl).gradedCohomologyZero
        MvPolynomial.constantCoeff hw j) = if j = 0 then 1 else 0 := by
  refine @GradedCohomologySanity.finrank_gradedCohomologyZero_of_zero _ _ _ _ _ _ _ _ _ _ _ _
    (inferInstanceAs (Unique PUnit)) (fun _ => rfl) (LinearMap.ext fun x => ?_)
    (LinearMap.ext fun x => ?_) j
  · exact (GradedCohomologySanity.baseChange_mulLeft_apply
      (MvPolynomial.constantCoeff : MvPolynomial (Fin 1) ℚ →+* ℚ) (MvPolynomial.X 0) x).trans
      (by rw [MvPolynomial.constantCoeff_X]; exact zero_smul _ _)
  · exact (GradedCohomologySanity.baseChange_mulLeft_apply
      (MvPolynomial.constantCoeff : MvPolynomial (Fin 1) ℚ →+* ℚ) 0 x).trans
      (by rw [map_zero]; exact zero_smul _ _)

/-- In the printed regime, along `constantCoeff : ℚ[x] → ℚ`, `dim H^{1,j}({x, 0})` is `1`
for `j = 0` (`M¹ = R{δ - deg x} = R{0}`) and `0` otherwise.
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
theorem finrank_gradedCohomologyOne_koszulPair_X_zero_constantCoeff
    (hw : MvPolynomial.constantCoeff (MvPolynomial.X 0 * 0 : MvPolynomial (Fin 1) ℚ) = 0)
    (j : ℤ) :
    Module.finrank ℚ ((GradedMatrixFactorization.koszulPair (δ := 1)
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) 0
      ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
        (MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Fin 1 => (((1 : ℕ+) : ℕ) : ℤ)) 0))
      (zero_mem (MvPolynomial.positiveGrading ℚ (fun _ : Fin 1 => 1) 1)) rfl).gradedCohomologyOne
        MvPolynomial.constantCoeff hw j) = if j = 0 then 1 else 0 := by
  refine @GradedCohomologySanity.finrank_gradedCohomologyOne_of_zero _ _ _ _ _ _ _ _ _ _ _ _
    (inferInstanceAs (Unique PUnit)) (fun _ => sub_self 1) (LinearMap.ext fun x => ?_)
    (LinearMap.ext fun x => ?_) j
  · exact (GradedCohomologySanity.baseChange_mulLeft_apply
      (MvPolynomial.constantCoeff : MvPolynomial (Fin 1) ℚ →+* ℚ) (MvPolynomial.X 0) x).trans
      (by rw [MvPolynomial.constantCoeff_X]; exact zero_smul _ _)
  · exact (GradedCohomologySanity.baseChange_mulLeft_apply
      (MvPolynomial.constantCoeff : MvPolynomial (Fin 1) ℚ →+* ℚ) 0 x).trans
      (by rw [map_zero]; exact zero_smul _ _)

end GradedCohomologyRegimeTrial
