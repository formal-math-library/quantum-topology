import Canon.Algebra.Homology.MatrixFactorization.GradedCohomology.Widening.CheckGradedCohomologySpan

universe u v

namespace GradedCohomologyRegimeTrial

open scoped TensorProduct

/-- A vector in the span of the basis vectors of degree `n` has coordinate `0` at every
basis vector of another degree. -/
theorem repr_eq_zero_of_mem_span_degree {K V κ : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (C : Module.Basis κ K V) (deg' : κ → ℤ) (n : ℤ) (x : V)
    (hx : x ∈ Submodule.span K (Set.range fun l : {l // deg' l = n} => C l)) (l : κ)
    (hl : deg' l ≠ n) : C.repr x l = 0 := by
  have hsub := C.mem_span_image.mp ((span_range_degree_eq_span_image C deg' n).le hx)
  by_contra hne
  exact hl (hsub (Finsupp.mem_support_iff.mpr hne))

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubmonoidClass σ R]
  {𝒜 : ℤ → σ} [SetLike.GradedOne 𝒜] {δ : ℤ} {w : R} {K : Type u} [CommRing K]

/-- Due (c), independence, parity zero: at the printed regime the `H^{0,j}(M)` are independent.
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
theorem iSupIndep_gradedCohomologyZero (ε : R →+* K) (hw : ε w = 0)
    (M : GradedMatrixFactorization.{v} 𝒜 δ w) (hε : ∀ j ≠ 0, ∀ a ∈ 𝒜 j, ε a = 0) :
    iSupIndep (M.gradedCohomologyZero ε hw) := by
  classical
  let _ := ε.toAlgebra
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum0 j₀ hj₀
  have hex : ∀ j, ∃ z : LinearMap.ker (M.reduction ε hw).d₀,
      j ∈ s → (z.1 ∈ M.reductionPieceZero ε hw j ∧ Submodule.mkQ _ z = v j) := by
    intro j
    by_cases hj : j ∈ s
    · obtain ⟨z, hz, hzv⟩ := Submodule.mem_map.mp (hv j hj)
      exact ⟨z, fun _ => ⟨hz, hzv⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose z hz using hex
  have hmem : (∑ j ∈ s, z j : LinearMap.ker (M.reduction ε hw).d₀) ∈
      (LinearMap.range (M.reduction ε hw).d₁).comap
        (LinearMap.ker (M.reduction ε hw).d₀).subtype := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum, ← hsum0]
    exact Finset.sum_congr rfl fun j hj => (hz j hj).2
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hmem)
  let zt : ℤ → K ⊗[R] M.X₀ := fun j => (z j).1
  have hy' : M.d₁.baseChange K y = ∑ j ∈ s, zt j :=
    hy.trans (Submodule.coe_sum ..)
  let B₀ := Algebra.TensorProduct.basis K M.basis₀
  let B₁ := Algebra.TensorProduct.basis K M.basis₁
  let T : Finset ℤ := (B₁.repr y).support.image M.deg₁
  let c : ℤ → K ⊗[R] M.X₁ := fun i =>
    B₁.repr.symm ((B₁.repr y).filter fun k => M.deg₁ k = i)
  have hrepr : ∀ i, B₁.repr (c i) = (B₁.repr y).filter fun k => M.deg₁ k = i :=
    fun i => LinearEquiv.apply_symm_apply _ _
  have hc : ∀ i, c i ∈ M.reductionPieceOne ε hw i := fun i => by
    refine (span_range_degree_eq_span_image B₁ M.deg₁ i).ge (B₁.mem_span_image.mpr ?_)
    intro k hk
    rw [Finset.mem_coe, hrepr, Finsupp.support_filter, Finset.mem_filter] at hk
    exact hk.2
  have hsum : ∑ i ∈ T, c i = B₁.repr.symm (B₁.repr y) := by
    refine B₁.repr.injective (Finsupp.ext fun k => ?_)
    rw [map_sum, Finsupp.finsetSum_apply, LinearEquiv.apply_symm_apply]
    simp only [hrepr, Finsupp.filter_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
  rw [← (hz j₀ hj₀).2, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  refine LinearMap.mem_range.mpr ⟨c (j₀ - δ), ?_⟩
  have hmemL : M.d₁.baseChange K (c (j₀ - δ)) ∈ M.reductionPieceZero ε hw j₀ := by
    have h := reduction_d₁_mem_reductionPieceZero ε hw M hε (j₀ - δ) (c (j₀ - δ)) (hc _)
    rwa [sub_add_cancel] at h
  have hmemR : zt j₀ ∈ M.reductionPieceZero ε hw j₀ := (hz j₀ hj₀).1
  show M.d₁.baseChange K (c (j₀ - δ)) = zt j₀
  refine B₀.repr.injective (Finsupp.ext fun l => ?_)
  by_cases hl : M.deg₀ l = j₀
  · have h1 := congrArg (fun x => B₀.repr x l) hy'
    simp only [map_sum, Finsupp.finsetSum_apply] at h1
    rw [Finset.sum_eq_single j₀
      (fun j hj hne => repr_eq_zero_of_mem_span_degree B₀ M.deg₀ j (zt j) (hz j hj).1 l
        (fun h => hne (h.symm.trans hl)))
      (fun h => absurd hj₀ h)] at h1
    have key : B₀.repr (M.d₁.baseChange K (c (j₀ - δ))) l =
        B₀.repr (M.d₁.baseChange K y) l := by
      rw [← B₁.repr.symm_apply_apply y, ← hsum, map_sum, map_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single (j₀ - δ)]
      · intro i _ hne
        exact repr_eq_zero_of_mem_span_degree B₀ M.deg₀ (i + δ) _
          (reduction_d₁_mem_reductionPieceZero ε hw M hε i (c i) (hc i)) l
          (fun h => hne (by omega))
      · intro hT
        have hc0 : c (j₀ - δ) = 0 := by
          show B₁.repr.symm _ = 0
          rw [LinearEquiv.map_eq_zero_iff]
          ext k
          rw [Finsupp.filter_apply, Finsupp.zero_apply]
          split_ifs with hk
          · by_contra hne
            exact hT (Finset.mem_image.mpr ⟨k, Finsupp.mem_support_iff.mpr hne, hk⟩)
          · rfl
        rw [hc0, map_zero, map_zero, Finsupp.zero_apply]
    exact key.trans h1
  · exact (repr_eq_zero_of_mem_span_degree B₀ M.deg₀ j₀ _ hmemL l hl).trans
      (repr_eq_zero_of_mem_span_degree B₀ M.deg₀ j₀ _ hmemR l hl).symm

/-- Due (c), independence, parity one: at the printed regime the `H^{1,j}(M)` are independent.
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
theorem iSupIndep_gradedCohomologyOne (ε : R →+* K) (hw : ε w = 0)
    (M : GradedMatrixFactorization.{v} 𝒜 δ w) (hε : ∀ j ≠ 0, ∀ a ∈ 𝒜 j, ε a = 0) :
    iSupIndep (M.gradedCohomologyOne ε hw) := by
  classical
  let _ := ε.toAlgebra
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum0 j₀ hj₀
  have hex : ∀ j, ∃ z : LinearMap.ker (M.reduction ε hw).d₁,
      j ∈ s → (z.1 ∈ M.reductionPieceOne ε hw j ∧ Submodule.mkQ _ z = v j) := by
    intro j
    by_cases hj : j ∈ s
    · obtain ⟨z, hz, hzv⟩ := Submodule.mem_map.mp (hv j hj)
      exact ⟨z, fun _ => ⟨hz, hzv⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose z hz using hex
  have hmem : (∑ j ∈ s, z j : LinearMap.ker (M.reduction ε hw).d₁) ∈
      (LinearMap.range (M.reduction ε hw).d₀).comap
        (LinearMap.ker (M.reduction ε hw).d₁).subtype := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum, ← hsum0]
    exact Finset.sum_congr rfl fun j hj => (hz j hj).2
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hmem)
  let zt : ℤ → K ⊗[R] M.X₁ := fun j => (z j).1
  have hy' : M.d₀.baseChange K y = ∑ j ∈ s, zt j :=
    hy.trans (Submodule.coe_sum ..)
  let B₀ := Algebra.TensorProduct.basis K M.basis₀
  let B₁ := Algebra.TensorProduct.basis K M.basis₁
  let T : Finset ℤ := (B₀.repr y).support.image M.deg₀
  let c : ℤ → K ⊗[R] M.X₀ := fun i =>
    B₀.repr.symm ((B₀.repr y).filter fun k => M.deg₀ k = i)
  have hrepr : ∀ i, B₀.repr (c i) = (B₀.repr y).filter fun k => M.deg₀ k = i :=
    fun i => LinearEquiv.apply_symm_apply _ _
  have hc : ∀ i, c i ∈ M.reductionPieceZero ε hw i := fun i => by
    refine (span_range_degree_eq_span_image B₀ M.deg₀ i).ge (B₀.mem_span_image.mpr ?_)
    intro k hk
    rw [Finset.mem_coe, hrepr, Finsupp.support_filter, Finset.mem_filter] at hk
    exact hk.2
  have hsum : ∑ i ∈ T, c i = B₀.repr.symm (B₀.repr y) := by
    refine B₀.repr.injective (Finsupp.ext fun k => ?_)
    rw [map_sum, Finsupp.finsetSum_apply, LinearEquiv.apply_symm_apply]
    simp only [hrepr, Finsupp.filter_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
  rw [← (hz j₀ hj₀).2, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  refine LinearMap.mem_range.mpr ⟨c (j₀ - δ), ?_⟩
  have hmemL : M.d₀.baseChange K (c (j₀ - δ)) ∈ M.reductionPieceOne ε hw j₀ := by
    have h := reduction_d₀_mem_reductionPieceOne ε hw M hε (j₀ - δ) (c (j₀ - δ)) (hc _)
    rwa [sub_add_cancel] at h
  have hmemR : zt j₀ ∈ M.reductionPieceOne ε hw j₀ := (hz j₀ hj₀).1
  show M.d₀.baseChange K (c (j₀ - δ)) = zt j₀
  refine B₁.repr.injective (Finsupp.ext fun l => ?_)
  by_cases hl : M.deg₁ l = j₀
  · have h1 := congrArg (fun x => B₁.repr x l) hy'
    simp only [map_sum, Finsupp.finsetSum_apply] at h1
    rw [Finset.sum_eq_single j₀
      (fun j hj hne => repr_eq_zero_of_mem_span_degree B₁ M.deg₁ j (zt j) (hz j hj).1 l
        (fun h => hne (h.symm.trans hl)))
      (fun h => absurd hj₀ h)] at h1
    have key : B₁.repr (M.d₀.baseChange K (c (j₀ - δ))) l =
        B₁.repr (M.d₀.baseChange K y) l := by
      rw [← B₀.repr.symm_apply_apply y, ← hsum, map_sum, map_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single (j₀ - δ)]
      · intro i _ hne
        exact repr_eq_zero_of_mem_span_degree B₁ M.deg₁ (i + δ) _
          (reduction_d₀_mem_reductionPieceOne ε hw M hε i (c i) (hc i)) l
          (fun h => hne (by omega))
      · intro hT
        have hc0 : c (j₀ - δ) = 0 := by
          show B₀.repr.symm _ = 0
          rw [LinearEquiv.map_eq_zero_iff]
          ext k
          rw [Finsupp.filter_apply, Finsupp.zero_apply]
          split_ifs with hk
          · by_contra hne
            exact hT (Finset.mem_image.mpr ⟨k, Finsupp.mem_support_iff.mpr hne, hk⟩)
          · rfl
        rw [hc0, map_zero, map_zero, Finsupp.zero_apply]
    exact key.trans h1
  · exact (repr_eq_zero_of_mem_span_degree B₁ M.deg₁ j₀ _ hmemL l hl).trans
      (repr_eq_zero_of_mem_span_degree B₁ M.deg₁ j₀ _ hmemR l hl).symm

/-- The source's `H⁰(M) = ⊕_j H^{0,j}(M)`: under these
hypotheses `H⁰(M)` is the internal direct sum of the `H^{0,j}(M)`.
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
theorem isInternal_gradedCohomologyZero (ε : R →+* K) (hw : ε w = 0)
    (M : GradedMatrixFactorization.{v} 𝒜 δ w) (hε : ∀ j ≠ 0, ∀ a ∈ 𝒜 j, ε a = 0) :
    DirectSum.IsInternal (M.gradedCohomologyZero ε hw) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_gradedCohomologyZero ε hw M hε) (iSup_gradedCohomologyZero_eq_top ε hw M hε)

/-- The source's `H¹(M) = ⊕_j H^{1,j}(M)`: under these
hypotheses `H¹(M)` is the internal direct sum of the `H^{1,j}(M)`.
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
theorem isInternal_gradedCohomologyOne (ε : R →+* K) (hw : ε w = 0)
    (M : GradedMatrixFactorization.{v} 𝒜 δ w) (hε : ∀ j ≠ 0, ∀ a ∈ 𝒜 j, ε a = 0) :
    DirectSum.IsInternal (M.gradedCohomologyOne ε hw) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_gradedCohomologyOne ε hw M hε) (iSup_gradedCohomologyOne_eq_top ε hw M hε)

/-- The case in the source: for `{x, 0}` over `ℚ[x]`
(`deg x = 1`, `δ = 1`), reduced along `constantCoeff` (the quotient by the maximal homogeneous
ideal), `H⁰ = ⊕_j H^{0,j}`.
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
theorem isInternal_gradedCohomologyZero_koszulPair_X_zero_constantCoeff
    (hw : MvPolynomial.constantCoeff (MvPolynomial.X 0 * 0 : MvPolynomial (Fin 1) ℚ) = 0) :
    DirectSum.IsInternal ((GradedMatrixFactorization.koszulPair (δ := 1)
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) 0
      ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
        (MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Fin 1 => (((1 : ℕ+) : ℕ) : ℤ)) 0))
      (zero_mem (MvPolynomial.positiveGrading ℚ (fun _ : Fin 1 => 1) 1)) rfl).gradedCohomologyZero
        MvPolynomial.constantCoeff hw) :=
  isInternal_gradedCohomologyZero _ hw _ fun j hj a ha =>
    (congrFun MvPolynomial.constantCoeff_eq a).trans
      (((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1 ha).coeff_eq_zero 0
        (by rw [map_zero]; exact hj.symm))

end GradedCohomologyRegimeTrial
