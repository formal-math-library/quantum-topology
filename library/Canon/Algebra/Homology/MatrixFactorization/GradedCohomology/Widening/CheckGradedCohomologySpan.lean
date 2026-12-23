import Canon.Algebra.Homology.MatrixFactorization.GradedCohomology.Widening.CheckReducedDifferentialDegree

universe u v

namespace GradedCohomologyRegimeTrial

open scoped TensorProduct

/-- The span of the basis vectors of one degree, written as the span of an image. -/
theorem span_range_degree_eq_span_image {K V κ : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (C : Module.Basis κ K V) (deg' : κ → ℤ) (n : ℤ) :
    Submodule.span K (Set.range fun l : {l // deg' l = n} => C l) =
      Submodule.span K (C '' {l | deg' l = n}) := by
  rw [Set.image_eq_range]
  rfl

/-- Vectors that lie in the spans of basis vectors of pairwise distinct degrees and sum to
`0` are each `0`. -/
theorem eq_zero_of_sum_eq_zero_of_mem_span_degree {K V κ : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (C : Module.Basis κ K V) (deg' : κ → ℤ) (S : Finset ℤ) (e : ℤ → ℤ)
    (he : Set.InjOn e S) (y : ℤ → V)
    (hy : ∀ j ∈ S, y j ∈ Submodule.span K (Set.range fun l : {l // deg' l = e j} => C l))
    (h0 : ∑ j ∈ S, y j = 0) (j₀ : ℤ) (hj₀ : j₀ ∈ S) : y j₀ = 0 := by
  have supp : ∀ j ∈ S, ∀ l, deg' l ≠ e j → C.repr (y j) l = 0 := by
    intro j hj l hl
    have hsub := C.mem_span_image.mp ((span_range_degree_eq_span_image C deg' (e j)).le (hy j hj))
    by_contra hne
    exact hl (hsub (Finsupp.mem_support_iff.mpr hne))
  refine C.repr.injective (Finsupp.ext fun l => ?_)
  rw [map_zero, Finsupp.zero_apply]
  by_cases hl : deg' l = e j₀
  · have h := congrArg (fun v => C.repr v l) h0
    simp only [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.zero_apply] at h
    rwa [Finset.sum_eq_single j₀
      (fun j hj hne => supp j hj l fun h' => hne (he hj hj₀ (h'.symm.trans hl)))
      (fun h => absurd hj₀ h)] at h
  · exact supp j₀ hj₀ l hl

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubmonoidClass σ R]
  {𝒜 : ℤ → σ} [SetLike.GradedOne 𝒜] {δ : ℤ} {w : R} {K : Type u} [CommRing K]

/-- Due (c), spanning, parity zero: at the printed regime the `H^{0,j}(M)` span `H⁰(M)`.
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
theorem iSup_gradedCohomologyZero_eq_top (ε : R →+* K) (hw : ε w = 0)
    (M : GradedMatrixFactorization.{v} 𝒜 δ w) (hε : ∀ j ≠ 0, ∀ a ∈ 𝒜 j, ε a = 0) :
    ⨆ j, M.gradedCohomologyZero ε hw j = ⊤ := by
  classical
  let _ := ε.toAlgebra
  rw [eq_top_iff]
  rintro q -
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
  let B := Algebra.TensorProduct.basis K M.basis₀
  let S : Finset ℤ := (B.repr z.1).support.image M.deg₀
  let c : ℤ → K ⊗[R] M.X₀ := fun j =>
    B.repr.symm ((B.repr z.1).filter fun k => M.deg₀ k = j)
  have hrepr : ∀ j, B.repr (c j) = (B.repr z.1).filter fun k => M.deg₀ k = j :=
    fun j => LinearEquiv.apply_symm_apply _ _
  have hc : ∀ j, c j ∈ M.reductionPieceZero ε hw j := fun j => by
    refine (span_range_degree_eq_span_image B M.deg₀ j).ge (B.mem_span_image.mpr ?_)
    intro k hk
    rw [Finset.mem_coe, hrepr, Finsupp.support_filter, Finset.mem_filter] at hk
    exact hk.2
  have hsum : ∑ j ∈ S, c j = B.repr.symm (B.repr z.1) := by
    refine B.repr.injective (Finsupp.ext fun k => ?_)
    rw [map_sum, Finsupp.finsetSum_apply, LinearEquiv.apply_symm_apply]
    simp only [hrepr, Finsupp.filter_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
  have hd : ∀ j ∈ S, M.d₀.baseChange K (c j) = 0 := by
    intro j hj
    refine eq_zero_of_sum_eq_zero_of_mem_span_degree (Algebra.TensorProduct.basis K M.basis₁)
      M.deg₁ S (fun j => j + δ) (fun a _ b _ h => add_right_cancel h)
      (fun j => M.d₀.baseChange K (c j))
      (fun j _ => reduction_d₀_mem_reductionPieceOne ε hw M hε j (c j) (hc j)) ?_ j hj
    rw [← map_sum, hsum]
    exact (congrArg _ (B.repr.symm_apply_apply _)).trans (LinearMap.mem_ker.mp z.2)
  have hz : z = ∑ j ∈ S.attach,
      (⟨c j.1, LinearMap.mem_ker.mpr (hd j.1 j.2)⟩ : LinearMap.ker (M.reduction ε hw).d₀) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact ((B.repr.symm_apply_apply z.1).symm.trans hsum.symm).trans (Finset.sum_attach S c).symm
  rw [hz, map_sum]
  exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j.1
    (Submodule.mem_map_of_mem (Submodule.mem_comap.mpr (hc j.1)))

/-- Due (c), spanning, parity one: at the printed regime the `H^{1,j}(M)` span `H¹(M)`.
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
theorem iSup_gradedCohomologyOne_eq_top (ε : R →+* K) (hw : ε w = 0)
    (M : GradedMatrixFactorization.{v} 𝒜 δ w) (hε : ∀ j ≠ 0, ∀ a ∈ 𝒜 j, ε a = 0) :
    ⨆ j, M.gradedCohomologyOne ε hw j = ⊤ := by
  classical
  let _ := ε.toAlgebra
  rw [eq_top_iff]
  rintro q -
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
  let B := Algebra.TensorProduct.basis K M.basis₁
  let S : Finset ℤ := (B.repr z.1).support.image M.deg₁
  let c : ℤ → K ⊗[R] M.X₁ := fun j =>
    B.repr.symm ((B.repr z.1).filter fun k => M.deg₁ k = j)
  have hrepr : ∀ j, B.repr (c j) = (B.repr z.1).filter fun k => M.deg₁ k = j :=
    fun j => LinearEquiv.apply_symm_apply _ _
  have hc : ∀ j, c j ∈ M.reductionPieceOne ε hw j := fun j => by
    refine (span_range_degree_eq_span_image B M.deg₁ j).ge (B.mem_span_image.mpr ?_)
    intro k hk
    rw [Finset.mem_coe, hrepr, Finsupp.support_filter, Finset.mem_filter] at hk
    exact hk.2
  have hsum : ∑ j ∈ S, c j = B.repr.symm (B.repr z.1) := by
    refine B.repr.injective (Finsupp.ext fun k => ?_)
    rw [map_sum, Finsupp.finsetSum_apply, LinearEquiv.apply_symm_apply]
    simp only [hrepr, Finsupp.filter_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
  have hd : ∀ j ∈ S, M.d₁.baseChange K (c j) = 0 := by
    intro j hj
    refine eq_zero_of_sum_eq_zero_of_mem_span_degree (Algebra.TensorProduct.basis K M.basis₀)
      M.deg₀ S (fun j => j + δ) (fun a _ b _ h => add_right_cancel h)
      (fun j => M.d₁.baseChange K (c j))
      (fun j _ => reduction_d₁_mem_reductionPieceZero ε hw M hε j (c j) (hc j)) ?_ j hj
    rw [← map_sum, hsum]
    exact (congrArg _ (B.repr.symm_apply_apply _)).trans (LinearMap.mem_ker.mp z.2)
  have hz : z = ∑ j ∈ S.attach,
      (⟨c j.1, LinearMap.mem_ker.mpr (hd j.1 j.2)⟩ : LinearMap.ker (M.reduction ε hw).d₁) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact ((B.repr.symm_apply_apply z.1).symm.trans hsum.symm).trans (Finset.sum_attach S c).symm
  rw [hz, map_sum]
  exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j.1
    (Submodule.mem_map_of_mem (Submodule.mem_comap.mpr (hc j.1)))

end GradedCohomologyRegimeTrial
