import Canon.Algebra.Homology.MatrixFactorization.GradedCohomology

universe u v

namespace GradedCohomologyRegimeTrial

open scoped TensorProduct

/-- Base change of a homogeneous map of degree `k` along an algebra map that kills every
nonzero degree sends `1 ⊗ b i` into the span of the `1 ⊗ c l` with `deg' l = deg i + k`. -/
theorem baseChange_tmul_basis_mem_span {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R]
    [AddSubmonoidClass σ R] {𝒜 : ℤ → σ} [SetLike.GradedOne 𝒜] {K : Type u} [CommRing K]
    [Algebra R K] (hε : ∀ j ≠ 0, ∀ a ∈ 𝒜 j, algebraMap R K a = 0)
    {ι κ M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (b : Module.Basis ι R M) (deg : ι → ℤ) (c : Module.Basis κ R N) (deg' : κ → ℤ) (k : ℤ)
    (f : M →ₗ[R] N) (hf : f.IsHomogeneous 𝒜 b deg c deg' k) (i : ι) (n : ℤ)
    (hn : deg i + k = n) :
    (1 : K) ⊗ₜ[R] f (b i) ∈
      Submodule.span K
        (Set.range fun l : {l // deg' l = n} => Algebra.TensorProduct.basis K c l) := by
  classical
  have hb : b.IsHomogeneous 𝒜 deg (deg i) (b i) := fun l => by
    rw [b.repr_self, Finsupp.single_apply]
    split_ifs with h
    · rw [h, sub_self]
      exact SetLike.one_mem_graded 𝒜
    · exact zero_mem _
  have hfi := hf _ _ hb
  rw [← c.linearCombination_repr (f (b i)), Finsupp.linearCombination_apply, Finsupp.sum,
    TensorProduct.tmul_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [TensorProduct.tmul_smul, ← algebraMap_smul K]
  by_cases hl : deg' l = n
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l, hl⟩, ?_⟩)
    exact Algebra.TensorProduct.basis_apply c l
  · rw [hε _ (by omega) _ (hfi l), zero_smul]
    exact zero_mem _

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubmonoidClass σ R]
  {𝒜 : ℤ → σ} [SetLike.GradedOne 𝒜] {δ : ℤ} {w : R} {K : Type u} [CommRing K]

/-- Due (a), parity zero: at the printed regime the reduced `d₀` sends the degree-`j` piece of
`(M/𝔪M)⁰` into the degree-`(j + δ)` piece of `(M/𝔪M)¹`.
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
theorem reduction_d₀_mem_reductionPieceOne (ε : R →+* K) (hw : ε w = 0)
    (M : GradedMatrixFactorization.{v} 𝒜 δ w) (hε : ∀ j ≠ 0, ∀ a ∈ 𝒜 j, ε a = 0) (j : ℤ)
    (x : (M.reduction ε hw).X₀) (hx : x ∈ M.reductionPieceZero ε hw j) :
    (M.reduction ε hw).d₀ x ∈ M.reductionPieceOne ε hw (j + δ) := by
  let _ := ε.toAlgebra
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨k, hk⟩, rfl⟩ := hy
    show (M.d₀.baseChange K) (Algebra.TensorProduct.basis K M.basis₀ k) ∈ _
    rw [Algebra.TensorProduct.basis_apply, LinearMap.baseChange_tmul]
    exact GradedCohomologyRegimeTrial.baseChange_tmul_basis_mem_span hε M.basis₀ M.deg₀
      M.basis₁ M.deg₁ δ M.d₀ M.d₀_isHomogeneous k (j + δ) (by rw [hk])
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy

/-- Due (a), parity one: at the printed regime the reduced `d₁` sends the degree-`j` piece of
`(M/𝔪M)¹` into the degree-`(j + δ)` piece of `(M/𝔪M)⁰`.
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
theorem reduction_d₁_mem_reductionPieceZero (ε : R →+* K) (hw : ε w = 0)
    (M : GradedMatrixFactorization.{v} 𝒜 δ w) (hε : ∀ j ≠ 0, ∀ a ∈ 𝒜 j, ε a = 0) (j : ℤ)
    (x : (M.reduction ε hw).X₁) (hx : x ∈ M.reductionPieceOne ε hw j) :
    (M.reduction ε hw).d₁ x ∈ M.reductionPieceZero ε hw (j + δ) := by
  let _ := ε.toAlgebra
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨k, hk⟩, rfl⟩ := hy
    show (M.d₁.baseChange K) (Algebra.TensorProduct.basis K M.basis₁ k) ∈ _
    rw [Algebra.TensorProduct.basis_apply, LinearMap.baseChange_tmul]
    exact GradedCohomologyRegimeTrial.baseChange_tmul_basis_mem_span hε M.basis₁ M.deg₁
      M.basis₀ M.deg₀ δ M.d₁ M.d₁_isHomogeneous k (j + δ) (by rw [hk])
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy

end GradedCohomologyRegimeTrial
