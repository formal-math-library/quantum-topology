import Canon.Algebra.Lie.BracketKernel
import Canon.Lemmas.Algebra.Lie.TensorBracket

/-!
# The kernel of the bracket map: membership

An element of `H ⊗ L(H)` lies in `D_k(H)` exactly when it comes from `H ⊗ L_k(H)` and the bracket
`a ⊗ y ↦ ⁅a, y⁆` sends it to zero.
-/

noncomputable section

open TensorProduct

namespace FreeLieAlgebra

variable {R : Type*} [CommRing R] {X : Type*}

theorem generators_single (x : X) (c : R) :
    generators R X (Finsupp.single x c) = c • of R x := by
  simp [generators]

theorem bracketMap_tmul (M : Submodule R (FreeLieAlgebra R X)) (a : X →₀ R) (y : M) :
    bracketMapB R X M (a ⊗ₜ[R] y) = ⁅generators R X a, (y : FreeLieAlgebra R X)⁆ := by
  simp [bracketMapB]

/-- The bracket map on `H ⊗ M` is the restriction of the bracket `H ⊗ L(H) → L(H)`. -/
theorem tensorBracket_lTensor (M : Submodule R (FreeLieAlgebra R X)) (t : (X →₀ R) ⊗[R] M) :
    tensorBracket R X (LinearMap.lTensor (X →₀ R) M.subtype t) = bracketMapB R X M t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a y => simp [bracketMap_tmul, generators]
  | add s t hs ht => simp [hs, ht]

/-- An element of `H ⊗ L(H)` lies in `D_k(H)` exactly when it comes from `H ⊗ L_k(H)` and its
bracket vanishes. -/
theorem mem_bracketKernel_iff_tensorBracket {k : ℕ} {t : (X →₀ R) ⊗[R] FreeLieAlgebra R X} :
    t ∈ bracketKernelB R X k ↔
      t ∈ LinearMap.range (LinearMap.lTensor (X →₀ R) (gradedPart R X k).subtype) ∧
        tensorBracket R X t = 0 := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨⟨s, rfl⟩, ?_⟩
    rw [tensorBracket_lTensor]
    exact hs
  · rintro ⟨⟨s, rfl⟩, h⟩
    refine ⟨s, ?_, rfl⟩
    rw [tensorBracket_lTensor] at h
    exact h

/-- A sum of tensors `a_{x_i} ⊗ y_i` with the `y_i` of degree `k` lies in `D_k(H)` as soon as
the sum of the brackets `⁅a_{x_i}, y_i⁆` vanishes. -/
theorem sum_single_tmul_mem_bracketKernel {ι : Type*} {k : ℕ} (s : Finset ι) (x : ι → X)
    (y : ι → FreeLieAlgebra R X) (hy : ∀ i ∈ s, y i ∈ gradedPart R X k)
    (h : ∑ i ∈ s, ⁅of R (x i), y i⁆ = 0) :
    ∑ i ∈ s, Finsupp.single (x i) (1 : R) ⊗ₜ[R] y i ∈ bracketKernelB R X k := by
  rw [mem_bracketKernel_iff_tensorBracket]
  refine ⟨?_, ?_⟩
  · refine Submodule.sum_mem _ fun i hi => ?_
    exact ⟨Finsupp.single (x i) (1 : R) ⊗ₜ[R] ⟨y i, hy i hi⟩, by simp⟩
  · rw [map_sum]
    simpa [tensorBracket_single_tmul] using h

end FreeLieAlgebra

end
