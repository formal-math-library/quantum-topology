import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Localization

noncomputable section

universe u v

open TensorProduct

namespace LieBialgebra.FieldRegime

/-- Over a field in which `2 ≠ 0`: `(B, r)` is a coboundary Lie
bialgebra iff `r` satisfies the skew-symmetry condition `r¹² + r²¹ = 0` (`r²¹` the flip of `r`)
and `dr` is the cocommutator.
Catalogue: qt-def-coboundary-lie-bialgebra. -/
theorem isCoboundary_iff_skew {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]
    (h2 : (2 : K) ≠ 0) (B : LieBialgebra K L) (r : L ⊗[K] L) :
    B.IsCoboundary r ↔
      r + TensorProduct.comm K L L r = 0 ∧ B.cobracket = LieAlgebra.coboundaryCobracket K r := by
  constructor
  · rintro ⟨hr, hδ⟩
    refine ⟨?_, hδ⟩
    have key : ∀ t ∈ Submodule.span K {t : L ⊗[K] L | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a},
        t + TensorProduct.comm K L L t = 0 := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem t h =>
        obtain ⟨a, b, rfl⟩ := h
        rw [map_sub, TensorProduct.comm_tmul, TensorProduct.comm_tmul]
        abel
      | zero => rw [map_zero, add_zero]
      | add s t _ _ hs ht => rw [map_add, add_add_add_comm, hs, ht, add_zero]
      | smul c t _ ht => rw [map_smul, ← smul_add, ht, smul_zero]
    exact key r hr
  · rintro ⟨hr, hδ⟩
    refine ⟨?_, hδ⟩
    have hsub : ∀ u : L ⊗[K] L, u - TensorProduct.comm K L L u ∈
        Submodule.span K {t : L ⊗[K] L | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a} := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => rw [map_zero, sub_zero]; exact Submodule.zero_mem _
      | tmul a b =>
        rw [TensorProduct.comm_tmul]
        exact Submodule.subset_span ⟨a, b, rfl⟩
      | add u w hu hw =>
        rw [map_add, add_sub_add_comm]
        exact Submodule.add_mem _ hu hw
    have e : r = (2 : K)⁻¹ • (r - TensorProduct.comm K L L r) := by
      rw [eq_neg_of_add_eq_zero_right hr, sub_neg_eq_add, ← two_smul K r, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (hsub r)

/-- Over a field: a Lie bialgebra is a nondegenerate
two-dimensional one iff `dim L = 2` and the cocommutator after the bracket,
`L ⊗ L → L → L ⊗ L`, is nonzero.
Catalogue: qt-def-nondegenerate-two-dimensional-lie-bialgebra. -/
theorem isNondegenerate_iff_finrank {K : Type u} {L : Type v} [Field K] [LieRing L]
    [LieAlgebra K L] (B : LieBialgebra K L) :
    B.IsNondegenerateTwoDimensional ↔ Module.finrank K L = 2 ∧
      B.cobracket ∘ₗ (LieModule.toModuleHom K L L : L ⊗[K] L →ₗ[K] L) ≠ 0 := by
  constructor
  · rintro ⟨⟨-, -, h⟩, hne⟩
    exact ⟨h, hne⟩
  · rintro ⟨h, hne⟩
    refine ⟨⟨inferInstance, Module.finite_of_finrank_pos ?_, h⟩, hne⟩
    rw [h]
    exact two_pos

section Integers

attribute [local instance] LieRing.ofAssociativeRing

end Integers

end LieBialgebra.FieldRegime
