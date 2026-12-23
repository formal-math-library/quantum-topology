/-
The calculus of linking matrices for Y-equivalence classes of Lagrangian cobordisms.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Reach
import Canon.FiniteTypeFoundations.FiniteType.Proofs.UnimodularPresentation
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingLaws
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PairLinking

/-!
# Linking matrices classify classes up to surgeries along Y-graphs

The linking matrix of a Lagrangian cobordism is the Schur complement of that of the link of a
surgery presentation, so it is symmetric; and it vanishes between top components.

## Main results

* `FiniteTypeFoundations.LagrangianClass.exists_hasLinking_blocks`
* `FiniteTypeFoundations.linkingCalculus`
-/

noncomputable section

namespace FiniteTypeFoundations

open Matrix

/-- **Every Lagrangian class has a linking matrix, symmetric and zero between top components.** -/
theorem LagrangianClass.exists_hasLinking_blocks {g f : ℕ} (c : LagrangianClass g f) :
    ∃ (A : Matrix (Fin g) (Fin f) ℤ) (B : Matrix (Fin f) (Fin f) ℤ),
      B.IsSymm ∧ c.HasLinking (fromBlocks 0 A Aᵀ B) := by
  obtain ⟨M, hMc, hM⟩ := c.2
  obtain ⟨L, hL⟩ := hM.exists_isLinkingMatrix
  obtain ⟨k, U, C, N, S, hU, hN, -, e, -, -⟩ :=
    LagrangianClass.HasLinking.exists_hasWrithe (c := c) ⟨M, hMc, hL⟩
  have hs : L.IsSymm := by
    rw [← e, IsSymm, transpose_sub, transpose_mul, transpose_mul, transpose_transpose,
      transpose_nonsing_inv, hU.eq, hN.eq, Matrix.mul_assoc]
  have e : L = fromBlocks 0 L.toBlocks₁₂ L.toBlocks₁₂ᵀ L.toBlocks₂₂ := by
    ext (i | i) (j | j)
    · exact hM.linkingMatrix_inl_inl hL i j
    · rfl
    · exact hs.apply _ _
    · rfl
  exact ⟨L.toBlocks₁₂, L.toBlocks₂₂, IsSymm.ext fun i j => hs.apply (Sum.inr i) (Sum.inr j),
    M, hMc, e ▸ hL⟩

/-- Linking matrices classify classes up to surgeries along Y-graphs, with the laws of linking. -/
theorem linkingCalculus : LinkingCalculus where
  shape := LagrangianClass.exists_hasLinking_blocks
  realise _ _ hB := exists_hasLinking _ _ hB
  comp := hasLinking_comp
  tensor := hasLinking_tensor
  identity := hasLinking_identity
  reach := reflTransGen_isYGraphSurgery_of_hasLinking

end FiniteTypeFoundations
