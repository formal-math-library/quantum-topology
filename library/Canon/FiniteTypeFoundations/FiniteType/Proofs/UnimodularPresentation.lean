/-
Unimodular presentations of classes with a linking matrix.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Exists
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Brackets
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.WordMoves
import Canon.Lemmas.FiniteTypeFoundations.QTangle.WritheLinking
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryLinkingMatrix
import Canon.Lemmas.Tangle.Parenthesized

/-!
# Unimodular presentations

A class with a linking matrix `L` is presented by a framed tangle whose matrix on arcs and
circles has a unimodular block of the circles with the Schur complement `L`.

## Main results

* `FiniteTypeFoundations.LagrangianClass.HasLinking.exists_hasWrithe`.
-/

open Matrix

noncomputable section

namespace FiniteTypeFoundations

/-- **A class with a linking matrix has a unimodular presentation**: the writhes of a diagram of
it have a unimodular block of the circles and the Schur complement of this block is the linking
matrix. -/
theorem LagrangianClass.HasLinking.exists_hasWrithe {g f : ℕ} {c : LagrangianClass g f}
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (hL : c.HasLinking L) :
    ∃ (k : ℕ) (U : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (C : Matrix (ArcIndex g f) (Fin k) ℤ)
      (N : Matrix (Fin k) (Fin k) ℤ) (S : FramedTangleB (g + f) k),
      U.IsSymm ∧ N.IsSymm ∧ IsUnit N.det ∧ U - C * N⁻¹ * Cᵀ = L ∧
        HasWrithe S (fromBlocks U C Cᵀ N) ∧ IsPresentedClass S c.1 := by
  obtain ⟨M, hMc, T, hT, hTM, hTL⟩ := hL
  obtain ⟨T', hcob, hpres, k, S, N, hstraight, hN, hsymm, hdet⟩ :=
    exists_unimodular_straightPresentation T hT
  have hS := hstraight.isSurgeryPresentation
  have hT' : T'.toCobordism.IsHomologyCube := hcob ▸ hT
  obtain ⟨L', hL', -⟩ := T'.existsUnique_isLinkingMatrix hT'
  obtain rfl : L' = L :=
    Cobordism.IsLinkingMatrix.unique ⟨T', hT', hpres M hTM, hL'⟩ ⟨T, hT, hTM, hTL⟩
  obtain ⟨w, hw⟩ := NonAssocWord.exists_length_eq g
  obtain ⟨v, hv⟩ := NonAssocWord.exists_length_eq f
  obtain ⟨D, hD, -⟩ := QTangleDecomposition.exists_presents_boundary hS w v hw hv
  obtain ⟨U, C, hU, hW⟩ := hD.exists_linkingMatrix hS hN
  refine ⟨k, U, C, N, S, hU, hsymm, hdet, ?_, ?_, T', M, hS, hpres M hTM, hMc⟩
  · have h := hS.det_smul_linkingMatrix hN hD hW hL'
    refine smul_right_injective _ hdet.ne_zero ?_
    show N.det • (U - C * N⁻¹ * Cᵀ) = N.det • L'
    rw [h, smul_sub, Matrix.inv_def, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Ring.mul_inverse_cancel _ hdet, one_smul]
  · obtain ⟨K, J, hK, -⟩ := hS
    exact ⟨hK.hasStandardEnds, D, hD, hW⟩

end FiniteTypeFoundations

end
