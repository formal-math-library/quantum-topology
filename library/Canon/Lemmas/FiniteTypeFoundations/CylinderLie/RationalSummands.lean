/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FiniteTypeFoundations.CylinderLie.Graded

/-!
# The summands of the Lie algebra of homology cylinders

The Lie algebra `Gr^Y C ⊗ ℚ` of the homology cylinders over a surface is the direct sum of the
rational vector spaces `(C[k]/Y_{k+1}) ⊗ ℚ` of the quotient groups of the filtration by claspers.

## Main results

* `FiniteTypeFoundations.CylinderLie.exists_rationalGr_equiv_directSum`: the summands.
-/

open scoped DirectSum TensorProduct

namespace FiniteTypeFoundations.CylinderLie

/-- **The summands of `Gr^Y C ⊗ ℚ`** are the quotient groups `C[k]/Y_{k+1}` with rational scalars,
and the class of a homology cylinder `x` in `C[k]` is `{x} ⊗ 1`. -/
theorem exists_rationalGr_equiv_directSum {g : ℕ} {T : CongruenceFiltration (Cylinder g)}
    (hT : IsYFiltration T) :
    ∃ e : RationalGr hT ≃ₗ[ℚ] ⨁ k : ℕ+, ℚ ⊗[ℤ] Additive (T.gradedPiece k),
      ∀ (k : ℕ+) x (hx : x ∈ yTerm g k), e (rationalClass hT k x hx) =
        DirectSum.lof ℚ ℕ+ (fun k : ℕ+ => ℚ ⊗[ℤ] Additive (T.gradedPiece k)) k
          (1 ⊗ₜ .ofMul ⟨T.unitsMk k x, x, rfl, (hT.2 k x 1).2 hx⟩) := by
  obtain ⟨e, he⟩ := RationalPiece.exists_equiv hT.2
  refine ⟨e.trans (TensorProduct.directSumRight ℤ ℚ ℚ _), fun k x hx => ?_⟩
  exact (congrArg _ (he k x hx)).trans (TensorProduct.directSumRight_tmul_lof ..)

end FiniteTypeFoundations.CylinderLie
