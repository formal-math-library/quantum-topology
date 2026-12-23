/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimSegment
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimCover
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Weight

/-!
# The two ends of the slit of an arc

The halves of the slit of an arc on the copy towards the outputs at its end are those on the copy
towards the inputs at its start.

## Main results

* `FieldTheoryResults.CutExterior.cellSide_slit_perm`: the sides of the slit at the end of an arc.
-/

open Set
open FieldTheoryResults.SurgeryHQFT HQFTExterior
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.TetraSystem

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- **The sides of the slit at the end of an arc are those at its start.** -/
theorem cellSide_slit_perm (c : Fin Γ.coupons) (j : Fin (Γ.size c)) :
    cellSide Γ c true j 1 0 1 = slitSide Γ (sideArc Γ c true j) true ∧
      cellSide Γ c true j 2 1 2 = slitSide Γ (sideArc Γ c true j) false := by
  have key : ∀ (b : Bool) (m : Fin 4) {r : ℕ} (hr : 0 < r) (k : Fin r),
      cellIndex k m = .inl (k, b) → ∀ u : stdSimplex ℝ (Fin 2),
        (stdFace hr (cellTriangle k m) (stdSimplex.map (slitCorner b).succAbove u) : ℂ) =
          (k : ℕ) + slitOffset b u := fun b m r hr k hk u =>
    coe_stdFace_slit hr k b _ (congrArg (number r) hk) u
  have main : ∀ (b : Bool) (m : Fin 4) (l l' : Fin 3),
      (slitCorner b).succAbove 0 = l → (slitCorner b).succAbove 1 = l' →
      (∀ {r : ℕ} (k : Fin r), cellIndex k m = .inl (k, b)) →
      cellSide Γ c true j m l l' =
        cellSide Γ (sideArc Γ c true j).1 false (sideArc Γ c true j).2 m l l' := by
    intro b m l l' e₀ e₁ hk
    simp only [cellSide, ← e₀, ← e₁, ← map_edgeMiddle]
    show rimPoint Γ c true _ = rimPoint Γ (sideArc Γ c true j).1 false _
    rw [key b m _ _ (hk _), key b m _ _ (hk _)]
    exact (rimPoint_eq_of_perm Γ (Γ.perm.apply_symm_apply ⟨c, j⟩) (norm_slitOffset b _)).symm
  exact ⟨main true 1 0 1 rfl rfl fun _ => rfl, main false 2 1 2 rfl rfl fun _ => rfl⟩

end FieldTheoryResults.CutExterior

end
