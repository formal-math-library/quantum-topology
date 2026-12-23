import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Covered
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Step

/-!
# Framed critical points along the sheets

A family valid along orbits, framed over the boundary of the parameters and at the critical points
where the Hessian vanishes on the second vector, deforms, fixed over the boundary, to one whose
critical points are all framed.

## Main results

* `CobordismLow.DimensionTwo.Framed.exists_sheetStage`.
-/

open Set Canon.Bordism
open CobordismLow.Generic (atParam)

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- **The stage of the sheets.** All critical points become framed by a deformation fixing the
members over the boundary. -/
theorem exists_sheetStage {x : StructuredFamily (fieldStructure labelType) m k b}
    (hx : IsOrbitValidOver x N univ)
    (hbd : ∀ s : Canon.TopologicalSimplex b.len, (∃ l, s l = 0) →
      HasCriticalPointsIn CriticalData.IsFramed (atParam x s))
    (hzero : HasCriticalPointsIn (fun J ↦ J.hessVV = 0 → J.IsFramed) x) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      G.FixesOver {s | ∃ l, s l = 0} ∧ HasCriticalPointsIn CriticalData.IsFramed y := by
  obtain ⟨j, hj⟩ := exists_isSheetCovered hx hbd hzero
  have hstep : ∀ j (y : StructuredFamily (fieldStructure labelType) m k b),
      IsSheetCovered y N (j + 1) → ∃ (z : _) (G : Tower.Deformation y z),
        G.FixesOver {s | ∃ l, s l = 0} ∧ IsSheetCovered z N j := fun j y h ↦ by
    obtain ⟨hN, W, f, hf, hW, S, B, hS, hSf, hB, hcov⟩ := h
    obtain ⟨z, G, W', f', S', B', hG, hN', hf', hW', hS', hSf', hB', hcov'⟩ :=
      exists_sheetBox_step hN hf hW hS hSf B hB hcov
    exact ⟨z, G, hG, hN', W', f', hf', hW', S', B', hS', hSf', hB', hcov'⟩
  obtain ⟨y, G, hG, hy⟩ :=
    Tower.exists_fixesOver_induction (P := fun j y ↦ IsSheetCovered y N j) hstep j x hj
  exact ⟨y, G, hG, hy.hasCriticalPointsIn⟩

end CobordismLow.DimensionTwo.Framed
