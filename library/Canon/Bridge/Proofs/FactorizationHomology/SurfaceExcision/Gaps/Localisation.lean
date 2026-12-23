/-
The gaps of thick configurations present the opposite simplex category as a localisation.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.Bars
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.FinalTools

/-!
# The gaps of thick configurations

For every object of the opposite simplex category the thick configurations over it map homotopy
finally to the slice over it, and the functor of gaps is homotopy final.

## Main results

* `FactorizationHomology.Bridge.GapData.isWeakEquivalence_structuredArrow_toOver`
* `FactorizationHomology.Bridge.GapData.isWeakEquivalence_structuredArrow_thickGaps`
-/

open CategoryTheory Limits Canon Opposite
open scoped Simplicial

namespace FactorizationHomology.Bridge.GapData

/-- The thick configurations over an object map homotopy finally to the slice over it. -/
theorem isWeakEquivalence_structuredArrow_toOver (b : SimplexCategoryᵒᵖ) (l : Over b) :
    IsWeakEquivalence
      (terminal.from (nerve (StructuredArrow l (CostructuredArrow.toOver thickGaps b)))) := by
  obtain ⟨⟨n⟩, rfl⟩ : ∃ n : SimplexCategory, op n = b := ⟨b.unop, rfl⟩
  exact isWeakEquivalence_structuredArrow_of_comp (fibreArrow n)
    (CostructuredArrow.toOver thickGaps (op ⦋n⦌)) (isWeakEquivalence_structuredArrow_fibre n) l
    (isWeakEquivalence_structuredArrow_const (isWeakEquivalence_terminalFrom_nerve_fibre n) l _
      fun _ ↦ ⟨Over.mkIdTerminal⟩)

/-- The functor of gaps of thick configurations is homotopy final. -/
theorem isWeakEquivalence_structuredArrow_thickGaps (d : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow d thickGaps))) :=
  isWeakEquivalence_structuredArrow_of_slices thickGaps
    (fun b l ↦ isWeakEquivalence_structuredArrow_toOver b l) d

end FactorizationHomology.Bridge.GapData
