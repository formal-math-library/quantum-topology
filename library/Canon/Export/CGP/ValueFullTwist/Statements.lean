import Canon.Export.CGP.SpaceGraph
import Canon.CGP.RenormalizedGraph

/-!
# A full twist on a projective strand

Statement that a full twist inserted in a strand of projective colour multiplies the renormalised
invariant by the twist scalar of the colour, or by its inverse.
-/

open CategoryTheory MonoidalCategory QuantumGroup UnrolledSl2

namespace Export

/-- **Full twist of a strand.** Let `U` be a projective weight module with twist `θ • 𝟙`.  Let
`T` meet a cylinder in one straight strand coloured `U`, directed upwards and framed by the first
coordinate direction, and let `T'` agree with `T` outside and have a full positive, or negative,
twist of that strand inside.  Then both have values of the renormalised invariant, and that of
`T'` is `θ`, or `θ⁻¹`, times that of `T`.

Catalogue: qt-thm-w-export-value-fulltwist-single
Convention: the cylinder is any oriented embedded cube and space the open cube; positive means the right-handed turn of `RibbonDiagramB.twist`; `r ≥ 2`, below which `F'` is not defined. -/
theorem value_fullTwist_single {r : ℕ} [NeZero r] (hr : 2 ≤ r) {U : WeightModuleB r}
    (hU : Projective U) {θ : ℂ} (hθ : (WeightModuleB.twist r).hom.app U = θ • 𝟙 U)
    (T T' : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary (WeightModuleB r)) ∅)
    (ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ) (positive : Bool)
    (hT : IsDrawnInSpaceCube ε
      ![RibbonDiagramB.id (FreeMonoidalCategory.of (U, true)),
        if positive then RibbonDiagramB.twist (FreeMonoidalCategory.of (U, true))
        else RibbonDiagramB.twistInv (FreeMonoidalCategory.of (U, true))]
      ![T, T']) :
    (∃ x, CGP.IsRenormalizedValue r T x) ∧ (∃ x, CGP.IsRenormalizedValue r T' x) ∧
      ∀ x x' : ℂ, CGP.IsRenormalizedValue r T x → CGP.IsRenormalizedValue r T' x' →
        x' = (if positive then θ else θ⁻¹) * x := sorry

end Export
