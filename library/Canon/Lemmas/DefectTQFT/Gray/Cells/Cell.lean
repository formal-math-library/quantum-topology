import Canon.Lemmas.DefectTQFT.Gray.Cells.Basic

/-!
# Cells over their lower diagram

A cell is a closed ball pictured as the product on the diagram at the bottom of its end with the
top turned by a map of diagrams. Every product cell is one.

## Main definitions and results

* `DefectTQFT.DualPresentation.IsCell`.
* `DefectTQFT.DualPresentation.IsProductCell.isCell`.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT.DualPresentation

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g f' g' : SurfaceWord A.data a b} {X X' : FoldedSequence f g}

/-- The closed ball is the product on its lower diagram with the top turned. -/
def IsCell (P : DualPresentation A) (s : DefectObj.empty D ⟶ P.sphere X X') : Prop :=
  ∃ τ, P.IsProductCell s X (Homeomorph.refl _) τ

variable {P : DualPresentation A} {s : DefectObj.empty D ⟶ P.sphere X X'}

/-- Every product cell is a cell. -/
theorem IsProductCell.isCell {X₀ : FoldedSequence f' g'} {θ θ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (h : P.IsProductCell s X₀ θ θ')
    (hX : IsTame univ (productMark FoldedLabel.glyph X) (fun _ => []) 0)
    (hX' : IsTame univ (productMark FoldedLabel.glyph X') (fun _ => []) 0) : P.IsCell s := by
  refine ⟨θ'.trans θ.symm, ?_⟩
  have hr := h.rebase (h.bottom.symm hX) hX hX' hX
  rwa [θ.self_trans_symm] at hr

/-- A cell moved to any diagram that its lower diagram is mapped to. -/
theorem IsCell.exists_isProductCell (h : P.IsCell s) {X₀ : FoldedSequence f' g'}
    {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hθ : IsDiagramMap θ X X₀)
    (hX : IsTame univ (productMark FoldedLabel.glyph X) (fun _ => []) 0)
    (hX' : IsTame univ (productMark FoldedLabel.glyph X') (fun _ => []) 0)
    (hX₀ : IsTame univ (productMark FoldedLabel.glyph X₀) (fun _ => []) 0) :
    ∃ θ', P.IsProductCell s X₀ θ θ' := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨τ.trans θ, ?_⟩
  have hr := hτ.rebase hθ hX hX' hX₀
  rwa [show (Homeomorph.refl (ℝ × ℝ)).trans θ = θ from Homeomorph.ext fun _ => rfl] at hr

end DefectTQFT.DualPresentation

end
