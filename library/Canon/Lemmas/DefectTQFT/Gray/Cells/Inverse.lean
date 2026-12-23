import Canon.Lemmas.DefectTQFT.Gray.Cells.IdBall
import Canon.Lemmas.DefectTQFT.Gray.Cells.VComp
import Canon.Lemmas.DefectTQFT.Gray.ClosedBallLaws

/-!
# Inverse cells

A cell is, by the identity laws, a product whose top is turned by a map supported in a smaller
square. The product with that turn moved to the bottom of the end is inverse to it: both stacks
are products turned nowhere, as identity balls are.

## Main results

* `DefectTQFT.DualPresentation.IsCell.exists_inverse_of_turned`.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {P : DualPresentation A} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b} {X X' : FoldedSequence f g}

/-- A cell has an inverse cell, provided the product on a diagram is a ball with the bottom of its
end turned by any map of diagrams supported in a smaller square. -/
theorem DualPresentation.IsCell.exists_inverse_of_turned
    (hB : P.dualGrayBordisms.toGrayBordisms.IsCoherent)
    (hturn : ∀ {Z Z' : FoldedSequence f g} {τ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {c : ℝ}, 0 < c →
      IsDiagramMap τ Z' Z →
      (∀ p : ℝ × ℝ, p.1 ∉ Ioo c (1 - c) ∨ p.2 ∉ Ioo c (1 - c) → τ p = p) →
      ∃ t : DefectObj.empty D ⟶ P.sphere Z' Z, P.IsProductCell t Z τ (Homeomorph.refl _))
    {s : DefectObj.empty D ⟶ P.sphere X X'} (hs : P.IsCell s) :
    ∃ t, P.IsCell t ∧ P.dualGrayBordisms.vcompBalls s t = P.dualGrayBordisms.idBall X ∧
      P.dualGrayBordisms.vcompBalls t s = P.dualGrayBordisms.idBall X' := by
  have htame : ∀ Z : FoldedSequence f g,
      IsTame univ (productMark FoldedLabel.glyph Z) (fun _ => []) 0 :=
    fun Z => (Z.isRegularPicture FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph).isTame
  have e₁ : ∀ θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (Homeomorph.refl (ℝ × ℝ)).trans θ = θ :=
    fun _ => Homeomorph.ext fun _ => rfl
  obtain ⟨τ₀, hτ₀⟩ := hs
  have hid := (P.isProductCell_idBall X').rebase hτ₀.top (htame _) (htame _) (htame _)
  rw [e₁] at hid
  obtain ⟨τ, hτ, -, c, hc, hτf⟩ := hτ₀.vcompBalls hid
  rw [show P.dualGrayBordisms.vcompBalls s (P.dualGrayBordisms.idBall X') = s from
    hB.vcompBalls_idBall s] at hτ
  obtain ⟨t, ht⟩ := hturn hc hτ.top hτf
  refine ⟨t, ht.isCell (htame _) (htame _), ?_, ?_⟩
  · obtain ⟨χ, hχ, e, -⟩ := hτ.vcompBalls ht
    obtain rfl := e rfl
    exact hχ.pictured.unique (P.isProductCell_idBall X).pictured
  · have hinv := hτ.top.symm (htame X')
    have hs' := hτ.rebase hinv (htame _) (htame _) (htame _)
    have ht' := ht.rebase hinv (htame _) (htame _) (htame _)
    rw [e₁, τ.self_trans_symm] at hs' ht'
    obtain ⟨χ, hχ, e, -⟩ := ht'.vcompBalls hs'
    obtain rfl := e rfl
    exact hχ.pictured.unique (P.isProductCell_idBall X').pictured

end DefectTQFT

end
