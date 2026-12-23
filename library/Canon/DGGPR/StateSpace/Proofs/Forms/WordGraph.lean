import Canon.DGGPR.StateSpace.Proofs.Bichrome.Steps
import Canon.DGGPR.StateSpace.Proofs.Bichrome.WordClosing
import Canon.Lemmas.RibbonDiagram.DrawnParts

/-!
# The coupons of a closing

Any expression in elementary graphs from a row to the linking feet closes up outside the handlebody.
The coupons of the closing are those of the expression.

## Main results

* `FieldTheoryResults.DGGPR.exists_wordGraph`
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Canon.SpinTQFT DGGPR DGGPR.StateSpace
open LatticeConjectures.Skein.LabelledLanes (labelRow)
open DefectTQFT.HandlebodyModel (footColour linkRow segFigure)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-- **The closing of an expression** and its coupons. -/
theorem exists_wordGraph {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) {g : ℕ} {s : Shrink} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hcube : ∀ p ∈ wordCube, wordPlace g δ p ∈ cofillingNhd g s)
    {R : FreeMonoidalCategory (C × Bool)} (Y : ℕ → C)
    (E : RibbonDiagramB C R (labelRow (footColour Y Y) (linkRow (g + 1))))
    (hE : ∀ j, 16 / 5 * RibbonDiagramB.rowY R j - 5 / 2 =
      DGGPR.StateSpace.Handlebody.rowPlace (RibbonDiagramB.ends R).length j) :
    ∃ G : CobordismGraph (S := rowSurface g s (RibbonDiagramB.ends R))
        (S' := DecoratedSurface.empty) (Complement.bordism g),
      G.figure = closingImage g s ((footedFigure E).map (wordPlace g δ) ⊔
        ({z | ∃ j ≤ g, (z.1, z.2.1, z.2.2.1) ∈ linkLoops g j ∧ z.2.2.2 = Y j}, ∅)) ∧
      ∀ c, G.diagram.couponRow c ∈ RibbonDiagramB.couponRows E := by
  obtain ⟨Γ, hΓ⟩ := exists_wordLinkDiagram hθ Y E hE hδ hδ'
  have hsol := notMem_solid_of_linkDiagram g s R Γ hΓ (isClear_word Y Y hcube E)
  have hpts : (rowLevel g R (footColour Y Y)).pts = rowPoints g (RibbonDiagramB.ends R) := rfl
  refine ⟨(rowCofilling g s (RibbonDiagramB.ends R) hpts Γ hsol).graph,
    (figure_rowCofilling g s _ hpts Γ hsol).trans (congrArg (Figure.image _ _)
      (sep_openCube_wordLinkDiagram hδ hcube Y E hE hΓ)), fun c => ?_⟩
  obtain ⟨D, hD⟩ := E.isDrawn
  rw [closing_figure_eq, ← hD, sup_right_comm, sup_comm] at hΓ
  have hc : (unitSquare.domRestrict (Γ.plaque c), Arrow.mk (Γ.colouring.coupon c)) ∈
      (D.figure.map (wordPlace g δ)).2 := by
    rcases hΓ.le.2 ⟨c, rfl⟩ with h | h | h
    · exact h
    · simp [rowLines, Prod.snd_iSup, lineFigure, segFigure] at h
    · exact h.elim
  obtain ⟨c', hc'⟩ := Diagram.exists_couponRow_eq
    ((contDiff_wordPlace g δ).differentiable (by simp)) (injective_wordPlace g hδ) hΓ (by
      rintro z (hz | ⟨j, hj, hz, -⟩) p hp e
      · simp only [rowLines, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
        obtain ⟨i, t, ht, a, -, b, -, c, rfl⟩ := hz
        have h : 9 / 16 + p.2.2 / 32 = t := congrArg (fun p => p.2.2) e
        linarith [ht.2, hp.2.1]
      · have h : 9 / 16 + p.2.2 / 32 = z.1.2.2 := congrArg (fun p => p.2.2) e
        linarith [(loopSet_mem hj ⟨_, hz, rfl⟩).2, hp.2.2]) hc
  exact hc' ▸ RibbonDiagramB.couponRow_mem_couponRows E hD c'

end FieldTheoryResults.DGGPR

end
