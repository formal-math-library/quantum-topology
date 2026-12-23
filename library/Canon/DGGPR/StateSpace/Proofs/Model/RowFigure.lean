/-
The figures of the fillings with rows, read in space.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.SpaceFigures
import Canon.DGGPR.StateSpace.Proofs.Model.RowFilling

/-!
# The figures of fillings with rows

The figure of a filling with a row is the image in the handlebody of the part inside the cube of
the figure of its drawing, bent into space.

## Main definitions

* `FieldTheoryResults.DGGPR.rowCubeFigure`: the part of the drawing inside the cube.

## Main results

* `FieldTheoryResults.DGGPR.mem_rowNhd_of_mem_rowCubeFigure`: it lies where the bent cube is a chart.
* `FieldTheoryResults.DGGPR.figure_rowFilling`, `FieldTheoryResults.DGGPR.figure_rowFilling_space`: the figures.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR DGGPR.Spanning
open DGGPR.StateSpace

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {g : ℕ} {s : Shrink} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {row : List (C × Bool)} {X : Fin (g + 1) → C}
  {φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)}

variable (g) in
/-- The part inside the cube of the figure of the drawing of a filling. -/
def rowCubeFigure (row : List (C × Bool)) (X : Fin (g + 1) → C)
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)) : Figure C :=
  ({z ∈ (Handlebody.handleDiagram g row (DefectTQFT.HandlebodyModel.loopColours g X) φ).figure.1 |
      z.1 ∈ openCube},
    (Handlebody.handleDiagram g row (DefectTQFT.HandlebodyModel.loopColours g X) φ).figure.2)

variable (s) in
/-- **The part of the drawing inside the cube lies where the bent cube is a chart.** -/
theorem mem_rowNhd_of_mem_rowCubeFigure :
    (∀ z ∈ (rowCubeFigure g row X φ).1, z.1 ∈ rowNhd g s) ∧
      ∀ w ∈ (rowCubeFigure g row X φ).2, ∀ q, w.1 q ∈ rowNhd g s := by
  refine ⟨fun z hz => support_subset_rowNhd
    ⟨Diagram.fst_mem_support_of_mem_figure _ hz.1, hz.2⟩, ?_⟩
  rintro _ ⟨c, rfl⟩ q
  exact support_subset_rowNhd ⟨Or.inr (mem_iUnion.2 ⟨c, q, q.2, rfl⟩),
    (Handlebody.handleDiagram g row (DefectTQFT.HandlebodyModel.loopColours g X)
      φ).plaque_mem_openCube c q q.2⟩

theorem rowNhd_nonempty (row : List (C × Bool)) (X : Fin (g + 1) → C)
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)) : (rowNhd g s).Nonempty :=
  ⟨_, (mem_rowNhd_of_mem_rowCubeFigure s (φ := φ)).2 _ ⟨(0 : Fin 1), rfl⟩
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩

/-- The figure of a filling, through its chart. -/
theorem figure_rowFilling : (rowFilling g s row X φ).graph.figure =
    Figure.image (𝓡∂ (2 + 1)) (rowChart g s) (rowCubeFigure g row X φ) := by
  show (⨆ _ : (rowNhd g s).Nonempty,
    Figure.image (𝓡∂ (2 + 1)) (rowChart g s) (rowCubeFigure g row X φ)) = _
  rw [ciSup_pos (rowNhd_nonempty row X φ)]

/-- **The figure of a filling**, in space. -/
theorem figure_rowFilling_space : (rowFilling g s row X φ).graph.figure =
    Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g)
      ((rowCubeFigure g row X φ).map (rowMap g s)) := by
  rw [figure_rowFilling, DefectTQFT.HandlebodyModel.figureImage_map]
  · rfl
  · exact fun z hz => ⟨(contDiff_rowMap g s).differentiable (by simp) _,
      DefectTQFT.HandlebodyModel.mdifferentiableAt_ofSpace
        ((mem_rowNhd_of_mem_rowCubeFigure s).1 z hz).2⟩

end FieldTheoryResults.DGGPR

end
