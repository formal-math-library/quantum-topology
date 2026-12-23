/-
The three-sphere with one drawing in a chart.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.FigureImage
import Canon.Lemmas.DGGPR.CubeFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic

/-!
# The three-sphere with a drawing

## Main definitions

* `DefectTQFT.RT.drawnSphere`: the three-sphere with a drawing between empty rows in a chart.

## Main results

* `DefectTQFT.RT.figure_drawnSphere`: its figure is the image of that of the drawing.
-/

open scoped Manifold
open BordismB CategoryTheory Set RibbonGraphB DGGPR DGGPR.Spanning
open LatticeConjectures.Skein (IsSpaceChart)
open DefectTQFT.HandlebodyModel (figure_eq_image)

noncomputable section

universe v u

namespace DefectTQFT.RT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C} (hX : X.pts = ∅) (hY : Y.pts = ∅)

omit [MonoidalCategory C] [RightRigidCategory C] in
private theorem openCube_subset_column : openCube ⊆ column := fun p hp => by
  simp only [openCube, openSquare, mem_prod, mem_Ioo, mem_ofPred_eq] at hp
  exact ⟨⟨⟨hp.1.1.1.le, hp.1.1.2.le⟩, hp.1.2.1.le, hp.1.2.2.le⟩,
    by linarith [hp.2.1], by linarith [hp.2.2]⟩

/-- **A drawing between empty rows in a chart of the three-sphere.** -/
def drawnSphere (d : Diagram X Y) {χ : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier}
    {U : Set (ℝ × ℝ × ℝ)} (hχ : IsSpaceChart (BordismB.sphere 2).orientation χ U)
    (hU : column ⊆ U) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty where
  toBordismB := BordismB.sphere 2
  graph :=
    { bottom := X
      top := Y
      diagram := d
      nhd := U
      chart := fun _ => χ
      isOpen_nhd := hχ.isOpen
      support_subset_nhd := fun _ hp => hU (openCube_subset_column hp.2)
      contMDiffOn_chart := fun _ => hχ.contMDiffOn
      injOn_chart := fun _ => hχ.injOn
      preservesAt_chart := fun _ _ hp => hχ.preservesAt _ hp
      bottom_end := fun _ ha => absurd ha (hX ▸ notMem_empty _)
      marks_bottom := fun _ hp => False.elim hp
      top_end := fun _ ha => absurd ha (hY ▸ notMem_empty _)
      marks_top := fun _ hp => False.elim hp }
  weight := 0

theorem figure_drawnSphere (d : Diagram X Y) {χ : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier}
    {U : Set (ℝ × ℝ × ℝ)} (hχ : IsSpaceChart (BordismB.sphere 2).orientation χ U)
    (hU : column ⊆ U) :
    (drawnSphere hX hY d hχ hU).graph.figure = Figure.image (𝓡∂ (2 + 1)) χ d.figure :=
  figure_eq_image (drawnSphere hX hY d hχ hU).graph hX hY fun _ => rfl

end DefectTQFT.RT
