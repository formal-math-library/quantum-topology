/-
The ribbons of an expression in elementary ribbon graphs lie in the cube.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# Ribbons in the cube

## Main results

* `DGGPR.mem_cube_of_mem_figure`
-/

open CategoryTheory RibbonGraphB Set

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The ribbons of an expression lie over the open square, in the cube. -/
theorem mem_cube_of_mem_figure {X Y : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X Y)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ E.figure.1) :
    (z.1.1, z.1.2.1) ∈ openSquare ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨D, hD⟩ := E.isDrawn
  rw [← hD] at hz
  exact D.mem_openSquare_and_mem_Icc_of_mem_support (D.fst_mem_support_of_mem_figure hz)

end DGGPR
