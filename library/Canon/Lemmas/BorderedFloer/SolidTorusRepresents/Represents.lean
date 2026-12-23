/-
The standard diagram represents the solid torus.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Pieces

/-!
# The diagram of the solid torus

The punctured torus, sent onto the wall, splits the solid torus as the standard diagram says.

## Main results

* `BorderedFloer.SolidModel.solidTorus_represents`.
-/

open scoped Manifold Real
open Set BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (solidTorus torusCircle directions)

noncomputable section

namespace BorderedFloer.SolidModel

/-- The turn of the puncture passes the ends of the arcs in their order. -/
theorem isTurn_turn : AnalyticBorderedDiagram.IsTurn solidTorus.angle turn := by
  refine ⟨by unfold turn; fun_prop, fun a _ b _ h => ?_, by simp [turn], by simp [turn],
    fun q => ?_⟩
  · exact mul_lt_mul_of_neg_left h (by linarith [Real.pi_pos])
  · change turn (((q : ℝ) + 1 / 2) / (4 * 1 : ℕ)) = directions q
    fin_cases q <;> norm_num [turn, directions] <;> ring

/-- The standard diagram of the solid torus represents the solid torus, bordered by the
parametrisation of its boundary. -/
theorem solidTorus_represents : solidTorus.Represents orientation boundaryMap := by
  obtain ⟨hcover, hinter, hout, hin⟩ := pieces_spec
  obtain ⟨fβ, hfβ⟩ := exists_homeomorph_innerPiece
  obtain ⟨fα, hfα⟩ := exists_homeomorph_outerPiece
  obtain ⟨D, hD1, hD2, hD3, hD4⟩ := exists_beta_disc
  refine ⟨isBorderedManifold, wallMap, outerPiece, innerPiece, turn, ?_⟩
  intro S disc outside
  have hS : S = {y | radius ≤ angleDist y ∧ ‖(coe y).1‖ = wall y} := wall_closure
  have hβ : ∀ y, y ∈ S ∪ disc ↔ ‖(coe y).1‖ = wall y := fun y => by
    rw [hS]
    exact Set.ext_iff.1 border_innerPiece y
  have hα : ∀ y, y ∈ S ∪ outside ↔
      radius ≤ angleDist y ∧ (‖(coe y).1‖ = wall y ∨ ‖(coe y).1‖ = 1) := fun y => by
    rw [hS]
    exact Set.ext_iff.1 border_outerPiece y
  refine ⟨fun x hx => ?_, isEmbedding_wallMap, isTurn_turn, continuousOn_collar, hcover,
    hinter.trans hS.symm, ⟨hout, hin⟩, ⟨fβ, fun y => (hβ y).trans (hfβ y)⟩,
    ⟨fα, fun y => (hα y).trans (hfα y)⟩,
    fun j => ⟨D, hD1, hD2, fun z => (hβ _).trans (hD3 z), hD4 j⟩, fun i => i.elim0, fun i => ?_,
    isCooriented_wallMap⟩
  · obtain ⟨h1, h2, -, h4⟩ := wallMap_regular hx
    exact ⟨h1, h2, h4⟩
  · obtain ⟨F, hF1, hF2, hF3, hF4⟩ := exists_arc_disc i
    exact ⟨F, hF1, hF2, fun z => (hα _).trans (hF3 z), hF4⟩

end BorderedFloer.SolidModel
