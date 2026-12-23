/-
The slab in which a loop passes under one vertical ribbon and over the other.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Standard.Expressions
import Canon.Lemmas.DefectTQFT.LaneEnds
import Canon.Lemmas.RibbonGraph.LaneBraid

/-!
# The crossing slab of a loop

The loop around a standard fragment passes under the ribbon of `U` and over that of `V`.  A slab
which shows the four strands as lanes, `U` in front of the loop and the loop in front of `V`
wherever their projections meet, has the value of the two crossings.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.Standard.crossings`: the two crossings.
* `DefectTQFT.FrobeniusNetwork.Standard.crossingLanes`: the lanes of their drawing.

## Main results

* `DefectTQFT.FrobeniusNetwork.Standard.figure_crossings`: the figure of the two crossings.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace DefectTQFT.FrobeniusNetwork.Standard

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A U V : C)

/-- The crossings of `U` over the left leg and of the right leg over `V`. -/
def crossings : RibbonDiagramB C ((up U ⊗ up A) ⊗ (up A ⊗ up V))
    ((up A ⊗ up U) ⊗ (up V ⊗ up A)) :=
  (RibbonDiagramB.crossing (up U) (up A)).tensor (RibbonDiagramB.crossing (up A) (up V))

/-- The four lanes of their drawing: `U`, the two legs, `V`. -/
def crossingLanes : Lanes 4 :=
  Lanes.crossLanes.juxtapose Lanes.crossLanes

/-- The colours of the four lanes. -/
abbrev crossingColour : Fin 4 → C :=
  ![U, A, A, V]

/-- The front lane has the higher rank. -/
abbrev crossingRank : Fin 4 → ℝ :=
  ![3, 2, 1, 0]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The lanes of the two crossings are layered. -/
theorem layered_crossingLanes : crossingLanes.Layered crossingRank :=
  Lanes.layered_juxtapose
    (Lanes.layered_crossLanes (by norm_num [Fin.castAdd, Fin.castLE]))
    (Lanes.layered_crossLanes (by simp [Fin.natAdd]))

/-- The two crossings are drawn by their lanes. -/
theorem figure_crossings :
    (crossings A U V).figure =
      (crossingLanes.tracks (crossingColour A U V) fun _ => true).figure := by
  rw [crossingLanes, Lanes.figure_juxtapose]
  refine Eq.symm (congrArg₂ (fun F G : Figure C => F.map (Block.tube fun _ => Block.lHalf) ⊔
    G.map (Block.tube fun _ => Block.rHalf)) ?_ ?_)
  · rw [show (fun i : Fin 2 => crossingColour A U V (Fin.castAdd 2 i)) = ![U, A] from
        funext fun i => by fin_cases i <;> rfl,
      show (fun _ : Fin 2 => true) = ![true, true] from funext fun i => by fin_cases i <;> rfl]
    exact Lanes.figure_crossLanes rfl rfl
  · rw [show (fun i : Fin 2 => crossingColour A U V (Fin.natAdd 2 i)) = ![A, V] from
        funext fun i => by fin_cases i <;> rfl,
      show (fun _ : Fin 2 => true) = ![true, true] from funext fun i => by fin_cases i <;> rfl]
    exact Lanes.figure_crossLanes rfl rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The lanes start at the places of the bottom row. -/
theorem boundary_crossingLanes_zero :
    (RibbonDiagramB.boundary ((up U ⊗ up A) ⊗ (up A ⊗ up V))).pts =
      ((crossingLanes.tracks (crossingColour A U V) fun _ => true).boundary 0).pts := by
  show (((RibbonDiagramB.point (U, true)).tensor (RibbonDiagramB.point (A, true))).tensor
    ((RibbonDiagramB.point (A, true)).tensor (RibbonDiagramB.point (V, true)))).pts = _
  ext z
  simp [RibbonDiagramB.point, Boundary.tensor, Boundary.movePt, Block.app_rect, Block.lin_rect,
    MovingPoints.boundary, Lanes.tracks, crossingLanes, Lanes.juxtapose, Lanes.crossLanes,
    braidLine_of_le, Fin.addCases, Fin.exists_fin_succ, Block.lHalf, Block.rHalf, eq_comm]
  norm_num
  tauto

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The lanes end at the places of the top row. -/
theorem boundary_crossingLanes_one :
    (RibbonDiagramB.boundary ((up A ⊗ up U) ⊗ (up V ⊗ up A))).pts =
      ((crossingLanes.tracks (crossingColour A U V) fun _ => true).boundary 1).pts := by
  show (((RibbonDiagramB.point (A, true)).tensor (RibbonDiagramB.point (U, true))).tensor
    ((RibbonDiagramB.point (V, true)).tensor (RibbonDiagramB.point (A, true)))).pts = _
  ext z
  simp [RibbonDiagramB.point, Boundary.tensor, Boundary.movePt, Block.app_rect, Block.lin_rect,
    MovingPoints.boundary, Lanes.tracks, crossingLanes, Lanes.juxtapose, Lanes.crossLanes,
    braidLine_of_ge (_ : ℝ) (show (8 / 9 : ℝ) ≤ 1 by norm_num), Fin.addCases, Fin.exists_fin_succ, Block.lHalf, Block.rHalf, eq_comm]
  norm_num
  tauto

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

end DefectTQFT.FrobeniusNetwork.Standard

end
