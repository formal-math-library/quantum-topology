/-
Diagrams in the neighbourhood of a spine near the marks.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.CutState
import Canon.Homfly.GraphBasis.Proofs.Spanning.TubeEnds

/-!
# Diagrams near the marks

A cut of a spine towards a mark is a tube that goes on to the top face.  Near this face every
diagram with the top of the spine agrees with the spine, so it is there one straight strand.

## Main definitions

* `SkeinStructure.GraphBasis.cutFace`: the direction in which a cut goes on to the face.

## Main results

* `SkeinStructure.GraphBasis.exists_straightEnd`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} {M : DecoratedCobordism DecoratedSurface.empty S}

open Classical in
/-- The direction in which a cut towards a mark goes on to the top face. -/
def cutFace (M : DecoratedCobordism DecoratedSurface.empty S) (b : SpineCut M) : Option Bool :=
  if M.graph.diagram.graph.IsFree b.1 then some (b.1.2 == M.graph.diagram.graph.dir b.1.1)
  else none

/-- The cuts towards the marks go on to the face. -/
theorem isSome_cutFace {b : SpineCut M} :
    (cutFace M b).isSome ↔ M.graph.diagram.graph.IsFree b.1 := by
  unfold cutFace
  split_ifs with h <;> simp [h]

/-- The middle of a cut as that of a tube. -/
theorem cutInterval_eq (b : SpineCut M) : cutInterval M b = tubeMid (cutFace M b) := by
  unfold cutInterval cutFace
  split_ifs with h h'
  · rw [h', beq_self_eq_true, tubeMid]
  · rw [beq_false_of_ne h', tubeMid]
  · rw [tubeMid]

/-- The middle of a cut towards a mark rises to the top face. -/
theorem SpineFrame.exists_height_lt (F : SpineFrame M) {b : SpineCut M} {up : Bool}
    (hb : cutFace M b = some up) {η : ℝ} (hη : 0 < η) : ∃ z₀ ∈ tubeMid (cutFace M b),
      ∀ p ∈ overSquare (tubeHeights (cutFace M b) ∩ beyond up z₀), 1 - η < (F.cut b p).2.2 := by
  have hf : M.graph.diagram.graph.IsFree b.1 := isSome_cutFace.1 (hb ▸ rfl)
  obtain ⟨z₀, hz₀, h⟩ := F.face_limit b hf η hη
  rw [cutFace, if_pos hf, Option.some_inj] at hb
  rw [cutInterval_eq] at hz₀
  refine ⟨z₀, hz₀, fun p hp => h p ⟨hp.1, (cutInterval_eq b).symm ▸ hp.2.1⟩ ?_⟩
  have h2 := hp.2.2
  subst hb
  split_ifs with h'
  · simpa [beyond, h'] using h2
  · simpa [beyond, h'] using h2

/-- Near the face a diagram is one straight strand in a cut towards a mark. -/
theorem exists_straightEnd (F : SpineFrame M) (D : Diagram M.graph.bottom M.graph.top)
    {b : SpineCut M} {up : Bool} (hb : cutFace M b = some up) :
    ∃ z₀ ∈ tubeMid (cutFace M b), IsStraightOver (F.cut b)
      (tubeHeights (cutFace M b) ∩ beyond up z₀) (some (M.graph.diagram.colouring.ribbon b.1.1))
      (innerFigure D.figure) := by
  obtain ⟨d, hd, -, -, -, h1, h2, h3⟩ := D.exists_collar
  obtain ⟨d', hd', -, -, -, h1', h2', -⟩ := M.graph.diagram.exists_collar
  obtain ⟨z₀, hz₀, hhigh⟩ := F.exists_height_lt hb (lt_min hd hd')
  refine ⟨z₀, hz₀, ?_, ?_⟩
  · rintro z ⟨p, hp, hz⟩
    have hpb : p ∈ cutBox M b := ⟨hp.1, (cutInterval_eq b).symm ▸ hp.2.1⟩
    have hh : 1 - min d d' < z.1.2.2 := hz ▸ hhigh p hp
    have hl : 1 - d ≤ z.1.2.2 := by linarith [min_le_left d d']
    have hl' : 1 - d' ≤ z.1.2.2 := by linarith [min_le_right d d']
    obtain ⟨-, hsub, -, -, hmaps, -⟩ := F.cut_chart b
    have hc : z.1 ∈ openCube := hz ▸ (hmaps (hsub hpb)).2
    have key : z ∈ (innerFigure D.figure).1 ↔
        z ∈ shape M.graph.diagram M.graph.diagram.colouring.ribbon :=
      ⟨fun h => ⟨hc, h2' z (h1 z h.1 hl) hl'⟩, fun h => ⟨h2 z (h1' z h.2 hl') hl, hc⟩⟩
    exact key.trans (F.mem_shape_iff _ b (fun t ht => (cutInterval_eq b).symm ▸ ht.1)
      ⟨p, hp, hz⟩)
  · rintro w hw q ⟨p, hp, e⟩
    have hh := hhigh p hp
    rw [e] at hh
    linarith [(h3 w hw q).2, min_le_left d d']

end SkeinStructure.GraphBasis

end
