import Canon.Bridge.Proofs.ShadowStateSum.Rows.Components
import Canon.Bridge.Proofs.ShadowStateSum.Traced.ShiftMeets

/-!
# The data of the row of a triangulated shadow

The blocks and pairs of sides of a triangulated shadow, its strands and directions make the data
of a row whose components are the triangles, for any change of their framings.

## Main definitions

* `Canon.ShadowRow.rowData`: the data.

## Main results

* `Canon.ShadowRow.usedArcs_rowData`: the used arcs are the first of each pattern.
* `Canon.ShadowRow.arcLabel_rowData`: the component of a used arc is its triangle.
* `Canon.ShadowRow.hasOneMovingEnd_rowData`: they have one moving end.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines
open Geometry.SimplicialComplex.ShadowPicture

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]
  (hK : IsSpineComplex T)

include hK in
/-- A used arc has used ends, each pointing as the arc runs there. -/
theorem pairDir_arcEnd (ξ : RowBlock ε F) (j : Fin 10) (e : Bool)
    (h : IsUsedEnd ε F ξ ((blockPattern ε F ξ).endAt j e)) :
    (∀ e', IsUsedEnd ε F ξ ((blockPattern ε F ξ).endAt j e')) ∧
      pairDir (fun c m ↦ (jointStrand ε F c m).2)
        (blockSide ε F ξ ((blockPattern ε F ξ).endAt j e).1)
        ((blockPattern ε F ξ).endAt j e).2 = e := by
  have hj := (isUsedEnd_arcEnd ε F hK ξ j _).1 h
  refine ⟨fun e' ↦ (isUsedEnd_arcEnd ε F hK ξ j _).2 hj, ?_⟩
  have key := congrArg Prod.snd (sideStrand_endAt ε F hK ξ hj (xor e (arcStrand ε F ξ j).2))
  refine key.trans ?_
  generalize arcStrand ε F ξ j = p
  obtain ⟨Δ, b⟩ := p
  cases e <;> cases b <;> rfl

include hK in
/-- A triangle has a strand in the row. -/
theorem exists_jointStrand (Δ : Triangle T) :
    ∃ a : RowJoint ε F × Fin 4, a.2 ∈ jointSlots ε F a.1 ∧ (jointStrand ε F a.1 a.2).1 = Δ := by
  classical
  obtain ⟨t, htf, htc⟩ := Δ
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 htc
  have h : T.IsOrderedFace ![x, y, z] := isOrderedFace_triple.2 ⟨hxy, hxz, hyz, htf⟩
  obtain ⟨d⟩ : Nonempty (RowJoint ε F × Bool) := by
    by_cases hs : T.IsSingularEdge x y
    · exact ⟨coreSide ε F ⟨(x, y), hs⟩⟩
    · have hr := isRegularEdge_of_isOrderedFace h hs
      rcases trichotomous_of WellOrderingRel x y with hl | rfl | hl
      · exact ⟨(.inr (.edge ⟨(x, y), hr, hl⟩), true)⟩
      · exact absurd rfl hxy
      · exact ⟨(.inr (.edge ⟨(y, x), hr.swap, hl⟩), true)⟩
  obtain ⟨m, ⟨hm, hl⟩, -⟩ := existsUnique_edgeSlot ε F hK h d
  exact ⟨pairSlot (edgeSide ε F x y d) m, hm, hl.trans (Subtype.ext (val_toTriangle h))⟩

/-- **The data of the row** of a triangulated shadow, the framing of each triangle changed by `n`
from the blackboard one. -/
def rowData (n : Triangle T → ℤ) : RowData (RowBlock ε F) (RowJoint ε F) (Triangle T) where
  pattern := blockPattern ε F
  fingers := blockFingers ε F
  side := blockSide ε F
  slots := jointSlots ε F
  dir c m := (jointStrand ε F c m).2
  label a := (jointStrand ε F a.1 a.2).1
  framing := n
  existsUnique_side := existsUnique_blockSide ε F hK
  side_fst_ne := blockSide_fst_ne ε F hK
  used_other ξ j e h h' := (pairDir_arcEnd ε F hK ξ j e ⟨h, h'⟩).1 _
  pairDir_endAt ξ j e h h' := (pairDir_arcEnd ε F hK ξ j e ⟨h, h'⟩).2
  label_joined a b h := label_eq_of_joined ε F hK (.rel a b h)
  exists_label := exists_jointStrand ε F hK
  eqvGen_of_label_eq _ _ ha hb h := eqvGen_of_label ε F hK ha hb h

variable (n : Triangle T → ℤ)

theorem slots_rowData_inr (c : TwoJoint ε F) :
    (rowData ε F hK n).slots (.inr c) = {1, 2} :=
  rfl

theorem dir_rowData_inr (c : TwoJoint ε F) :
    (rowData ε F hK n).dir (.inr c) 2 = !(rowData ε F hK n).dir (.inr c) 1 := by
  cases c <;> rfl

theorem slots_rowData_nonempty (c : RowJoint ε F) : ((rowData ε F hK n).slots c).Nonempty := by
  have h : ∀ a, (threeSlots a).Nonempty := by decide
  obtain (_ | _ | _) | _ := c
  exacts [h _, h _, Finset.univ_nonempty, Finset.insert_nonempty _ _]

/-- The used arcs are the first of each pattern. -/
theorem usedArcs_rowData (ξ : RowBlock ε F) :
    (rowData ε F hK n).usedArcs ξ =
      Finset.univ.filter fun j : Fin 10 ↦ (j : ℕ) < (blockShape ε F ξ).arcCount := by
  ext j
  simp only [RowData.usedArcs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact isUsedEnd_arcEnd ε F hK ξ j _

/-- The component of a used arc is its triangle. -/
theorem arcLabel_rowData (ξ : RowBlock ε F) {j : Fin 10}
    (hj : (j : ℕ) < (blockShape ε F ξ).arcCount) :
    (rowData ε F hK n).arcLabel ξ j = (arcStrand ε F ξ j).1 := by
  refine (congrArg Prod.fst
    (sideStrand_endAt ε F hK ξ hj (xor false (arcStrand ε F ξ j).2))).trans ?_
  cases (xor false (arcStrand ε F ξ j).2) <;> rfl

/-- **The used arcs of each block have one moving end.** -/
theorem hasOneMovingEnd_rowData (ξ : RowBlock ε F) :
    HasOneMovingEnd ((rowData ε F hK n).pattern ξ) ↑((rowData ε F hK n).usedArcs ξ) := by
  have key : ∀ (s : RowShape) (b : Fin 10 → Bool), HasOneMovingEnd (s.pattern.turn b)
      {j : Fin 10 | (j : ℕ) < s.arcCount} := by
    rintro (⟨a, c⟩ | ⟨h, a, c⟩ | _ | _ | _ | _) b
    · exact hasOneMovingEnd_of_isPlanarOn ((isPlanarOn_thetaPattern a c).turn b)
    · exact hasOneMovingEnd_cross fun _ hj ↦ hj
    · exact hasOneMovingEnd_of_isPlanarOn (isPlanarOn_thetaMidPattern.turn b)
    · exact hasOneMovingEnd_of_isPlanarOn (isPlanarOn_circlePattern.turn b)
    · exact hasOneMovingEnd_of_isPlanarOn (isPlanarOn_barPattern.turn b)
    · exact hasOneMovingEnd_shift fun _ hj ↦ hj
  rw [usedArcs_rowData, Finset.coe_filter_univ]
  exact key _ _

end Canon.ShadowRow
