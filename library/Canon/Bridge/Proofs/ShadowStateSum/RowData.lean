import Canon.Bridge.Proofs.ShadowStateSum.RowWord
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.BlockPattern

/-!
# The data of a row of a shadow

The picture of the boundary of a thickened shadow in one row is fixed by finite data: blocks with
their patterns and the fingers they use, pairs of sides with the strands used on them, their
directions and the component of each, and the change of the framing of each component from the
blackboard one. An end of an arc points up exactly if the arc leaves there.

## Main definitions

* `Canon.ShadowRow.pairDir`, `Canon.ShadowRow.pairSlot`: the direction and the place on its pair
  of a strand at a side.
* `Canon.ShadowRow.RowData`: the data.
* `Canon.ShadowRow.RowData.ends`, `Canon.ShadowRow.RowData.blockSides`: the bundles and the sides
  of the blocks of the used row.

## Main results

* `Canon.ShadowRow.RowData.sideEnds_eq`: the bundle at a side, strand by strand.
* `Canon.ShadowRow.RowData.blockRow_perm_capRow`: each side leaves one block.
-/

noncomputable section

namespace Canon.ShadowRow

open SlicedTangle
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

variable {σ : Type}

/-- The place on its pair of a strand at a side: the strands of the second side are counted from
the right. -/
def pairSlot (x : σ × Bool) (m : Fin 4) : σ × Fin 4 := (x.1, if x.2 then m else m.rev)

/-- The direction of a strand at a side, for directions given on each pair: against that of the
mirrored strand on the second side. -/
def pairDir (dir : σ → Fin 4 → Bool) (x : σ × Bool) (m : Fin 4) : Bool :=
  if x.2 then dir x.1 m else !dir x.1 m.rev

variable {ν τ : Type}

/-- An arc of a block joins two used strands of the pairs. -/
def SlotsJoined (pattern : ν → BlockPattern) (fingers : ν → Finset (Fin 5))
    (side : ν → Fin 5 → σ × Bool) (slots : σ → Finset (Fin 4)) (a b : σ × Fin 4) : Prop :=
  ∃ ξ j, (∀ e, ((pattern ξ).endAt j e).1 ∈ fingers ξ ∧
      (pairSlot (side ξ ((pattern ξ).endAt j e).1) ((pattern ξ).endAt j e).2).2 ∈
        slots (side ξ ((pattern ξ).endAt j e).1).1) ∧
    pairSlot (side ξ ((pattern ξ).endAt j false).1) ((pattern ξ).endAt j false).2 = a ∧
    pairSlot (side ξ ((pattern ξ).endAt j true).1) ((pattern ξ).endAt j true).2 = b

/-- The data of the used part of a row: blocks `ν`, pairs of sides `σ` and components `τ`. -/
structure RowData (ν σ τ : Type) where
  /-- The pattern of a block. -/
  pattern : ν → BlockPattern
  /-- The used fingers of a block. -/
  fingers : ν → Finset (Fin 5)
  /-- The side at a finger. -/
  side : ν → Fin 5 → σ × Bool
  /-- The used strands of a pair, counted on its first side. -/
  slots : σ → Finset (Fin 4)
  /-- Whether a strand points up on the first side of a pair. -/
  dir : σ → Fin 4 → Bool
  /-- The component of a strand of a pair. -/
  label : σ × Fin 4 → τ
  /-- The change of the framing of a component from the blackboard framing. -/
  framing : τ → ℤ
  existsUnique_side : ∀ x, ∃! p : ν × Fin 5, p.2 ∈ fingers p.1 ∧ side p.1 p.2 = x
  side_fst_ne : ∀ ξ, ∀ k ∈ fingers ξ, ∀ l ∈ fingers ξ, k ≠ l → (side ξ k).1 ≠ (side ξ l).1
  used_other : ∀ ξ j e, ((pattern ξ).endAt j e).1 ∈ fingers ξ →
    (pairSlot (side ξ ((pattern ξ).endAt j e).1) ((pattern ξ).endAt j e).2).2 ∈
      slots (side ξ ((pattern ξ).endAt j e).1).1 →
    ((pattern ξ).endAt j (!e)).1 ∈ fingers ξ ∧
      (pairSlot (side ξ ((pattern ξ).endAt j (!e)).1) ((pattern ξ).endAt j (!e)).2).2 ∈
        slots (side ξ ((pattern ξ).endAt j (!e)).1).1
  pairDir_endAt : ∀ ξ j e, ((pattern ξ).endAt j e).1 ∈ fingers ξ →
    (pairSlot (side ξ ((pattern ξ).endAt j e).1) ((pattern ξ).endAt j e).2).2 ∈
      slots (side ξ ((pattern ξ).endAt j e).1).1 →
    pairDir dir (side ξ ((pattern ξ).endAt j e).1) ((pattern ξ).endAt j e).2 = e
  label_joined : ∀ a b, SlotsJoined pattern fingers side slots a b → label a = label b
  exists_label : ∀ Δ, ∃ a : σ × Fin 4, a.2 ∈ slots a.1 ∧ label a = Δ
  eqvGen_of_label_eq : ∀ a b : σ × Fin 4, a.2 ∈ slots a.1 → b.2 ∈ slots b.1 →
    label a = label b → Relation.EqvGen (SlotsJoined pattern fingers side slots) a b

namespace RowData

variable (R : RowData ν σ τ)

/-- The finger and strand `p` of a block are used. -/
def IsUsedAt (ξ : ν) (p : Fin 5 × Fin 4) : Prop :=
  p.1 ∈ R.fingers ξ ∧ (pairSlot (R.side ξ p.1) p.2).2 ∈ R.slots (R.side ξ p.1).1

instance (ξ : ν) (p : Fin 5 × Fin 4) : Decidable (R.IsUsedAt ξ p) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The used arcs of a block. -/
def usedArcs (ξ : ν) : Finset (Fin 10) :=
  Finset.univ.filter fun j => R.IsUsedAt ξ ((R.pattern ξ).endAt j false)

/-- The component of an arc. -/
def arcLabel (ξ : ν) (j : Fin 10) : τ :=
  R.label (pairSlot (R.side ξ ((R.pattern ξ).endAt j false).1) ((R.pattern ξ).endAt j false).2)

theorem mem_usedArcs_iff (ξ : ν) (j : Fin 10) (e : Bool) :
    j ∈ R.usedArcs ξ ↔ R.IsUsedAt ξ ((R.pattern ξ).endAt j e) := by
  cases e
  · simp [usedArcs]
  · simp only [usedArcs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => R.used_other ξ j false h.1 h.2, fun h => R.used_other ξ j true h.1 h.2⟩

/-- The component of an arc is that of each of its strands. -/
theorem label_endAt {ξ : ν} {j : Fin 10} (h : j ∈ R.usedArcs ξ) (e : Bool) :
    R.label (pairSlot (R.side ξ ((R.pattern ξ).endAt j e).1) ((R.pattern ξ).endAt j e).2) =
      R.arcLabel ξ j := by
  cases e
  · rfl
  · exact (R.label_joined _ _ ⟨ξ, j, fun e => (R.mem_usedArcs_iff ξ j e).1 h, rfl, rfl⟩).symm

/-- The bundle of the first side of a pair: its used strands from the left. -/
def ends (c : σ) : List (TangleEnd τ) :=
  ((List.finRange 4).filter (· ∈ R.slots c)).map fun m => (R.label (c, m), R.dir c m)

/-- The used strands at a side, from the left. -/
def sideSlots (x : σ × Bool) : List (Fin 4) :=
  (List.finRange 4).filter fun m => (pairSlot x m).2 ∈ R.slots x.1

/-- The bundle at a side, strand by strand. -/
theorem sideEnds_eq : ∀ x : σ × Bool, sideEnds R.ends x =
    (R.sideSlots x).map fun m => (R.label (pairSlot x m), pairDir R.dir x m)
  | (_, true) => rfl
  | (c, false) => by
    simp only [sideEnds, ends, sideSlots, pairSlot, pairDir, SlicedTangle.dualEnds,
      ← List.map_reverse, ← List.filter_reverse, List.finRange_reverse, List.filter_map,
      List.map_map]
    simp [Function.comp_def, TangleEnd.flip, Bool.false_eq_true]

/-- The sides that a block puts out, from the left. -/
def blockSides (ξ : ν) : List (σ × Bool) :=
  ((List.finRange 5).filter (· ∈ R.fingers ξ)).map (R.side ξ)

variable [Fintype ν] [Fintype σ]

/-- Each side leaves exactly one block. -/
theorem blockRow_perm_capRow : (blockRow R.blockSides).Perm (capRow σ) := by
  have he : blockRow R.blockSides = (Finset.univ.toList.flatMap fun ξ =>
      ((List.finRange 5).filter (· ∈ R.fingers ξ)).map (Prod.mk ξ)).map fun p =>
        R.side p.1 p.2 := by
    simp only [blockRow, List.map_flatMap, List.map_map]
    rfl
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun x => ?_
  · rw [he]
    refine List.Nodup.map_on (fun p hp q hq e => (R.existsUnique_side _).unique
      ⟨?_, e⟩ ⟨?_, rfl⟩) (List.nodup_flatMap.2 ⟨fun ξ _ => ?_, ?_⟩)
    · obtain ⟨ξ, -, h⟩ := List.mem_flatMap.1 hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
      simpa using hi
    · obtain ⟨ξ, -, h⟩ := List.mem_flatMap.1 hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
      simpa using hi
    · exact ((List.nodup_finRange 5).filter _).map fun i j h => (Prod.mk.inj h).2
    · refine (Finset.nodup_toList _).imp fun {a b} hab => ?_
      intro p hp hq
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
      obtain ⟨j, -, hj⟩ := List.mem_map.1 hq
      exact hab (Prod.mk.inj hj).1.symm
  · refine List.nodup_flatMap.2 ⟨fun c _ => by simp [jointSides], ?_⟩
    refine (Finset.nodup_toList _).imp fun {a b} hab => ?_
    intro p hp hq
    simp only [jointSides, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with hq | hq <;> exact hab (congrArg Prod.fst hq)
  · obtain ⟨⟨ξ, i⟩, ⟨hi, rfl⟩, -⟩ := R.existsUnique_side x
    refine iff_of_true ?_ ?_
    · rw [he]
      exact List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨ξ, by simp,
        List.mem_map.2 ⟨i, by simpa using hi, rfl⟩⟩, rfl⟩
    · exact List.mem_flatMap.2 ⟨(R.side ξ i).1, by simp, by
        generalize R.side ξ i = x
        obtain ⟨c, _ | _⟩ := x <;> simp [jointSides]⟩

end RowData

end Canon.ShadowRow
