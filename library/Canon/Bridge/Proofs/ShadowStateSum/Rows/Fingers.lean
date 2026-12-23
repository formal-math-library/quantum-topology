import Canon.Bridge.Proofs.ShadowStateSum.Rows.Strands

/-!
# The bundles at the fingers of the blocks

At each used finger the used slots are those of the shape, and the strands on them are the legs of
a germ at the core or between two steps, or the two triangles at a node or after a merging.

## Main definitions

* `Canon.ShadowRow.HasBundle`: a finger has given slots and strands.

## Main results

* `Canon.ShadowRow.hasBundle_core`, `Canon.ShadowRow.hasBundle_inner`,
  `Canon.ShadowRow.hasBundle_outer`, `Canon.ShadowRow.hasBundle_sectorNode`,
  `Canon.ShadowRow.hasBundle_sector`, `Canon.ShadowRow.hasBundle_disc`: the bundles.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]

/-- A side has the used slots `S` and the strands `f`. -/
def HasBundle (x : RowJoint ε F × Bool) (S : Finset (Fin 4)) (f : Fin 4 → Triangle T × Bool) :
    Prop :=
  (∀ m, IsSideSlot ε F x m ↔ m ∈ S) ∧ sideStrand ε F x = f

/-- The bundle at a germ of a core. -/
theorem hasBundle_core (g : Germ T) :
    HasBundle ε F (coreSide ε F g) (threeSlots (!rightAtCore F g.1.1 g.1.2))
      (spreadThree (!rightAtCore F g.1.1 g.1.2) fun k ↦ flipStrand (coreLeg ε F g k.rev)) := by
  have hflag : innerFlag F g 0 = rightAtCore F g.1.1 g.1.2 := by simp [innerFlag]
  refine ⟨fun m ↦ ?_, funext fun m ↦ ?_⟩
  · simp only [IsSideSlot, coreSide, pairSlot, Bool.false_eq_true, if_false, jointSlots, hflag]
    exact mem_threeSlots_rev _ m
  · rw [coreSide, sideStrand_false, jointStrand, flipStrand_spreadThree]
    simp only [hflag, coreLeg]

/-- The bundle at the finger of a step towards the core. -/
theorem hasBundle_inner (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length) :
    HasBundle ε F (blockSide ε F (.step g j) (innerFinger ε F g j)) (threeSlots (innerFlag F g j))
      (spreadThree (innerFlag F g j) (legStrand ε F g (stateAt ε F g.1.1 g.1.2 j))) := by
  have h : blockSide ε F (.step g j) (innerFinger ε F g j) = (.inl (.step g j), true) := by
    by_cases hm : (germSteps ε F g.1.1 g.1.2).get j = .mid <;>
      simp [-List.get_eq_getElem, blockSide, fingerKey, innerFinger, hm,
        show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide]
  rw [h]
  exact ⟨fun m ↦ Iff.rfl, rfl⟩

/-- The bundle at the finger of a step towards the edge. -/
theorem hasBundle_outer (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length) :
    HasBundle ε F (blockSide ε F (.step g j) (outerFinger ε F g j))
      (threeSlots (outerFlag ε F g j))
      (spreadThree (outerFlag ε F g j) fun k ↦
        flipStrand (legStrand ε F g (stateAt ε F g.1.1 g.1.2 (j + 1)) k.rev)) := by
  classical
  by_cases h : (j : ℕ) + 1 < (germSteps ε F g.1.1 g.1.2).length
  · have hs : blockSide ε F (.step g j) (outerFinger ε F g j) =
        (.inl (.step g ⟨j + 1, h⟩), false) := by
      by_cases hm : (germSteps ε F g.1.1 g.1.2).get j = .mid <;>
        simp [-List.get_eq_getElem, blockSide, fingerKey, outerFinger, hm, h]
    have hi : innerFlag F g ((j : ℕ) + 1) = false := by simp [innerFlag]
    have ho : outerFlag ε F g j = true := decide_eq_true (.inl h)
    rw [hs, ho]
    refine ⟨fun m ↦ ?_, funext fun m ↦ ?_⟩
    · simp only [IsSideSlot, pairSlot, Bool.false_eq_true, if_false, jointSlots, hi]
      exact mem_threeSlots_rev _ m
    · rw [sideStrand_false, jointStrand, flipStrand_spreadThree]
      simp only [hi, Bool.not_false]
  · have hl : (j : ℕ) + 1 = (germSteps ε F g.1.1 g.1.2).length := by omega
    have hs : blockSide ε F (.step g j) (outerFinger ε F g j) =
        edgeSide ε F g.1.1 g.1.2 (someSide ε F (.step g j)) := by
      rw [(outerFinger_last ε F g j h).1, blockSide, (outerFinger_last ε F g j h).2.2, Sum.elim_inr]
    have ho : outerFlag ε F g j = decide (F.isFirst g.1.1 g.1.2) := by
      simp only [outerFlag, h, false_or]
    have hstate : stateAt ε F g.1.1 g.1.2 (j + 1) =
        ⟨edgeOrder F g.1.1 g.1.2, fun _ ↦ false⟩ := by
      rw [stateAt, hl, stateFrom_length]
    rw [hs, ho, hstate]
    exact sideStrand_edgeSide_singular ε F g _

variable (hK : IsSpineComplex T)
include hK

/-- The bundle of two of a sector where it goes in. -/
theorem hasBundle_sectorNode (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length)
    (hm : (germSteps ε F g.1.1 g.1.2).get j = .mid) {i : Fin 3}
    (hi : (stateAt ε F g.1.1 g.1.2 (j + 1)).order 0 = i) :
    HasBundle ε F (blockSide ε F (.step g j) 1) {1, 2}
      (doubleStrand (chainTriangle ε g.1.1 g.1.2 (F.side g.1.1 g.1.2 i) 0)
        (chainTriangle ε g.1.1 g.1.2 (F.side g.1.1 g.1.2 i)
          (sectorLength ε g.1.1 (F.side g.1.1 g.1.2 i)))) := by
  have hs : HasSector ε F g.1.1 g.1.2 i := hi ▸ hasSector_of_get_mid ε F g j hm
  have hkey : fingerKey ε F (.step g j) 1 = sectorKey ε F g i := by
    simp [-List.get_eq_getElem, fingerKey, hm, hi]
  rw [blockSide, hkey]
  rcases sectorKey_cases ε F g hs with ⟨h, e⟩ | ⟨h, e⟩
  · rw [e (Nat.sub_lt_sub_left h Nat.one_lt_two), Sum.elim_inl, id]
    refine ⟨fun m ↦ Iff.rfl, funext fun m ↦ ?_⟩
    rw [sideStrand_true, jointStrand]
    dsimp only [sectorStart]
    rw [Nat.sub_add_cancel h]
  · rw [e, Sum.elim_inr, h]
    exact sideStrand_node ε F hK ((chainPoint_spec ε hK g.2 hs.1 hs.2).2 le_rfl)
      (chainPoint_spec ε hK g.2 hs.1 (Nat.zero_le _)).1 _

/-- The bundles at the fingers of a circle of a sector. -/
theorem hasBundle_sector (s : Sector ε F)
    (i : Fin (sectorLength ε s.1.1.1.1 (sectorStart ε F s) - 1)) :
    let Δ := chainTriangle (T := T) ε s.1.1.1.1 s.1.1.1.2 (sectorStart ε F s)
    HasBundle ε F (blockSide ε F (.sector s i) 0) {1, 2} (doubleStrand (Δ 0) (Δ (i + 1))) ∧
      HasBundle ε F (blockSide ε F (.sector s i) 1) {1, 2}
        (doubleStrand (Δ (i + 1)) (Δ (i + 2))) ∧
      HasBundle ε F (blockSide ε F (.sector s i) 2) {1, 2} (doubleStrand (Δ (i + 2)) (Δ 0)) := by
  intro Δ
  have hspec : ∀ {n}, n ≤ sectorLength ε s.1.1.1.1 (sectorStart ε F s) → _ ∧ _ := fun {n} h ↦
    chainPoint_spec ε hK s.1.1.2 s.2.1 (k := n) h
  have h2 : (i : ℕ) + 2 ≤ sectorLength ε s.1.1.1.1 (sectorStart ε F s) := by omega
  refine ⟨?_, ?_, ?_⟩
  · rcases fingerKey_sector ε F (s := s) (i := i) (k := 0)
      (by simp [blockFingers, blockShape, RowShape.fingers]) with
      ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [blockSide, e, Sum.elim_inr, h]
      exact sideStrand_node ε F hK ((hspec (show 0 + 1 ≤ _ by omega)).2 le_rfl)
        (hspec (Nat.zero_le _)).1 _
    · rw [blockSide, e, Sum.elim_inl, id]
      refine ⟨fun m ↦ Iff.rfl, funext fun m ↦ ?_⟩
      rw [sideStrand_true, jointStrand]
      simp only [Δ, show (i : ℕ) - 1 + 2 = i + 1 by omega]
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rw [blockSide, show fingerKey ε F (.sector s i) 1 = .inr (s.1.1.1.1,
      chainPoint ε s.1.1.1.1 s.1.1.1.2 (sectorStart ε F s) (i + 2)) by simp [fingerKey],
      Sum.elim_inr]
    exact sideStrand_node ε F hK ((hspec h2).2 (by omega)) (hspec (by omega)).1 _
  · rw [blockSide, show fingerKey ε F (.sector s i) 2 = .inl (.inr (.sector s i), false) by
      simp [fingerKey, show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide],
      Sum.elim_inl, id]
    refine ⟨fun m ↦ mem_doubleSlots_rev m, funext fun m ↦ ?_⟩
    rw [sideStrand_false, jointStrand]
    exact flipStrand_doubleStrand _ _ m

/-- The bundles at the fingers of a circle of a cycle. -/
theorem hasBundle_disc (v : DiscVertex T) (i : Fin (discLength ε v.1 - 2)) :
    let Δ := chainTriangle (T := T) ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1))
    HasBundle ε F (blockSide ε F (.disc v i) 0) {1, 2} (doubleStrand (Δ 0) (Δ (i + 1))) ∧
      HasBundle ε F (blockSide ε F (.disc v i) 1) {1, 2}
        (doubleStrand (Δ (i + 1)) (Δ (i + 2))) ∧
      HasBundle ε F (blockSide ε F (.disc v i) 2) {1, 2} (doubleStrand (Δ (i + 2)) (Δ 0)) := by
  intro Δ
  have hnode : ∀ n, ε.toFun ![v.1,
      chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) n,
      chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) (n + 1)] = 1 :=
    fun n ↦ by
      simp only [chainPoint_disc, Function.iterate_succ_apply']
      exact toFun_nextPoint ε hK (isRegularEdge_iterate_discStart ε hK v.2.1 v.2.2 n)
  refine ⟨?_, ?_, ?_⟩
  · rcases fingerKey_disc ε F (v := v) (i := i) (k := 0)
      (by simp [blockFingers, blockShape, RowShape.fingers]) with
      ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [blockSide, e, Sum.elim_inr, h]
      exact sideStrand_node ε F hK (disc_node ε hK v _) (hnode 0) _
    · rw [blockSide, e, Sum.elim_inl, id]
      refine ⟨fun m ↦ Iff.rfl, funext fun m ↦ ?_⟩
      rw [sideStrand_true, jointStrand]
      simp only [Δ, show (i : ℕ) - 1 + 2 = i + 1 by omega]
    all_goals exact absurd h (by decide)
  · rw [blockSide, show fingerKey ε F (.disc v i) 1 = .inr (v.1,
      chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) (i + 2)) by
        simp [fingerKey], Sum.elim_inr]
    exact sideStrand_node ε F hK (disc_node ε hK v _) (hnode _) _
  · rcases fingerKey_disc ε F (v := v) (i := i) (k := 2)
      (by simp [blockFingers, blockShape, RowShape.fingers]) with
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rw [blockSide, e, Sum.elim_inl, id]
      refine ⟨fun m ↦ mem_doubleSlots_rev m, funext fun m ↦ ?_⟩
      rw [sideStrand_false, jointStrand]
      exact flipStrand_doubleStrand _ _ m
    · rw [blockSide, e, Sum.elim_inr]
      have hwrap : Δ ((i : ℕ) + 3) = Δ 0 := by
        simp only [Δ, chainTriangle, chainPoint_disc, h]
        rw [Function.iterate_succ_apply', isPeriodicPt_discStart (v := v.1) ε]
        simp
      have := sideStrand_node ε F hK (disc_node ε hK v ((i : ℕ) + 2 + 1)) (hnode _)
        (someSide ε F (.disc v i))
      exact ⟨this.1, this.2.trans (by rw [← hwrap])⟩

end Canon.ShadowRow
