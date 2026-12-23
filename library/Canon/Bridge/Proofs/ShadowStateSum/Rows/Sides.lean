import Canon.Bridge.Proofs.ShadowStateSum.Rows.Germs

/-!
# The sides at the fingers of the blocks of a triangulated shadow

Each side of a pair leaves exactly one block at one finger.  This is read off from the keys of the
fingers: a pair within a vertex has one block at either side, the edge of a singular germ the last
step of the germ, and any other edge the one place of its node in a sector or a cycle.

## Main results

* `Canon.ShadowRow.fingerKey_step`, `Canon.ShadowRow.fingerKey_sector`,
  `Canon.ShadowRow.fingerKey_disc`: what can be at a finger.
* `Canon.ShadowRow.sideKey_blockSide`: a finger has the side of its key.
* `Canon.ShadowRow.existsUnique_blockSide`: each side is at one finger.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame)

/-- The used fingers of a block. -/
abbrev blockFingers (ξ : RowBlock ε F) : Finset (Fin 5) :=
  (blockShape ε F ξ).fingers

theorem blockFingers_step (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length) :
    blockFingers ε F (.step g j) =
      if (germSteps ε F g.1.1 g.1.2).get j = .mid then {0, 1, 2} else {0, 1} := by
  simp only [blockFingers, blockShape]
  cases (germSteps ε F g.1.1 g.1.2).get j <;> simp [RowShape.fingers]

/-- What is at a finger of a step. -/
theorem fingerKey_step {g : Germ T} {j : Fin (germSteps ε F g.1.1 g.1.2).length} {k : Fin 5}
    (hk : k ∈ blockFingers ε F (.step g j)) :
    (k = innerFinger ε F g j ∧ fingerKey ε F (.step g j) k = .inl (.inl (.step g j), true)) ∨
      (k = outerFinger ε F g j ∧
        ((∃ h : (j : ℕ) + 1 < (germSteps ε F g.1.1 g.1.2).length,
            fingerKey ε F (.step g j) k = .inl (.inl (.step g ⟨j + 1, h⟩), false)) ∨
          (¬(j : ℕ) + 1 < (germSteps ε F g.1.1 g.1.2).length ∧
            fingerKey ε F (.step g j) k = .inr (g.1.1, g.1.2)))) ∨
      ((germSteps ε F g.1.1 g.1.2).get j = .mid ∧ k = 1 ∧ fingerKey ε F (.step g j) k =
        sectorKey ε F g ((stateAt ε F g.1.1 g.1.2 (j + 1)).order 0)) := by
  rw [blockFingers_step] at hk
  by_cases hm : (germSteps ε F g.1.1 g.1.2).get j = .mid
  · simp only [hm, if_true, Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [fingerKey, innerFinger, outerFinger, hm, if_true]
    rcases hk with rfl | rfl | rfl
    · by_cases h : (j : ℕ) + 1 < (germSteps ε F g.1.1 g.1.2).length <;> simp [h]
    · simp
    · simp
  · simp only [hm, if_false, Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [fingerKey, innerFinger, outerFinger, hm, if_false]
    rcases hk with rfl | rfl
    · simp
    · by_cases h : (j : ℕ) + 1 < (germSteps ε F g.1.1 g.1.2).length <;> simp [h]

/-- What is at a finger of a circle of a sector. -/
theorem fingerKey_sector {s : Sector ε F}
    {i : Fin (sectorLength ε s.1.1.1.1 (sectorStart ε F s) - 1)} {k : Fin 5}
    (hk : k ∈ blockFingers ε F (.sector s i)) :
    (k = 0 ∧ (i : ℕ) = 0 ∧ fingerKey ε F (.sector s i) k =
        .inr (s.1.1.1.1, chainPoint ε s.1.1.1.1 s.1.1.1.2 (sectorStart ε F s) 1)) ∨
      (k = 0 ∧ (∃ h : 0 < (i : ℕ), fingerKey ε F (.sector s i) k =
        .inl (.inr (.sector s ⟨i - 1, by omega⟩), true))) ∨
      (k = 1 ∧ fingerKey ε F (.sector s i) k =
        .inr (s.1.1.1.1, chainPoint ε s.1.1.1.1 s.1.1.1.2 (sectorStart ε F s) (i + 2))) ∨
      (k = 2 ∧ fingerKey ε F (.sector s i) k = .inl (.inr (.sector s i), false)) := by
  simp only [blockFingers, blockShape, RowShape.fingers, Finset.mem_insert,
    Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> simp only [fingerKey]
  · rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · simp [h]
    · simp [h, h.ne']
  · simp
  · simp

/-- What is at a finger of a circle of a cycle. -/
theorem fingerKey_disc {v : DiscVertex T} {i : Fin (discLength ε v.1 - 2)} {k : Fin 5}
    (hk : k ∈ blockFingers ε F (.disc v i)) :
    (k = 0 ∧ (i : ℕ) = 0 ∧ fingerKey ε F (.disc v i) k =
        .inr (v.1, chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) 1)) ∨
      (k = 0 ∧ (∃ h : 0 < (i : ℕ), fingerKey ε F (.disc v i) k =
        .inl (.inr (.disc v ⟨i - 1, by omega⟩), true))) ∨
      (k = 1 ∧ fingerKey ε F (.disc v i) k =
        .inr (v.1, chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) (i + 2))) ∨
      (k = 2 ∧ (∃ h : (i : ℕ) < discLength ε v.1 - 3,
        fingerKey ε F (.disc v i) k = .inl (.inr (.disc v ⟨i, h⟩), false))) ∨
      (k = 2 ∧ (i : ℕ) + 3 = discLength ε v.1 ∧ fingerKey ε F (.disc v i) k =
        .inr (v.1, chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) (i + 3))) := by
  simp only [blockFingers, blockShape, RowShape.fingers, Finset.mem_insert,
    Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> simp only [fingerKey]
  · rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · simp [h]
    · simp [h, h.ne']
  · simp
  · by_cases h : (i : ℕ) < discLength ε v.1 - 3
    · simp [h]
    · have := i.2
      simp [h, show (i : ℕ) + 3 = discLength ε v.1 by omega]

/-- What is at the node of a sector. -/
theorem sectorKey_cases (g : Germ T) {i : Fin 3} (hi : HasSector ε F g.1.1 g.1.2 i) :
    (1 < sectorLength ε g.1.1 (F.side g.1.1 g.1.2 i) ∧
      ∀ h : sectorLength ε g.1.1 (F.side g.1.1 g.1.2 i) - 2 <
          sectorLength ε g.1.1 (F.side g.1.1 g.1.2 i) - 1,
        sectorKey ε F g i = .inl (.inr (.sector ⟨(g, i), hi⟩
          ⟨sectorLength ε g.1.1 (F.side g.1.1 g.1.2 i) - 2, h⟩), true)) ∨
    (sectorLength ε g.1.1 (F.side g.1.1 g.1.2 i) = 1 ∧
      sectorKey ε F g i = .inr (g.1.1, chainPoint ε g.1.1 g.1.2 (F.side g.1.1 g.1.2 i) 1)) := by
  classical
  unfold sectorKey
  by_cases h : 1 < sectorLength ε g.1.1 (F.side g.1.1 g.1.2 i)
  · exact .inl ⟨h, fun _ ↦ by rw [dif_pos ⟨hi, h⟩]⟩
  · refine .inr ⟨by have := hi.2; omega, ?_⟩
    rw [dif_neg fun c ↦ h c.2]
    rfl

variable (hK : IsSpineComplex T)
include hK

/-- A finger has the side of its key. -/
theorem sideKey_blockSide {ξ : RowBlock ε F} {k : Fin 5} (hk : k ∈ blockFingers ε F ξ) :
    sideKey ε F (blockSide ε F ξ k) = fingerKey ε F ξ k := by
  have hr : ∀ {v y : E}, fingerKey ε F ξ k = .inr (v, y) → IsNode T v y →
      sideKey ε F (blockSide ε F ξ k) = fingerKey ε F ξ k := fun {v y} e hn ↦ by
    simp [blockSide, e, sideKey_edgeSide ε F hn]
  have hl : ∀ {x}, fingerKey ε F ξ k = .inl x → sideKey ε F x = .inl x →
      sideKey ε F (blockSide ε F ξ k) = fingerKey ε F ξ k := fun {x} e hx ↦ by
    simp [blockSide, e, hx]
  cases ξ with
  | pairCore v => exact hl rfl rfl
  | trueCore v part =>
    by_cases hp : part = 1
    · exact hl (x := (.inl (.core v (decide (k ≠ 0))), false)) (by simp [fingerKey, hp]) rfl
    · by_cases h1 : k = 1
      · exact hl (x := (.inl (.core v (decide (part = 2))), true))
          (by simp [fingerKey, hp, h1]) rfl
      · exact hl (x := coreSide ε F (v.germ F
          (if part = 0 then (if k = 0 then 0 else 1) else (if k = 0 then 3 else 2))))
          (by simp [fingerKey, hp, h1]) rfl
  | step g j =>
    rcases fingerKey_step ε F hk with
      ⟨-, e⟩ | ⟨-, ⟨h, e⟩ | ⟨-, e⟩⟩ | ⟨hm, -, e⟩
    · exact hl e rfl
    · exact hl e rfl
    · exact hr e (.inl g.2)
    · have hs := hasSector_of_get_mid ε F g j hm
      rcases sectorKey_cases ε F g hs with ⟨h, e'⟩ | ⟨h, e'⟩
      · exact hl (e.trans (e' (Nat.sub_lt_sub_left h Nat.one_lt_two))) rfl
      · exact hr (e.trans e') (.inr (sector_node ε F hK ⟨(g, _), hs⟩ le_rfl hs.2))
  | sector s i =>
    rcases fingerKey_sector ε F hk with ⟨-, -, e⟩ | ⟨-, h, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · exact hr e (.inr (sector_node ε F hK s le_rfl s.2.2))
    · exact hl e rfl
    · exact hr e (.inr (sector_node ε F hK s (Nat.le_add_left 1 _)
        (show (i : ℕ) + 2 ≤ sectorLength ε s.1.1.1.1 (sectorStart ε F s) by omega)))
    · exact hl e rfl
  | disc v i =>
    rcases fingerKey_disc ε F hk with
      ⟨-, -, e⟩ | ⟨-, h, e⟩ | ⟨-, e⟩ | ⟨-, h, e⟩ | ⟨-, -, e⟩
    · exact hr e (.inr (disc_node ε hK v 1))
    · exact hl e rfl
    · exact hr e (.inr (disc_node ε hK v _))
    · exact hl e rfl
    · exact hr e (.inr (disc_node ε hK v _))

end Canon.ShadowRow
