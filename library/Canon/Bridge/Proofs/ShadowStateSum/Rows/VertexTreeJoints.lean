import Canon.Bridge.Proofs.ShadowStateSum.Rows.SideBijection

/-!
# The pairs within a vertex lead to a root

At each vertex one block is the root: the core of a vertex of valence two, the shift of a true
vertex, the first circle of a cycle.  Every other block has one finger towards the root, a finger
at a pair within the vertex whose other side is at a block of smaller rank, and every pair within a
vertex is reached in this way from one of its sides.

## Main definitions

* `Canon.ShadowRow.upFinger`: the finger towards the root.
* `Canon.ShadowRow.blockRank`: the rank, decreasing towards the root.

## Main results

* `Canon.ShadowRow.exists_lower_block`: the block across the finger towards the root.
* `Canon.ShadowRow.exists_upFinger`: each pair within a vertex is at such a finger.
* `Canon.ShadowRow.eq_of_upFinger_none`: one root at each vertex.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame)

/-- The finger of a block towards the root of its vertex, none at a root. -/
def upFinger : RowBlock ε F → Option (Fin 5)
  | .pairCore _ => none
  | .trueCore _ part => if part = 1 then none else some 1
  | .step g j => some (innerFinger ε F g j)
  | .sector _ _ => some 2
  | .disc _ i => if (i : ℕ) = 0 then none else some 0

/-- The rank of a block at its vertex: cores, then steps outwards, then circles away from their
steps; along a cycle its number. -/
def blockRank : RowBlock ε F → ℕ
  | .pairCore _ => 0
  | .trueCore _ part => if part = 1 then 0 else 1
  | .step _ j => 2 + j
  | .sector s i => 2 + (germSteps ε F s.1.1.1.1 s.1.1.1.2).length +
      (sectorLength ε s.1.1.1.1 (sectorStart ε F s) - i)
  | .disc _ i => i

/-- A used finger of a step. -/
theorem innerFinger_mem (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length) :
    innerFinger ε F g j ∈ blockFingers ε F (.step g j) := by
  rw [blockFingers_step, innerFinger]
  by_cases hm : (germSteps ε F g.1.1 g.1.2).get j = .mid <;> simp [-List.get_eq_getElem, hm]

/-- The key at the finger of a step towards the core. -/
theorem fingerKey_innerFinger (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length) :
    fingerKey ε F (.step g j) (innerFinger ε F g j) = .inl (.inl (.step g j), true) := by
  by_cases hm : (germSteps ε F g.1.1 g.1.2).get j = .mid <;>
    simp [-List.get_eq_getElem, fingerKey, innerFinger, hm, show (2 : Fin 5) ≠ 0 by decide,
      show (2 : Fin 5) ≠ 1 by decide]

variable (hK : IsSpineComplex T)
include hK

/-- Across the finger towards the root is a block of smaller rank at the same vertex. -/
theorem exists_lower_block {ξ : RowBlock ε F} {k : Fin 5} (h : upFinger ε F ξ = some k) :
    k ∈ blockFingers ε F ξ ∧ ∃ c b η l, fingerKey ε F ξ k = .inl (c, b) ∧
      l ∈ blockFingers ε F η ∧ fingerKey ε F η l = .inl (c, !b) ∧
      blockRank ε F η < blockRank ε F ξ ∧ blockVertex ε F η = blockVertex ε F ξ := by
  cases ξ with
  | pairCore v => simp [upFinger] at h
  | trueCore v part =>
    simp only [upFinger] at h
    split at h
    · simp at h
    · rename_i hp
      obtain rfl : 1 = k := Option.some_injective _ h
      refine ⟨by fin_cases part <;> simp_all [blockFingers, blockShape, RowShape.fingers],
        .inl (.core v (decide (part = 2))), true, .trueCore v 1, if part = 2 then 1 else 0,
        ?_, ?_, ?_, ?_, rfl⟩
      · simp [fingerKey, hp]
      · fin_cases part <;> simp_all [blockFingers, blockShape, RowShape.fingers]
      · fin_cases part <;> simp_all [fingerKey]
      · simp [blockRank, hp]
  | step g j =>
    obtain rfl : innerFinger ε F g j = k := Option.some_injective _ h
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have hj' : (⟨0, germSteps_length_pos ε F _ _⟩ : Fin (germSteps ε F g.1.1 g.1.2).length) = j :=
        Fin.ext hj.symm
      refine ⟨innerFinger_mem ε F g j, .inl (.step g j), true, ?_⟩
      rw [fingerKey_innerFinger]
      rcases exists_core_germ F hK g with ⟨v, i, rfl⟩ | ⟨v, p, rfl⟩
      · subst hj'
        exact ⟨.pairCore v, ![0, 1] i, rfl,
          by fin_cases i <;> simp [blockFingers, blockShape, RowShape.fingers],
          by fin_cases i <;> simp [fingerKey, coreSide], by simp [blockRank], rfl⟩
      · subst hj'
        exact ⟨(trueCorePlace ε F v p).1, (trueCorePlace ε F v p).2, rfl,
          by fin_cases p <;> simp [trueCorePlace, blockFingers, blockShape, RowShape.fingers],
          by fin_cases p <;> simp [trueCorePlace, fingerKey, coreSide],
          by simp only [trueCorePlace, blockRank]; split <;> simp, rfl⟩
    · let i : Fin (germSteps ε F g.1.1 g.1.2).length := ⟨j - 1, by omega⟩
      have hi : (i : ℕ) + 1 < (germSteps ε F g.1.1 g.1.2).length := by dsimp only [i]; omega
      have hij : (⟨i + 1, hi⟩ : Fin (germSteps ε F g.1.1 g.1.2).length) = j :=
        Fin.ext (by dsimp only [i]; omega)
      refine ⟨innerFinger_mem ε F g j, .inl (.step g j), true, .step g i, outerFinger ε F g i,
        fingerKey_innerFinger ε F g j, ?_, ?_, ?_, rfl⟩
      · rw [blockFingers_step, outerFinger]
        by_cases hm : (germSteps ε F g.1.1 g.1.2).get i = .mid <;>
          simp [-List.get_eq_getElem, hm]
      · simp only [fingerKey, outerFinger]
        by_cases hm : (germSteps ε F g.1.1 g.1.2).get i = .mid <;>
          simp [-List.get_eq_getElem, hm, hi, hij]
      · simp only [blockRank, i]
        omega
  | sector s i =>
    obtain rfl : (2 : Fin 5) = k := Option.some_injective _ h
    refine ⟨by simp [blockFingers, blockShape, RowShape.fingers], .inr (.sector s i), false, ?_⟩
    have hkey : fingerKey ε F (.sector s i) 2 = .inl (.inr (.sector s i), false) := by
      simp [fingerKey, show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide]
    by_cases hi : (i : ℕ) + 1 < sectorLength ε s.1.1.1.1 (sectorStart ε F s) - 1
    · exact ⟨.sector s ⟨i + 1, hi⟩, 0, hkey,
        by simp [blockFingers, blockShape, RowShape.fingers], by simp [fingerKey],
        by simp only [blockRank]; omega, rfl⟩
    · obtain ⟨⟨g, l⟩, hs⟩ := s
      obtain ⟨j, ⟨hm, ho⟩, -⟩ := existsUnique_step_of_hasSector ε F g hs
      refine ⟨.step g j, 1, hkey, by rw [blockFingers_step, if_pos hm]; simp, ?_,
        by simp only [blockRank]; omega, rfl⟩
      have hlt := i.2
      dsimp only [sectorStart] at hi hlt
      simp only [fingerKey, hm, if_true, ho, one_ne_zero, if_false]
      rcases sectorKey_cases ε F g hs with ⟨h', e'⟩ | ⟨h', -⟩
      · rw [e' (Nat.sub_lt_sub_left h' Nat.one_lt_two)]
        congr
        dsimp only at *
        omega
      · dsimp only at *
        omega
  | disc v i =>
    simp only [upFinger] at h
    split at h
    · simp at h
    · rename_i hi
      obtain rfl : (0 : Fin 5) = k := Option.some_injective _ h
      have := i.2
      refine ⟨by simp [blockFingers, blockShape, RowShape.fingers],
        .inr (.disc v ⟨i - 1, by omega⟩), true, .disc v ⟨i - 1, by omega⟩, 2, ?_, ?_, ?_, ?_, rfl⟩
      · simp [fingerKey, hi]
      · simp [blockFingers, blockShape, RowShape.fingers]
      · simp only [fingerKey, show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide,
          if_false]
        rw [dif_pos (by omega)]
        rfl
      · simp only [blockRank]
        omega

omit hK in
/-- Each pair within a vertex has one of its sides at a finger towards the root. -/
theorem exists_upFinger {x : RowJoint ε F × Bool} (hx : sideKey ε F x = .inl x) :
    ∃ ξ k b, upFinger ε F ξ = some k ∧ k ∈ blockFingers ε F ξ ∧
      fingerKey ε F ξ k = .inl (x.1, b) := by
  obtain ⟨(e | ⟨g, j⟩ | ⟨v, second⟩) | (e | ⟨s, i⟩ | ⟨v, i⟩), b⟩ := x
  · simp [sideKey] at hx
  · exact ⟨.step g j, innerFinger ε F g j, true, rfl, innerFinger_mem ε F g j,
      fingerKey_innerFinger ε F g j⟩
  · refine ⟨.trueCore v (cond second 2 0), 1, true, ?_, ?_, ?_⟩ <;> cases second <;>
      simp [upFinger, blockFingers, blockShape, RowShape.fingers, fingerKey]
  · simp [sideKey] at hx
  · exact ⟨.sector s i, 2, false, rfl, by simp [blockFingers, blockShape, RowShape.fingers],
      by simp [fingerKey, show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide]⟩
  · have := i.2
    exact ⟨.disc v ⟨i + 1, by omega⟩, 0, true, by simp [upFinger],
      by simp [blockFingers, blockShape, RowShape.fingers], by simp [fingerKey]⟩

omit hK in
/-- One root at each vertex. -/
theorem eq_of_upFinger_none {ξ η : RowBlock ε F} (hv : blockVertex ε F ξ = blockVertex ε F η)
    (hξ : upFinger ε F ξ = none) (hη : upFinger ε F η = none) : ξ = η := by
  cases ξ <;> cases η <;> simp [upFinger] at hξ hη <;> simp only [blockVertex] at hv
  case pairCore.pairCore v w => rw [Subtype.ext hv]
  case trueCore.trueCore v p w q => rw [Subtype.ext hv, hξ, hη]
  case disc.disc v i w j =>
    obtain rfl : v = w := Subtype.ext hv
    exact congrArg _ (Fin.ext (hξ.trans hη.symm))
  case pairCore.trueCore v w q => exact absurd ((hv ▸ v.2).symm.trans w.2) (by decide)
  case trueCore.pairCore w q v => exact absurd ((hv ▸ w.2).symm.trans v.2) (by decide)
  case pairCore.disc v w i =>
    exact absurd v.2 (by rw [hv, w.2.1, Set.ncard_empty]; decide)
  case disc.pairCore w i v =>
    exact absurd v.2 (by rw [← hv, w.2.1, Set.ncard_empty]; decide)
  case trueCore.disc v p w i =>
    exact absurd v.2 (by rw [hv, w.2.1, Set.ncard_empty]; decide)
  case disc.trueCore w i v p =>
    exact absurd v.2 (by rw [← hv, w.2.1, Set.ncard_empty]; decide)

end Canon.ShadowRow
