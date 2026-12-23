import Canon.Bridge.Proofs.ShadowStateSum.Rows.Sides

/-!
# Each side at one finger

Every side of a pair is at one used finger of one block of the row of a triangulated shadow.  A
node of a sector or a cycle has a place, the same for every finger whose key is that node.

## Main definitions

* `Canon.ShadowRow.sectorPlace`, `Canon.ShadowRow.discPlace`: the fingers at the nodes of the walks.
* `Canon.ShadowRow.trueCorePlace`: the fingers at the germs of a true vertex.
* `Canon.ShadowRow.blockVertex`: the vertex of a block.

## Main results

* `Canon.ShadowRow.existsUnique_blockSide`.
* `Canon.ShadowRow.blockSide_fst_ne`: the fingers of one block are in different pairs.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame)

open Classical in
/-- The block and the finger at the node `n` of a sector. -/
def sectorPlace (s : Sector ε F) (n : ℕ) : RowBlock ε F × Fin 5 :=
  if h : sectorLength ε s.1.1.1.1 (sectorStart ε F s) ≤ 1 then
    (.step s.1.1 (existsUnique_step_of_hasSector ε F s.1.1 s.2).exists.choose, 1)
  else if hn : n ≤ 1 ∨ sectorLength ε s.1.1.1.1 (sectorStart ε F s) < n then
    (.sector s ⟨0, by omega⟩, 0)
  else (.sector s ⟨n - 2, by omega⟩, 1)

/-- The block and the finger at the node `n` of a cycle of at least three. -/
def discPlace (v : DiscVertex T) (hv : 3 ≤ discLength ε v.1) (n : ℕ) : RowBlock ε F × Fin 5 :=
  if hn : n ≤ 1 ∨ discLength ε v.1 < n then (.disc v ⟨0, by omega⟩, 0)
  else if hl : n = discLength ε v.1 then (.disc v ⟨n - 3, by omega⟩, 2)
  else (.disc v ⟨n - 2, by omega⟩, 1)

/-- The vertex of a block. -/
def blockVertex : RowBlock ε F → E
  | .pairCore v => v.1
  | .trueCore v _ => v.1
  | .step g _ => g.1.1
  | .sector s _ => s.1.1.1.1
  | .disc v _ => v.1

/-- The block and the finger at a germ of a true vertex. -/
def trueCorePlace (v : TrueVertex T) (p : Fin 4) : RowBlock ε F × Fin 5 :=
  (.trueCore v (![0, 0, 2, 2] p), ![0, 2, 2, 0] p)

/-- What can be at a finger of the core of a true vertex. -/
theorem fingerKey_trueCore {v : TrueVertex T} {part : Fin 3} {k : Fin 5}
    (hk : k ∈ blockFingers ε F (.trueCore v part)) :
    (part = 1 ∧ (k = 0 ∨ k = 1) ∧ fingerKey ε F (.trueCore v part) k =
        .inl (.inl (.core v (decide (k ≠ 0))), false)) ∨
      (part ≠ 1 ∧ k = 1 ∧ fingerKey ε F (.trueCore v part) k =
        .inl (.inl (.core v (decide (part = 2))), true)) ∨
      ∃ p, trueCorePlace ε F v p = (.trueCore v part, k) ∧
        fingerKey ε F (.trueCore v part) k = .inl (coreSide ε F (v.germ F p)) := by
  fin_cases part <;>
    simp [blockFingers, blockShape, RowShape.fingers] at hk <;>
    rcases hk with rfl | rfl | rfl <;>
    simp [fingerKey, trueCorePlace, Fin.exists_fin_succ]

variable (hK : IsSpineComplex T)
include hK

omit hK in
/-- The finger of a sector's step is at the last node of its sector. -/
theorem sectorPlace_eq_step {g : Germ T} {j : Fin (germSteps ε F g.1.1 g.1.2).length} {i : Fin 3}
    (hi : HasSector ε F g.1.1 g.1.2 i) (hm : (germSteps ε F g.1.1 g.1.2).get j = .mid)
    (ho : (stateAt ε F g.1.1 g.1.2 (j + 1)).order 0 = i)
    (h : sectorLength ε g.1.1 (F.side g.1.1 g.1.2 i) = 1) (n : ℕ) :
    sectorPlace ε F ⟨(g, i), hi⟩ n = (.step g j, 1) := by
  rw [sectorPlace, dif_pos h.le]
  congr
  exact (existsUnique_step_of_hasSector ε F g hi).unique
    (existsUnique_step_of_hasSector ε F g hi).exists.choose_spec ⟨hm, ho⟩

/-- A finger with a node as key is at that node's place. -/
theorem eq_place_of_fingerKey {ξ : RowBlock ε F} {k : Fin 5} (hk : k ∈ blockFingers ε F ξ)
    {v y : E} (e : fingerKey ε F ξ k = .inr (v, y)) :
    (∃ (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length), g.1 = (v, y) ∧ ¬(j : ℕ) + 1 < (germSteps ε F g.1.1 g.1.2).length ∧
      ξ = .step g j ∧ k = outerFinger ε F g j) ∨
    (∃ s n, s.1.1.1.1 = v ∧ 1 ≤ n ∧ n ≤ sectorLength ε v (sectorStart ε F s) ∧
      y = chainPoint ε v s.1.1.1.2 (sectorStart ε F s) n ∧ (ξ, k) = sectorPlace ε F s n) ∨
    ∃ w : DiscVertex T, ∃ n, w.1 = v ∧ 1 ≤ n ∧ n ≤ discLength ε v ∧
      y = chainPoint ε v (discStart T v) (nextPoint ε v (discStart T v)) n ∧
      (ξ, k) = discPlace ε F w (three_le_discLength ε hK w.2.1 w.2.2) n := by
  cases ξ with
  | pairCore w => simp [fingerKey] at e
  | trueCore w part =>
    rcases fingerKey_trueCore ε F hk with ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨p, -, e'⟩ <;>
      simp [e] at e'
  | step g j =>
    rcases fingerKey_step ε F hk with ⟨-, e'⟩ | ⟨hk', ⟨h, e'⟩ | ⟨h, e'⟩⟩ | ⟨hm, hk', e'⟩
    · simp [e] at e'
    · simp [e] at e'
    · exact .inl ⟨g, j, Sum.inr_injective (e'.symm.trans e), h, rfl, hk'⟩
    · have hs := hasSector_of_get_mid ε F g j hm
      rcases sectorKey_cases ε F g hs with ⟨h, e''⟩ | ⟨h, e''⟩
      · simp [e, e'' (Nat.sub_lt_sub_left h Nat.one_lt_two)] at e'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective ((e.symm.trans e').trans e''))
        exact .inr (.inl ⟨⟨(g, _), hs⟩, 1, rfl, le_rfl, hs.2, rfl, by
          rw [hk', sectorPlace_eq_step ε F hs hm rfl h]⟩)
  | sector s i =>
    have h2 : (i : ℕ) + 2 ≤ sectorLength ε s.1.1.1.1 (sectorStart ε F s) := by omega
    rcases fingerKey_sector ε F hk with ⟨hk', h0, e'⟩ | ⟨-, h, e'⟩ | ⟨hk', e'⟩ | ⟨-, e'⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective (e.symm.trans e'))
      refine .inr (.inl ⟨s, 1, rfl, le_rfl, s.2.2, rfl, ?_⟩)
      rw [hk', sectorPlace, dif_neg (by omega), dif_pos (.inl le_rfl)]
      exact congrArg (·, _) (congrArg _ (Fin.ext h0))
    · simp [e] at e'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective (e.symm.trans e'))
      refine .inr (.inl ⟨s, i + 2, rfl, by omega, h2, rfl, ?_⟩)
      rw [hk', sectorPlace, dif_neg (by omega), dif_neg (by omega)]
      rfl
    · simp [e] at e'
  | disc w i =>
    rcases fingerKey_disc ε F hk with
      ⟨hk', h0, e'⟩ | ⟨-, h, e'⟩ | ⟨hk', e'⟩ | ⟨-, h, e'⟩ | ⟨hk', h, e'⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective (e.symm.trans e'))
      refine .inr (.inr ⟨w, 1, rfl, le_rfl, by omega, rfl, ?_⟩)
      rw [hk', discPlace, dif_pos (.inl le_rfl)]
      exact congrArg (·, _) (congrArg _ (Fin.ext h0))
    · simp [e] at e'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective (e.symm.trans e'))
      refine .inr (.inr ⟨w, i + 2, rfl, by omega, by omega, rfl, ?_⟩)
      rw [hk', discPlace, dif_neg (by omega), dif_neg (by omega)]
      rfl
    · simp [e] at e'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective (e.symm.trans e'))
      refine .inr (.inr ⟨w, i + 3, rfl, by omega, by omega, rfl, ?_⟩)
      rw [hk', discPlace, dif_neg (by omega), dif_pos h]
      rfl

omit hK in
/-- The place of a node of a sector has that node as key. -/
theorem fingerKey_sectorPlace (s : Sector ε F) {n : ℕ} (h₁ : 1 ≤ n)
    (h₂ : n ≤ sectorLength ε s.1.1.1.1 (sectorStart ε F s)) :
    (sectorPlace ε F s n).2 ∈ blockFingers ε F (sectorPlace ε F s n).1 ∧
      fingerKey ε F (sectorPlace ε F s n).1 (sectorPlace ε F s n).2 =
        .inr (s.1.1.1.1, chainPoint ε s.1.1.1.1 s.1.1.1.2 (sectorStart ε F s) n) := by
  classical
  rw [sectorPlace]
  split_ifs with h hn
  · obtain ⟨hm, ho⟩ := (existsUnique_step_of_hasSector ε F s.1.1 s.2).exists.choose_spec
    generalize (existsUnique_step_of_hasSector ε F s.1.1 s.2).exists.choose = j at hm ho
    obtain ⟨⟨g, i⟩, hs⟩ := s
    refine ⟨by rw [blockFingers_step, if_pos hm]; simp, ?_⟩
    simp only [fingerKey, hm, if_true, ho]
    rw [if_neg (by decide)]
    rcases sectorKey_cases ε F g hs with ⟨h', -⟩ | ⟨-, e'⟩
    · exact absurd h (not_le.2 h')
    · dsimp only at e' h₂ h ⊢
      rw [e', show n = 1 by omega]
  · obtain rfl : n = 1 := by omega
    simp [blockFingers, blockShape, RowShape.fingers, fingerKey]
  · refine ⟨by simp [blockFingers, blockShape, RowShape.fingers], ?_⟩
    simp only [fingerKey, one_ne_zero, if_false, if_true]
    rw [Nat.sub_add_cancel (by omega)]

omit hK in
/-- The place of a node of a cycle has that node as key. -/
theorem fingerKey_discPlace (v : DiscVertex T) (hv : 3 ≤ discLength ε v.1) {n : ℕ} (h₁ : 1 ≤ n)
    (h₂ : n ≤ discLength ε v.1) :
    (discPlace ε F v hv n).2 ∈ blockFingers ε F (discPlace ε F v hv n).1 ∧
      fingerKey ε F (discPlace ε F v hv n).1 (discPlace ε F v hv n).2 = .inr (v.1,
        chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) n) := by
  rw [discPlace]
  split_ifs with h hl
  · obtain rfl : n = 1 := by omega
    simp [blockFingers, blockShape, RowShape.fingers, fingerKey]
  · refine ⟨by simp [blockFingers, blockShape, RowShape.fingers], ?_⟩
    simp [fingerKey, hl, show discLength ε v.1 - 3 + 3 = discLength ε v.1 by omega,
      show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide]
  · refine ⟨by simp [blockFingers, blockShape, RowShape.fingers], ?_⟩
    simp only [fingerKey, one_ne_zero, if_false, if_true]
    rw [Nat.sub_add_cancel (by omega)]

omit hK in
/-- The finger of a step towards the edge, at the last step. -/
theorem outerFinger_last (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length)
    (h : ¬(j : ℕ) + 1 < (germSteps ε F g.1.1 g.1.2).length) :
    outerFinger ε F g j = 1 ∧ 1 ∈ blockFingers ε F (.step g j) ∧
      fingerKey ε F (.step g j) 1 = .inr (g.1.1, g.1.2) := by
  have hm : (germSteps ε F g.1.1 g.1.2).get j ≠ .mid := fun hm ↦
    h (get_mid_bounds ε F g j hm).2
  refine ⟨if_neg hm, by rw [blockFingers_step, if_neg hm]; simp, ?_⟩
  simp only [fingerKey, hm, if_false, one_ne_zero]
  rw [dif_neg h]

/-- A node is at one finger. -/
theorem existsUnique_fingerKey_node {v y : E} (hn : IsNode T v y) :
    ∃! p : RowBlock ε F × Fin 5,
      p.2 ∈ blockFingers ε F p.1 ∧ fingerKey ε F p.1 p.2 = .inr (v, y) := by
  rcases hn with hs | hr
  · let g : Germ T := ⟨(v, y), hs⟩
    have hl := germSteps_length_pos ε F v y
    let j : Fin (germSteps ε F g.1.1 g.1.2).length :=
      ⟨(germSteps ε F v y).length - 1, Nat.sub_lt hl Nat.one_pos⟩
    have hj : ¬(j : ℕ) + 1 < (germSteps ε F g.1.1 g.1.2).length := by dsimp only [j, g]; omega
    obtain ⟨-, hmem, hkey⟩ := outerFinger_last ε F g j hj
    refine ⟨(.step g j, 1), ⟨hmem, hkey⟩, fun ⟨ξ, k⟩ ⟨hk, e⟩ ↦ ?_⟩
    rcases eq_place_of_fingerKey ε F hK hk e with
      ⟨g', j', hg, hj', rfl, rfl⟩ | ⟨s, n, hv, h₁, h₂, hy, -⟩ | ⟨w, n, hv, h₁, h₂, hy, -⟩
    · obtain rfl : g' = g := Subtype.ext hg
      obtain rfl : j' = j := Fin.ext (by have := j'.2; dsimp only [j, g] at *; omega)
      rw [(outerFinger_last ε F g j hj).1]
    · subst hv
      exact absurd hs (hy ▸ (sector_node ε F hK s h₁ h₂).2.2)
    · subst hv
      exact absurd hs (hy ▸ (disc_node ε hK w n).2.2)
  · by_cases hb : (T.branches v).Nonempty
    · obtain ⟨s, n, rfl, h₁, h₂, rfl⟩ := exists_sector_node ε F hK hb hr
      refine ⟨sectorPlace ε F s n, fingerKey_sectorPlace ε F s h₁ h₂, fun ⟨ξ, k⟩ ⟨hk, e⟩ ↦ ?_⟩
      rcases eq_place_of_fingerKey ε F hK hk e with
        ⟨g', j', hg, -, -, -⟩ | ⟨s', n', hv, h₁', h₂', hy, hp⟩ | ⟨w, n', hv, -, -, -, -⟩
      · exact absurd (by have := g'.2; rwa [hg] at this) hr.2.2
      · rw [← hv] at h₂'
        obtain ⟨rfl, rfl⟩ := sector_node_inj ε F hK hv.symm h₁ h₂ h₁' h₂'
          (hy.trans (by rw [hv]))
        exact hp
      · exact absurd (hv ▸ w.2.1) hb.ne_empty
    · obtain ⟨w, rfl⟩ : ∃ w : DiscVertex T, w.1 = v :=
        ⟨⟨v, Set.not_nonempty_iff_eq_empty.1 hb, y, hr⟩, rfl⟩
      have h3 := three_le_discLength ε hK w.2.1 w.2.2
      obtain ⟨n, h₁, h₂, rfl⟩ := exists_disc_node ε hK w hr
      refine ⟨discPlace ε F w h3 n, fingerKey_discPlace ε F w h3 h₁ h₂, fun ⟨ξ, k⟩ ⟨hk, e⟩ ↦ ?_⟩
      rcases eq_place_of_fingerKey ε F hK hk e with
        ⟨g', j', hg, -, -, -⟩ | ⟨s', n', hv, -, -, -, -⟩ | ⟨w', n', hv, h₁', h₂', hy, hp⟩
      · exact absurd (by have := g'.2; rwa [hg] at this) hr.2.2
      · exact absurd ⟨_, (hv ▸ s'.1.1.2 : T.IsSingularEdge w.1 s'.1.1.1.2)⟩ hb
      · obtain rfl : w = w' := Subtype.ext hv.symm
        obtain rfl := disc_node_inj ε hK w h₁ h₂ h₁' h₂' hy
        exact hp

omit hK in
/-- A side of a step within its vertex is at one finger. -/
theorem existsUnique_fingerKey_step (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length) :
    ∃! p : RowBlock ε F × Fin 5,
      p.2 ∈ blockFingers ε F p.1 ∧ fingerKey ε F p.1 p.2 = .inl (.inl (.step g j), true) := by
  have hw : innerFinger ε F g j ∈ blockFingers ε F (.step g j) ∧
      fingerKey ε F (.step g j) (innerFinger ε F g j) = .inl (.inl (.step g j), true) := by
    rw [blockFingers_step]
    simp only [fingerKey, innerFinger]
    by_cases hm : (germSteps ε F g.1.1 g.1.2).get j = .mid <;>
      simp [-List.get_eq_getElem, hm, show (2 : Fin 5) ≠ 0 by decide,
        show (2 : Fin 5) ≠ 1 by decide]
  refine ⟨(.step g j, innerFinger ε F g j), hw, fun ⟨ξ, k⟩ ⟨hk, e⟩ ↦ ?_⟩
  cases ξ with
  | pairCore w => simp [fingerKey, coreSide] at e
  | trueCore w part =>
    rcases fingerKey_trueCore ε F hk with ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨p, -, e'⟩ <;>
      simp [e, coreSide] at e'
  | step g' j' =>
    rcases fingerKey_step ε F hk with ⟨hk', e'⟩ | ⟨-, ⟨h, e'⟩ | ⟨h, e'⟩⟩ | ⟨hm, -, e'⟩
    · obtain ⟨rfl, hj⟩ : g = g' ∧ HEq j j' := by simpa [e] using e'
      obtain rfl := eq_of_heq hj
      exact Prod.ext rfl hk'
    · simp [e] at e'
    · simp [e] at e'
    · rcases sectorKey_cases ε F g' (hasSector_of_get_mid ε F g' j' hm) with ⟨h, e''⟩ | ⟨-, e''⟩
      · simp [e, e'' (Nat.sub_lt_sub_left h Nat.one_lt_two)] at e'
      · simp [e, e''] at e'
  | sector s i =>
    rcases fingerKey_sector ε F hk with ⟨-, -, e'⟩ | ⟨-, h, e'⟩ | ⟨-, e'⟩ | ⟨-, e'⟩ <;>
      simp [e] at e'
  | disc w i =>
    rcases fingerKey_disc ε F hk with
      ⟨-, -, e'⟩ | ⟨-, h, e'⟩ | ⟨-, e'⟩ | ⟨-, h, e'⟩ | ⟨-, -, e'⟩ <;> simp [e] at e'

/-- A side towards the core is at one finger. -/
theorem existsUnique_fingerKey_below (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length) :
    ∃! p : RowBlock ε F × Fin 5,
      p.2 ∈ blockFingers ε F p.1 ∧ fingerKey ε F p.1 p.2 = .inl (.inl (.step g j), false) := by
  classical
  refine existsUnique_of_exists_of_unique ?_ ?_
  · rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
    · have hj : (⟨0, germSteps_length_pos ε F _ _⟩ : Fin (germSteps ε F g.1.1 g.1.2).length) = j :=
        Fin.ext h.symm
      rcases exists_core_germ F hK g with ⟨v, i, rfl⟩ | ⟨v, p, rfl⟩
      · refine ⟨(.pairCore v, ![0, 1] i), ?_, ?_⟩
        · fin_cases i <;> simp [blockFingers, blockShape, RowShape.fingers]
        · subst hj; fin_cases i <;> simp [fingerKey, coreSide]
      · refine ⟨trueCorePlace ε F v p, ?_, ?_⟩
        · fin_cases p <;> simp [trueCorePlace, blockFingers, blockShape, RowShape.fingers]
        · subst hj; fin_cases p <;> simp [trueCorePlace, fingerKey, coreSide]
    · let i : Fin (germSteps ε F g.1.1 g.1.2).length := ⟨j - 1, by omega⟩
      have hi : (i : ℕ) + 1 < (germSteps ε F g.1.1 g.1.2).length := by
        dsimp only [i]; omega
      refine ⟨(.step g i, outerFinger ε F g i), ?_, ?_⟩
      · rw [blockFingers_step]
        simp only [outerFinger]
        by_cases hm : (germSteps ε F g.1.1 g.1.2).get i = .mid <;>
          simp [-List.get_eq_getElem, hm]
      · have : (⟨i + 1, hi⟩ : Fin (germSteps ε F g.1.1 g.1.2).length) = j :=
          Fin.ext (by dsimp only [i]; omega)
        simp only [fingerKey, outerFinger]
        by_cases hm : (germSteps ε F g.1.1 g.1.2).get i = .mid <;>
          simp [-List.get_eq_getElem, hm, hi, this]
  · have core : ∀ {ξ k}, k ∈ blockFingers ε F ξ →
        fingerKey ε F ξ k = .inl (.inl (.step g j), false) →
        ((∃ v i, v.germ F i = g ∧ (ξ, k) = (.pairCore v, ![0, 1] i)) ∧ (j : ℕ) = 0) ∨
        ((∃ v p, v.germ F p = g ∧ (ξ, k) = trueCorePlace ε F v p) ∧ (j : ℕ) = 0) ∨
        ∃ i : Fin (germSteps ε F g.1.1 g.1.2).length, (i : ℕ) + 1 = j ∧
          (ξ, k) = (.step g i, outerFinger ε F g i) := by
      intro ξ k hk e
      cases ξ with
      | pairCore w =>
        simp only [blockFingers, blockShape, RowShape.fingers, Finset.mem_insert,
          Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp [fingerKey, coreSide] at e <;>
          obtain ⟨rfl, hj⟩ := e <;> obtain rfl := eq_of_heq hj
        · exact .inl ⟨⟨w, 0, rfl, rfl⟩, rfl⟩
        · exact .inl ⟨⟨w, 1, rfl, rfl⟩, rfl⟩
      | trueCore w part =>
        rcases fingerKey_trueCore ε F hk with ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨p, hp, e'⟩ <;>
          simp [e, coreSide] at e'
        obtain ⟨rfl, hj⟩ := e'
        obtain rfl := eq_of_heq hj
        exact .inr (.inl ⟨⟨w, p, rfl, hp.symm⟩, rfl⟩)
      | step g' j' =>
        rcases fingerKey_step ε F hk with ⟨-, e'⟩ | ⟨hk', ⟨h, e'⟩ | ⟨h, e'⟩⟩ | ⟨hm, -, e'⟩
        · simp [e] at e'
        · obtain ⟨rfl, hj⟩ : g = g' ∧ HEq j (⟨j' + 1, h⟩ : Fin _) := by simpa [e] using e'
          obtain rfl := eq_of_heq hj
          exact .inr (.inr ⟨j', rfl, Prod.ext rfl hk'⟩)
        · simp [e] at e'
        · rcases sectorKey_cases ε F g' (hasSector_of_get_mid ε F g' j' hm) with
            ⟨h, e''⟩ | ⟨-, e''⟩
          · simp [e, e'' (Nat.sub_lt_sub_left h Nat.one_lt_two)] at e'
          · simp [e, e''] at e'
      | sector s i =>
        rcases fingerKey_sector ε F hk with ⟨-, -, e'⟩ | ⟨-, h, e'⟩ | ⟨-, e'⟩ | ⟨-, e'⟩ <;>
          simp [e] at e'
      | disc w i =>
        rcases fingerKey_disc ε F hk with
          ⟨-, -, e'⟩ | ⟨-, h, e'⟩ | ⟨-, e'⟩ | ⟨-, h, e'⟩ | ⟨-, -, e'⟩ <;> simp [e] at e'
    rintro ⟨ξ, k⟩ ⟨ξ', k'⟩ ⟨hk, e⟩ ⟨hk', e'⟩
    rcases core hk e with
      ⟨⟨v, i, rfl, hp⟩, h0⟩ | ⟨⟨v, p, rfl, hp⟩, h0⟩ | ⟨i, hi, hp⟩ <;>
    rcases core hk' e' with
      ⟨⟨v', i', hg, hp'⟩, h0'⟩ | ⟨⟨v', p', hg, hp'⟩, h0'⟩ | ⟨i', hi', hp'⟩ <;>
    rw [hp, hp'] <;> (try omega)
    · obtain rfl : v' = v := Subtype.ext (congrArg (fun g : Germ T ↦ g.1.1) hg :)
      rw [pairGerm_injective F v' hg]
    · obtain ⟨v, hv⟩ := v
      obtain rfl : v'.1 = v := (congrArg (fun g : Germ T ↦ g.1.1) hg :)
      exact absurd (hv.symm.trans v'.2) (by decide)
    · obtain ⟨v, hv⟩ := v
      obtain rfl : v'.1 = v := (congrArg (fun g : Germ T ↦ g.1.1) hg :)
      exact absurd (hv.symm.trans v'.2) (by decide)
    · obtain rfl : v' = v := Subtype.ext (congrArg (fun g : Germ T ↦ g.1.1) hg :)
      rw [trueGerm_injective F v' hg]
    · obtain rfl : i = i' := Fin.ext (by omega)
      rfl

omit hK in
/-- A side of a pair of four is at one finger. -/
theorem existsUnique_fingerKey_core (v : TrueVertex T) (second b : Bool) :
    ∃! p : RowBlock ε F × Fin 5,
      p.2 ∈ blockFingers ε F p.1 ∧ fingerKey ε F p.1 p.2 = .inl (.inl (.core v second), b) := by
  refine ⟨(.trueCore v (cond b (cond second 2 0) 1), cond b 1 (cond second 1 0)), ⟨?_, ?_⟩,
    fun ⟨ξ, k⟩ ⟨hk, e⟩ ↦ ?_⟩
  · cases b <;> cases second <;> simp [blockFingers, blockShape, RowShape.fingers]
  · cases b <;> cases second <;> simp [fingerKey]
  cases ξ with
  | pairCore w => simp [fingerKey, coreSide] at e
  | trueCore w part =>
    rcases fingerKey_trueCore ε F hk with ⟨hp, hk', e'⟩ | ⟨hp, hk', e'⟩ | ⟨p, -, e'⟩ <;>
      simp [e, coreSide] at e'
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e'
      rcases hk' with rfl | rfl <;> simp [hp]
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e'
      subst hk'
      fin_cases part <;> simp_all
  | step g' j' =>
    rcases fingerKey_step ε F hk with ⟨-, e'⟩ | ⟨-, ⟨h, e'⟩ | ⟨h, e'⟩⟩ | ⟨hm, -, e'⟩
    · simp [e] at e'
    · simp [e] at e'
    · simp [e] at e'
    · rcases sectorKey_cases ε F g' (hasSector_of_get_mid ε F g' j' hm) with ⟨h, e''⟩ | ⟨-, e''⟩
      · simp [e, e'' (Nat.sub_lt_sub_left h Nat.one_lt_two)] at e'
      · simp [e, e''] at e'
  | sector s i =>
    rcases fingerKey_sector ε F hk with ⟨-, -, e'⟩ | ⟨-, h, e'⟩ | ⟨-, e'⟩ | ⟨-, e'⟩ <;>
      simp [e] at e'
  | disc w i =>
    rcases fingerKey_disc ε F hk with
      ⟨-, -, e'⟩ | ⟨-, h, e'⟩ | ⟨-, e'⟩ | ⟨-, h, e'⟩ | ⟨-, -, e'⟩ <;> simp [e] at e'

omit hK in
/-- A side of a pair in a sector is at one finger. -/
theorem existsUnique_fingerKey_sector (s : Sector ε F)
    (i : Fin (sectorLength ε s.1.1.1.1 (sectorStart ε F s) - 1)) (b : Bool) :
    ∃! p : RowBlock ε F × Fin 5,
      p.2 ∈ blockFingers ε F p.1 ∧ fingerKey ε F p.1 p.2 = .inl (.inr (.sector s i), b) := by
  classical
  refine existsUnique_of_exists_of_unique ?_ ?_
  · cases b
    · exact ⟨(.sector s i, 2), by simp [blockFingers, blockShape, RowShape.fingers], by
        simp [fingerKey, show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide]⟩
    · by_cases h : (i : ℕ) + 1 < sectorLength ε s.1.1.1.1 (sectorStart ε F s) - 1
      · exact ⟨(.sector s ⟨i + 1, h⟩, 0), by simp [blockFingers, blockShape, RowShape.fingers], by
          simp [fingerKey]⟩
      · obtain ⟨⟨g, l⟩, hs⟩ := s
        obtain ⟨j, ⟨hm, ho⟩, -⟩ := existsUnique_step_of_hasSector ε F g hs
        refine ⟨(.step g j, 1), by rw [blockFingers_step, if_pos hm]; simp, ?_⟩
        have hlt := i.2
        dsimp only [sectorStart] at h hlt
        simp only [fingerKey, hm, if_true, ho, one_ne_zero, if_false]
        rcases sectorKey_cases ε F g hs with ⟨h', e'⟩ | ⟨h', -⟩
        · rw [e' (Nat.sub_lt_sub_left h' Nat.one_lt_two)]
          congr
          dsimp only at *
          omega
        · dsimp only at *
          omega
  · have key : ∀ {ξ k}, k ∈ blockFingers ε F ξ →
        fingerKey ε F ξ k = .inl (.inr (.sector s i), b) →
        (b = false ∧ (ξ, k) = (.sector s i, 2)) ∨
        (b = true ∧ ∃ h : (i : ℕ) + 1 < sectorLength ε s.1.1.1.1 (sectorStart ε F s) - 1,
          (ξ, k) = (.sector s ⟨i + 1, h⟩, 0)) ∨
        (b = true ∧ (i : ℕ) + 2 = sectorLength ε s.1.1.1.1 (sectorStart ε F s) ∧
          ∃ j, (germSteps ε F s.1.1.1.1 s.1.1.1.2).get j = .mid ∧
            (stateAt ε F s.1.1.1.1 s.1.1.1.2 (j + 1)).order 0 = s.1.2 ∧
            (ξ, k) = (.step s.1.1 j, 1)) := by
      intro ξ k hk e
      cases ξ with
      | pairCore w => simp [fingerKey, coreSide] at e
      | trueCore w part =>
        rcases fingerKey_trueCore ε F hk with ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨p, -, e'⟩ <;>
          simp [e, coreSide] at e'
      | step g' j' =>
        rcases fingerKey_step ε F hk with ⟨-, e'⟩ | ⟨-, ⟨h, e'⟩ | ⟨h, e'⟩⟩ | ⟨hm, hk', e'⟩
        · simp [e] at e'
        · simp [e] at e'
        · simp [e] at e'
        · have hs := hasSector_of_get_mid ε F g' j' hm
          rcases sectorKey_cases ε F g' hs with ⟨h, e''⟩ | ⟨-, e''⟩
          · rw [e, e'' (Nat.sub_lt_sub_left h Nat.one_lt_two)] at e'
            obtain ⟨h1, hb⟩ := Prod.mk.inj (Sum.inl_injective e')
            obtain ⟨rfl, hi⟩ : s = ⟨(g', _), hs⟩ ∧ HEq i _ := by
              simpa using Sum.inr_injective h1
            obtain rfl := eq_of_heq hi
            refine .inr (.inr ⟨hb, ?_, j', hm, rfl, Prod.ext rfl hk'⟩)
            change sectorLength ε g'.1.1 _ - 2 + 2 = sectorLength ε g'.1.1 _
            exact Nat.sub_add_cancel h
          · simp [e, e''] at e'
      | sector s' i' =>
        rcases fingerKey_sector ε F hk with ⟨-, -, e'⟩ | ⟨hk', h, e'⟩ | ⟨-, e'⟩ | ⟨hk', e'⟩
        · simp [e] at e'
        · rw [e] at e'
          obtain ⟨h1, rfl⟩ := Prod.mk.inj (Sum.inl_injective e')
          obtain ⟨rfl, hi⟩ : s = s' ∧ HEq i (⟨(i' : ℕ) - 1, _⟩ : Fin _) := by
            simpa using Sum.inr_injective h1
          have hi' : (i : ℕ) = i' - 1 := congrArg Fin.val (eq_of_heq hi)
          refine .inr (.inl ⟨rfl, by omega, Prod.ext ?_ hk'⟩)
          exact congrArg (RowBlock.sector s) (Fin.ext (by dsimp only; omega))
        · simp [e] at e'
        · rw [e] at e'
          obtain ⟨h1, rfl⟩ := Prod.mk.inj (Sum.inl_injective e')
          obtain ⟨rfl, hi⟩ : s = s' ∧ HEq i i' := by simpa using Sum.inr_injective h1
          obtain rfl := eq_of_heq hi
          exact .inl ⟨rfl, Prod.ext rfl hk'⟩
      | disc w i' =>
        rcases fingerKey_disc ε F hk with
          ⟨-, -, e'⟩ | ⟨-, h, e'⟩ | ⟨-, e'⟩ | ⟨-, h, e'⟩ | ⟨-, -, e'⟩ <;> simp [e] at e'
    rintro ⟨ξ, k⟩ ⟨ξ', k'⟩ ⟨hk, e⟩ ⟨hk', e'⟩
    rcases key hk e with ⟨hb, hp⟩ | ⟨hb, h, hp⟩ | ⟨hb, h, j, hm, ho, hp⟩ <;>
    rcases key hk' e' with ⟨hb', hp'⟩ | ⟨hb', h', hp'⟩ | ⟨hb', h', j', hm', ho', hp'⟩ <;>
    rw [hp, hp'] <;> first | exact absurd (hb.symm.trans hb') (by decide) | omega | skip
    obtain rfl := (existsUnique_step_of_hasSector ε F s.1.1 s.2).unique ⟨hm, ho⟩ ⟨hm', ho'⟩
    rfl

omit hK in
/-- A side of a pair in a cycle is at one finger. -/
theorem existsUnique_fingerKey_disc (v : DiscVertex T) (i : Fin (discLength ε v.1 - 3))
    (b : Bool) :
    ∃! p : RowBlock ε F × Fin 5,
      p.2 ∈ blockFingers ε F p.1 ∧ fingerKey ε F p.1 p.2 = .inl (.inr (.disc v i), b) := by
  have hi := i.2
  refine ⟨(.disc v ⟨cond b ((i : ℕ) + 1) i, by cases b <;> simp only [cond] <;> omega⟩,
    cond b 0 2), ⟨?_, ?_⟩, fun ⟨ξ, k⟩ ⟨hk, e⟩ ↦ ?_⟩
  · cases b <;> simp [blockFingers, blockShape, RowShape.fingers]
  · cases b <;> simp [fingerKey, show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide]
  cases ξ with
  | pairCore w => simp [fingerKey, coreSide] at e
  | trueCore w part =>
    rcases fingerKey_trueCore ε F hk with ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨p, -, e'⟩ <;>
      simp [e, coreSide] at e'
  | step g' j' =>
    rcases fingerKey_step ε F hk with ⟨-, e'⟩ | ⟨-, ⟨h, e'⟩ | ⟨h, e'⟩⟩ | ⟨hm, -, e'⟩
    · simp [e] at e'
    · simp [e] at e'
    · simp [e] at e'
    · rcases sectorKey_cases ε F g' (hasSector_of_get_mid ε F g' j' hm) with ⟨h, e''⟩ | ⟨-, e''⟩
      · simp [e, e'' (Nat.sub_lt_sub_left h Nat.one_lt_two)] at e'
      · simp [e, e''] at e'
  | sector s i' =>
    rcases fingerKey_sector ε F hk with ⟨-, -, e'⟩ | ⟨-, h, e'⟩ | ⟨-, e'⟩ | ⟨-, e'⟩ <;>
      simp [e] at e'
  | disc w i' =>
    rcases fingerKey_disc ε F hk with
      ⟨-, -, e'⟩ | ⟨hk', h, e'⟩ | ⟨-, e'⟩ | ⟨hk', h, e'⟩ | ⟨-, -, e'⟩
    · simp [e] at e'
    · rw [e] at e'
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (Sum.inl_injective e')
      obtain ⟨rfl, hi'⟩ : v = w ∧ HEq i (⟨(i' : ℕ) - 1, _⟩ : Fin _) := by
        simpa using Sum.inr_injective h1
      have := congrArg Fin.val (eq_of_heq hi')
      exact Prod.ext (congrArg (RowBlock.disc v) (Fin.ext (by simp at this ⊢; omega))) hk'
    · simp [e] at e'
    · rw [e] at e'
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (Sum.inl_injective e')
      obtain ⟨rfl, hi'⟩ : v = w ∧ HEq i (⟨(i' : ℕ), h⟩ : Fin _) := by
        simpa using Sum.inr_injective h1
      have := congrArg Fin.val (eq_of_heq hi')
      exact Prod.ext (congrArg (RowBlock.disc v) (Fin.ext (by simp at this ⊢; omega))) hk'
    · simp [e] at e'

/-- Each side of a pair is at one finger of one block. -/
theorem existsUnique_blockSide (x : RowJoint ε F × Bool) :
    ∃! p : RowBlock ε F × Fin 5, p.2 ∈ blockFingers ε F p.1 ∧ blockSide ε F p.1 p.2 = x := by
  have hiff : ∀ p : RowBlock ε F × Fin 5,
      (p.2 ∈ blockFingers ε F p.1 ∧ blockSide ε F p.1 p.2 = x) ↔
        (p.2 ∈ blockFingers ε F p.1 ∧ fingerKey ε F p.1 p.2 = sideKey ε F x) := fun p ↦
    and_congr_right fun hp ↦ by
      rw [← sideKey_blockSide ε F hK hp]
      exact (sideKey_injective ε F).eq_iff.symm
  rw [existsUnique_congr hiff]
  rcases sideKey_cases ε F x with h | ⟨v, y, h, hn⟩ <;> rw [h]
  · obtain ⟨(e | ⟨g, j⟩ | ⟨v, s⟩) | (e | ⟨s, i⟩ | ⟨v, i⟩), b⟩ := x
    · simp [sideKey] at h
    · cases b
      · exact existsUnique_fingerKey_below ε F hK g j
      · exact existsUnique_fingerKey_step ε F g j
    · exact existsUnique_fingerKey_core ε F v s b
    · simp [sideKey] at h
    · exact existsUnique_fingerKey_sector ε F s i b
    · exact existsUnique_fingerKey_disc ε F v i b
  · exact existsUnique_fingerKey_node ε F hK hn

omit hK in
/-- What is at a finger is at the vertex of its block. -/
theorem fst_eq_blockVertex {ξ : RowBlock ε F} {k : Fin 5} (hk : k ∈ blockFingers ε F ξ) {v y : E}
    (e : fingerKey ε F ξ k = .inr (v, y)) : v = blockVertex ε F ξ := by
  cases ξ with
  | pairCore w => simp [fingerKey] at e
  | trueCore w part =>
    rcases fingerKey_trueCore ε F hk with ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨p, -, e'⟩ <;>
      simp [e] at e'
  | step g j =>
    rcases fingerKey_step ε F hk with ⟨-, e'⟩ | ⟨-, ⟨h, e'⟩ | ⟨h, e'⟩⟩ | ⟨hm, -, e'⟩
    · simp [e] at e'
    · simp [e] at e'
    · exact congrArg Prod.fst (Sum.inr_injective (e.symm.trans e'))
    · rcases sectorKey_cases ε F g (hasSector_of_get_mid ε F g j hm) with ⟨h, e''⟩ | ⟨-, e''⟩
      · simp [e, e'' (Nat.sub_lt_sub_left h Nat.one_lt_two)] at e'
      · exact congrArg Prod.fst (Sum.inr_injective ((e.symm.trans e').trans e''))
  | sector s i =>
    rcases fingerKey_sector ε F hk with ⟨-, -, e'⟩ | ⟨-, h, e'⟩ | ⟨-, e'⟩ | ⟨-, e'⟩
    all_goals first
      | exact congrArg Prod.fst (Sum.inr_injective (e.symm.trans e'))
      | simp [e] at e'
  | disc w i =>
    rcases fingerKey_disc ε F hk with
      ⟨-, -, e'⟩ | ⟨-, h, e'⟩ | ⟨-, e'⟩ | ⟨-, h, e'⟩ | ⟨-, -, e'⟩
    all_goals first
      | exact congrArg Prod.fst (Sum.inr_injective (e.symm.trans e'))
      | simp [e] at e'

omit hK in
/-- The two sides of a pair within a vertex are at different blocks. -/
theorem fingerKey_ne_opposite {ξ : RowBlock ε F} {k l : Fin 5} (hk : k ∈ blockFingers ε F ξ)
    (hl : l ∈ blockFingers ε F ξ) {c : RowJoint ε F} (e : fingerKey ε F ξ k = .inl (c, true))
    (e' : fingerKey ε F ξ l = .inl (c, false)) : False := by
  cases ξ with
  | pairCore w =>
    simp [fingerKey, coreSide] at e
  | trueCore w part =>
    rcases fingerKey_trueCore ε F hk with ⟨hp, -, a⟩ | ⟨hp, -, a⟩ | ⟨p, -, a⟩ <;>
    rcases fingerKey_trueCore ε F hl with ⟨hp', -, a'⟩ | ⟨hp', -, a'⟩ | ⟨p', -, a'⟩ <;>
    rw [e] at a <;> rw [e'] at a' <;> simp [coreSide] at a a' <;>
    first | exact absurd hp' hp | simp_all
  | step g j =>
    rcases fingerKey_step ε F hk with ⟨-, a⟩ | ⟨-, ⟨h, a⟩ | ⟨h, a⟩⟩ | ⟨hm, -, a⟩
    · rcases fingerKey_step ε F hl with ⟨-, a'⟩ | ⟨-, ⟨h', a'⟩ | ⟨h', a'⟩⟩ | ⟨hm', -, a'⟩
      · simp [e'] at a'
      · rw [e] at a
        rw [e'] at a'
        simp only [Sum.inl.injEq, Prod.mk.injEq, and_true] at a a'
        rw [a] at a'
        simp [Fin.ext_iff] at a'
      · simp [e'] at a'
      · rcases sectorKey_cases ε F g (hasSector_of_get_mid ε F g j hm') with ⟨h, b⟩ | ⟨-, b⟩
        · simp [e', b (Nat.sub_lt_sub_left h Nat.one_lt_two)] at a'
        · simp [e', b] at a'
    · simp [e] at a
    · simp [e] at a
    · rcases sectorKey_cases ε F g (hasSector_of_get_mid ε F g j hm) with ⟨h, b⟩ | ⟨-, b⟩
      · rw [e, b (Nat.sub_lt_sub_left h Nat.one_lt_two)] at a
        simp only [Sum.inl.injEq, Prod.mk.injEq, and_true] at a
        rcases fingerKey_step ε F hl with ⟨-, a'⟩ | ⟨-, ⟨h', a'⟩ | ⟨h', a'⟩⟩ | ⟨hm', -, a'⟩
        · simp [e'] at a'
        · simp [e', a] at a'
        · simp [e'] at a'
        · simp [e', b (Nat.sub_lt_sub_left h Nat.one_lt_two)] at a'
      · simp [e, b] at a
  | sector s i =>
    rcases fingerKey_sector ε F hk with ⟨-, -, a⟩ | ⟨-, h, a⟩ | ⟨-, a⟩ | ⟨-, a⟩ <;>
    rcases fingerKey_sector ε F hl with ⟨-, -, a'⟩ | ⟨-, h', a'⟩ | ⟨-, a'⟩ | ⟨-, a'⟩ <;>
    rw [e] at a <;> rw [e'] at a' <;>
    simp only [Sum.inl.injEq, Prod.mk.injEq, and_true, reduceCtorEq, and_false] at a a'
    rw [a] at a'
    simp [Fin.ext_iff] at a'
    omega
  | disc w i =>
    rcases fingerKey_disc ε F hk with
      ⟨-, -, a⟩ | ⟨-, h, a⟩ | ⟨-, a⟩ | ⟨-, h, a⟩ | ⟨-, -, a⟩ <;>
    rcases fingerKey_disc ε F hl with
      ⟨-, -, a'⟩ | ⟨-, h', a'⟩ | ⟨-, a'⟩ | ⟨-, h', a'⟩ | ⟨-, -, a'⟩ <;>
    rw [e] at a <;> rw [e'] at a' <;>
    simp only [Sum.inl.injEq, Prod.mk.injEq, and_true, reduceCtorEq, and_false] at a a'
    rw [a] at a'
    simp [Fin.ext_iff] at a'
    omega

/-- The used fingers of one block are in different pairs. -/
theorem blockSide_fst_ne (ξ : RowBlock ε F) :
    ∀ k ∈ blockFingers ε F ξ, ∀ l ∈ blockFingers ε F ξ, k ≠ l →
      (blockSide ε F ξ k).1 ≠ (blockSide ε F ξ l).1 := by
  have main : ∀ k ∈ blockFingers ε F ξ, ∀ l ∈ blockFingers ε F ξ, ∀ c,
      blockSide ε F ξ k = (c, true) → blockSide ε F ξ l = (c, false) → False := by
    intro k hk l hl c ek el
    have a := sideKey_blockSide ε F hK hk
    have a' := sideKey_blockSide ε F hK hl
    rw [ek] at a
    rw [el] at a'
    obtain (e | _ | _) | (e | _ | _) := c
    · have hv := fst_eq_blockVertex ε F hk a.symm
      have hv' := fst_eq_blockVertex ε F hl a'.symm
      exact e.2.1.1 (hv'.trans hv.symm)
    · exact fingerKey_ne_opposite ε F hk hl a.symm a'.symm
    · exact fingerKey_ne_opposite ε F hk hl a.symm a'.symm
    · have hv := fst_eq_blockVertex ε F hk a.symm
      have hv' := fst_eq_blockVertex ε F hl a'.symm
      exact e.2.1.1 (hv.trans hv'.symm)
    · exact fingerKey_ne_opposite ε F hk hl a.symm a'.symm
    · exact fingerKey_ne_opposite ε F hk hl a.symm a'.symm
  intro k hk l hl hkl hc
  by_cases hb : (blockSide ε F ξ k).2 = (blockSide ε F ξ l).2
  · exact hkl (congrArg Prod.snd ((existsUnique_blockSide ε F hK _).unique
      (y₁ := (ξ, k)) (y₂ := (ξ, l)) ⟨hk, rfl⟩ ⟨hl, (Prod.ext hc hb).symm⟩))
  · rcases hkk : blockSide ε F ξ k with ⟨c, b⟩
    rcases hll : blockSide ε F ξ l with ⟨c', b'⟩
    rw [hkk, hll] at hb hc
    obtain rfl : c = c' := hc
    cases b <;> cases b'
    · exact hb rfl
    · exact main l hl k hk c hll hkk
    · exact main k hk l hl c hkk hll
    · exact hb rfl

end Canon.ShadowRow
