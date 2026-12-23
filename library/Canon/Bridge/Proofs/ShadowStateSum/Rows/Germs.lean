import Canon.Bridge.Proofs.ShadowStateSum.Rows.Blocks
import Canon.Bridge.Proofs.ShadowStateSum.Rows.LinkWalk
import Canon.Bridge.Proofs.ShadowStateSum.Rows.StepFacts

/-!
# Germs and edges in the row of a triangulated shadow

Each germ is numbered at the core of its vertex, its listing at the edge is a permutation and its
steps put on exactly its sectors.  The sides of the pair of an edge are told apart by their ends.

## Main definitions

* `Canon.ShadowRow.IsNode`: a pair of points spanning an edge at a node of the link of the first.
* `Canon.ShadowRow.sideKey`: a side as what is at a finger.
* `Canon.ShadowRow.innerFinger`, `Canon.ShadowRow.outerFinger`: the fingers of a step.

## Main results

* `Canon.ShadowRow.exists_core_germ`: germs at cores.
* `Canon.ShadowRow.sideKey_edgeSide`: edges at sides.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame)

/-- The two points span an edge. -/
def IsNode (T : SimplicialComplex ℝ E) (v y : E) : Prop :=
  T.IsSingularEdge v y ∨ IsRegularEdge T v y

/-- A side as what is at a finger: the edge from the vertex at a pair of an edge. -/
def sideKey : RowJoint ε F × Bool → (RowJoint ε F × Bool) ⊕ (E × E)
  | (.inl (.edge e), b) => .inr (cond b (e.1.2, e.1.1) e.1)
  | (.inr (.edge e), b) => .inr (cond b e.1 (e.1.2, e.1.1))
  | x => .inl x

/-- The finger of a step towards the core. -/
def innerFinger (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length) : Fin 5 :=
  if (germSteps ε F g.1.1 g.1.2).get j = .mid then 2 else 0

/-- The finger of a step towards the edge. -/
def outerFinger (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length) : Fin 5 :=
  if (germSteps ε F g.1.1 g.1.2).get j = .mid then 0 else 1

/-- The edge of a singular germ has its side. -/
theorem sideKey_edgeSide_singular {v y : E} (h : T.IsSingularEdge v y) (d : RowJoint ε F × Bool) :
    sideKey ε F (edgeSide ε F v y d) = .inr (v, y) := by
  unfold edgeSide
  by_cases hf : F.isFirst v y
  · rw [dif_pos ⟨h, hf⟩]
    rfl
  · rw [dif_neg fun c ↦ hf c.2, dif_pos ⟨isSingularEdge_swap h,
      not_not.1 fun c ↦ hf ((F.isFirst_spec v y h).2 c)⟩]
    rfl

/-- The edge of a node has its side. -/
theorem sideKey_edgeSide {v y : E} (h : IsNode T v y) (d : RowJoint ε F × Bool) :
    sideKey ε F (edgeSide ε F v y d) = .inr (v, y) := by
  rcases h with h | h
  · exact sideKey_edgeSide_singular ε F h d
  · unfold edgeSide
    rw [dif_neg fun c ↦ h.2.2 c.1, dif_neg fun c ↦ h.swap.2.2 c.1]
    by_cases hlt : WellOrderingRel v y
    · rw [dif_pos ⟨h, hlt⟩]
      rfl
    · rw [dif_neg fun c ↦ hlt c.2, dif_pos ⟨h.swap,
        ((trichotomous_of WellOrderingRel v y).resolve_left hlt).resolve_left h.1⟩]
      rfl

/-- A side of a pair within a vertex is its own key, one of an edge has a node. -/
theorem sideKey_cases (x : RowJoint ε F × Bool) :
    sideKey ε F x = .inl x ∨ ∃ v y, sideKey ε F x = .inr (v, y) ∧ IsNode T v y := by
  obtain ⟨(e | _ | _) | (e | _ | _), b⟩ := x
  · refine .inr ?_
    cases b
    · exact ⟨_, _, rfl, .inl e.2.1⟩
    · exact ⟨_, _, rfl, .inl (isSingularEdge_swap e.2.1)⟩
  · exact .inl rfl
  · exact .inl rfl
  · refine .inr ?_
    cases b
    · exact ⟨_, _, rfl, .inr e.2.1.swap⟩
    · exact ⟨_, _, rfl, .inr e.2.1⟩
  · exact .inl rfl
  · exact .inl rfl

/-- A side is known by its key. -/
theorem sideKey_injective : Function.Injective (sideKey ε F) := by
  intro x x' h
  have key : ∀ z, Sum.elim id (fun p : E × E ↦ edgeSide ε F p.1 p.2 x) (sideKey ε F z) = z := by
    rintro ⟨(e | _ | _) | (e | _ | _), b⟩ <;> try rfl
    all_goals obtain ⟨⟨v, y⟩, h, hlt⟩ := e
    all_goals cases b <;> dsimp only [sideKey, cond, Sum.elim_inr] <;> unfold edgeSide
    · rw [dif_pos ⟨h, hlt⟩]
    · rw [dif_neg fun c ↦ (F.isFirst_spec v y h).1 hlt c.2, dif_pos ⟨h, hlt⟩]
    · rw [dif_neg fun c ↦ h.swap.2.2 c.1, dif_neg fun c ↦ h.2.2 c.1,
        dif_neg fun c ↦ asymm (r := WellOrderingRel) hlt c.2, dif_pos ⟨h, hlt⟩]
    · rw [dif_neg fun c ↦ h.2.2 c.1, dif_neg fun c ↦ h.swap.2.2 c.1, dif_pos ⟨h, hlt⟩]
  exact (key x).symm.trans ((congrArg _ h).trans (key x'))

/-- The listing at the edge is a permutation. -/
theorem bijective_edgeOrder (g : Germ T) : Function.Bijective (edgeOrder F g.1.1 g.1.2) := by
  unfold edgeOrder
  split_ifs
  · exact Function.bijective_id
  obtain ⟨hi, hr⟩ := F.side_spec _ _ g.2
  obtain ⟨hi', hr'⟩ := F.side_spec _ _ (isSingularEdge_swap g.2)
  have hmem : ∀ k, F.side g.1.2 g.1.1 k ∈ Set.range (F.side g.1.1 g.1.2) := fun k ↦ by
    obtain ⟨h₁, h₂, h₃, hf⟩ := isOrderedFace_triple.1 ((hr' _).2 ⟨k, rfl⟩)
    exact (hr _).1 (isOrderedFace_triple.2 ⟨h₁.symm, h₃, h₂, by rwa [Finset.insert_comm]⟩)
  refine Finite.injective_iff_bijective.1 fun a b h ↦ ?_
  have h' := congrArg (F.side g.1.1 g.1.2) h
  rw [Function.invFun_eq (hmem _), Function.invFun_eq (hmem _)] at h'
  exact Fin.rev_injective (hi' h')

/-- The side listed at a place of the edge. -/
theorem side_edgeOrder (g : Germ T) (h : ¬F.isFirst g.1.1 g.1.2) (k : Fin 3) :
    F.side g.1.1 g.1.2 (edgeOrder F g.1.1 g.1.2 k) = F.side g.1.2 g.1.1 k.rev := by
  rw [edgeOrder, if_neg h]
  obtain ⟨h₁, h₂, h₃, hf⟩ := isOrderedFace_triple.1
    (F.isOrderedFace_side (isSingularEdge_swap g.2) k.rev)
  exact Function.invFun_eq (((F.side_spec _ _ g.2).2 _).1
    (isOrderedFace_triple.2 ⟨h₁.symm, h₃, h₂, by rwa [Finset.insert_comm]⟩))

/-- The sector of a step of a sector. -/
theorem hasSector_of_get_mid (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length)
    (h : (germSteps ε F g.1.1 g.1.2).get j = .mid) :
    HasSector ε F g.1.1 g.1.2 ((stateAt ε F g.1.1 g.1.2 (j + 1)).order 0) := by
  classical
  exact of_decide_eq_true (midStep_spec _ _ (bijective_edgeOrder F g) j h).2.2.1

/-- A step of a sector is inside the list. -/
theorem get_mid_bounds (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length)
    (h : (germSteps ε F g.1.1 g.1.2).get j = .mid) :
    0 < (j : ℕ) ∧ (j : ℕ) + 1 < (germSteps ε F g.1.1 g.1.2).length := by
  classical
  obtain ⟨h₁, h₂, -⟩ := midStep_spec _ _ (bijective_edgeOrder F g) j h
  exact ⟨h₁, h₂⟩

/-- Each sector has its step. -/
theorem existsUnique_step_of_hasSector (g : Germ T) {i : Fin 3}
    (h : HasSector ε F g.1.1 g.1.2 i) :
    ∃! j : Fin (germSteps ε F g.1.1 g.1.2).length, (germSteps ε F g.1.1 g.1.2).get j = .mid ∧
      (stateAt ε F g.1.1 g.1.2 (j + 1)).order 0 = i := by
  classical
  exact existsUnique_midStep _ _ (bijective_edgeOrder F g) i (decide_eq_true h)

variable (hK : IsSpineComplex T)
include hK

/-- A singular vertex has valence two or four. -/
theorem ncard_branches (g : Germ T) :
    (T.branches g.1.1).ncard = 2 ∨ (T.branches g.1.1).ncard = 4 := by
  obtain ⟨t, ht, htc, hvt, -⟩ := Set.encard_pos.1 (lt_of_lt_of_le (by norm_num) g.2.2)
  obtain ⟨n, hn⟩ := hK.link g.1.1
    (T.down_closed ht (Finset.singleton_subset_iff.2 hvt) (Finset.singleton_nonempty _))
  rw [branches_eq hK.finite hK g.1.1, Set.ncard_coe_finset, hn.card_branch]
  rcases hn.count with h | h | h
  · have hx := (isSingularEdge_iff hK.finite hK).1 g.2
    rw [Finset.card_eq_zero.1 (hn.card_branch.trans h)] at hx
    simp at hx
  · exact .inl h
  · exact .inr h

omit hK in
/-- The germs of a vertex of valence two are different. -/
theorem pairGerm_injective (v : PairVertex T) : Function.Injective (v.germ F) := fun _ _ h ↦
  injective_of_range_ncard _ (F.pair_spec v.1 v.2).1 v.2
    (congrArg (fun g : Germ T ↦ g.1.2) h)

omit hK in
/-- The germs of a true vertex are different. -/
theorem trueGerm_injective (v : TrueVertex T) : Function.Injective (v.germ F) := fun _ _ h ↦
  injective_of_range_ncard _ (F.quad_spec v.1 v.2).1 v.2
    (congrArg (fun g : Germ T ↦ g.1.2) h)

/-- A germ is numbered at the core of its vertex. -/
theorem exists_core_germ (g : Germ T) :
    (∃ (v : PairVertex T) (i : Fin 2), v.germ F i = g) ∨
      ∃ (v : TrueVertex T) (p : Fin 4), v.germ F p = g := by
  rcases ncard_branches hK g with h | h
  · obtain ⟨i, hi⟩ := (F.pair_spec g.1.1 h).1.symm.subset g.2
    exact .inl ⟨⟨g.1.1, h⟩, i, Subtype.ext (Prod.ext rfl hi)⟩
  · obtain ⟨p, hp⟩ := (F.quad_spec g.1.1 h).1.symm.subset g.2
    exact .inr ⟨⟨g.1.1, h⟩, p, Subtype.ext (Prod.ext rfl hp)⟩

/-- The leg at which a sector starts is positive, and the walk from it is known. -/
theorem sector_node (s : Sector ε F) {k : ℕ} (h₁ : 1 ≤ k)
    (h₂ : k ≤ sectorLength ε s.1.1.1.1 (sectorStart ε F s)) :
    IsRegularEdge T s.1.1.1.1
      (chainPoint ε s.1.1.1.1 s.1.1.1.2 (sectorStart ε F s) k) :=
  (chainPoint_spec ε hK s.1.1.2 s.2.1 h₂).2 h₁

omit hK in
/-- The walk round a vertex off the singular graph from its start. -/
theorem chainPoint_disc (v : E) (k : ℕ) :
    chainPoint ε v (discStart T v) (nextPoint ε v (discStart T v)) k =
      (nextPoint ε v)^[k] (discStart T v) := by
  cases k with
  | zero => rfl
  | succ k => exact (Function.iterate_succ_apply _ _ _).symm

/-- The nodes of the cycle of a vertex off the singular graph. -/
theorem disc_node (v : DiscVertex T) (k : ℕ) :
    IsRegularEdge T v.1
      (chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) k) := by
  rw [chainPoint_disc]
  exact isRegularEdge_iterate_discStart ε hK v.2.1 v.2.2 k

/-- The sector of a node of a singular vertex. -/
theorem exists_sector_node {v z : E} (hv : (T.branches v).Nonempty) (hz : IsRegularEdge T v z) :
    ∃ (s : Sector ε F) (k : ℕ), s.1.1.1.1 = v ∧ 1 ≤ k ∧
      k ≤ sectorLength ε v (sectorStart ε F s) ∧
      chainPoint ε v s.1.1.1.2 (sectorStart ε F s) k = z := by
  obtain ⟨x, y, k, hx, hy, h₁, h₂, h₃⟩ := exists_chainPoint_eq ε hK hv hz
  obtain ⟨i, rfl⟩ := ((F.side_spec v x hx).2 y).1 (isOrderedFace_of_eq_one ε hy)
  exact ⟨⟨(⟨(v, x), hx⟩, i), hy, lt_of_lt_of_le (Nat.succ_pos 0) (h₁.trans h₂)⟩, k, rfl, h₁,
    h₂, h₃⟩

/-- A node lies in one sector at one place. -/
theorem sector_node_inj {s s' : Sector ε F} {k k' : ℕ} (hv : s.1.1.1.1 = s'.1.1.1.1) (h₁ : 1 ≤ k)
    (h₂ : k ≤ sectorLength ε s.1.1.1.1 (sectorStart ε F s)) (h₁' : 1 ≤ k')
    (h₂' : k' ≤ sectorLength ε s'.1.1.1.1 (sectorStart ε F s'))
    (e : chainPoint ε s.1.1.1.1 s.1.1.1.2 (sectorStart ε F s) k =
      chainPoint ε s'.1.1.1.1 s'.1.1.1.2 (sectorStart ε F s') k') : s = s' ∧ k = k' := by
  obtain ⟨⟨⟨⟨v, x⟩, hx⟩, i⟩, hs⟩ := s
  obtain ⟨⟨⟨⟨v', x'⟩, hx'⟩, i'⟩, hs'⟩ := s'
  obtain rfl : v = v' := hv
  obtain ⟨rfl, hy, rfl⟩ := chainPoint_inj ε hK hx hs.1 hx' hs'.1 ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩ e
  obtain rfl := (F.side_spec v x hx).1 hy
  exact ⟨rfl, rfl⟩

/-- A node lies at one place of a cycle. -/
theorem disc_node_inj (v : DiscVertex T) {k k' : ℕ} (h₁ : 1 ≤ k) (h₂ : k ≤ discLength ε v.1)
    (h₁' : 1 ≤ k') (h₂' : k' ≤ discLength ε v.1)
    (e : chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) k =
      chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) k') : k = k' := by
  have h3 := three_le_discLength ε hK v.2.1 v.2.2
  have hp := isPeriodicPt_discStart (v := v.1) ε
  rw [chainPoint_disc, chainPoint_disc, ← hp.iterate_mod_apply k, ← hp.iterate_mod_apply k',
    Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (Nat.mod_lt k (show 0 < discLength ε v.1 by omega) : k % discLength ε v.1 < discLength ε v.1)
      (Nat.mod_lt k' (show 0 < discLength ε v.1 by omega) :
        k' % discLength ε v.1 < discLength ε v.1)] at e
  rcases h₂.eq_or_lt with h | h <;> rcases h₂'.eq_or_lt with h' | h'
  · omega
  · rw [h, Nat.mod_self, Nat.mod_eq_of_lt h'] at e; omega
  · rw [h', Nat.mod_self, Nat.mod_eq_of_lt h] at e; omega
  · rwa [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at e

/-- A node of a cycle has its place. -/
theorem exists_disc_node (v : DiscVertex T) {z : E} (hz : IsRegularEdge T v.1 z) :
    ∃ k, 1 ≤ k ∧ k ≤ discLength ε v.1 ∧
      chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) k = z := by
  obtain ⟨n, hn, rfl⟩ := exists_iterate_discStart ε hK v.2.1 v.2.2 hz
  have h3 := three_le_discLength ε hK v.2.1 v.2.2
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact ⟨discLength ε v.1, by omega, le_rfl, by
      rw [chainPoint_disc]; exact isPeriodicPt_discStart (v := v.1) ε⟩
  · exact ⟨n, h, hn.le, chainPoint_disc ε v.1 n⟩

end Canon.ShadowRow
