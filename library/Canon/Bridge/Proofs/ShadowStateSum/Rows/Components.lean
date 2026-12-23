import Canon.Bridge.Proofs.ShadowStateSum.Rows.Arcs
import Canon.Bridge.Proofs.ShadowStateSum.Rows.EdgeSlots
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Finite

/-!
# The components of the row are the triangles

Every used strand is joined to one at an edge.  At a vertex the used ends of arcs in one component
are paired by the arcs and, within the vertex, by the pairs, so evenly many of them are at edges:
the two strands of a triangle at the two edges of a corner are joined.  So the strands of a
triangle form one component.

## Main definitions

* `Canon.ShadowRow.Joined`: strands joined by an arc of the row.
* `Canon.ShadowRow.ReachesEdge`: a strand is joined to one at an edge.
* `Canon.ShadowRow.IsUsedEnd`, `Canon.ShadowRow.endSlot`: used ends and their strands.

## Main results

* `Canon.ShadowRow.reachesEdge`: all strands reach edges.
* `Canon.ShadowRow.eqvGen_corner`: corners are joined.
* `Canon.ShadowRow.eqvGen_of_label`: one component for each triangle.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

/-- A finite set with an involution without fixed points has evenly many members. -/
theorem even_card_of_involution {α : Type*} {s : Finset α} (g : ∀ a ∈ s, α)
    (hne : ∀ a ha, g a ha ≠ a) (hmem : ∀ a ha, g a ha ∈ s)
    (hinv : ∀ a ha, g (g a ha) (hmem a ha) = a) : Even s.card := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  have := Finset.sum_involution (f := fun _ ↦ (1 : ZMod 2)) g (fun _ _ ↦ by decide)
    (fun a ha _ ↦ hne a ha) hmem hinv
  simpa using this

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]

/-- Strands joined by an arc of the row. -/
abbrev Joined : RowJoint ε F × Fin 4 → RowJoint ε F × Fin 4 → Prop :=
  SlotsJoined (blockPattern ε F) (blockFingers ε F) (blockSide ε F) (jointSlots ε F)

/-- The finger and strand of an end are used. -/
def IsUsedEnd (ξ : RowBlock ε F) (p : Fin 5 × Fin 4) : Prop :=
  p.1 ∈ blockFingers ε F ξ ∧ IsSideSlot ε F (blockSide ε F ξ p.1) p.2

/-- The strand of a pair at an end. -/
def endSlot (ξ : RowBlock ε F) (p : Fin 5 × Fin 4) : RowJoint ε F × Fin 4 :=
  pairSlot (blockSide ε F ξ p.1) p.2

/-- The end of an arc and whether it is its finish, at a slot of a block. -/
def arcEnd (ξ : RowBlock ε F) : Fin 10 × Bool ≃ Fin 5 × Fin 4 :=
  Equiv.ofBijective _ (blockShape ε F ξ).pattern.bijective_endAt

/-- The other end of the arc at an end. -/
def otherEnd (ξ : RowBlock ε F) (p : Fin 5 × Fin 4) : Fin 5 × Fin 4 :=
  (blockShape ε F ξ).pattern.endAt ((arcEnd ε F ξ).symm p).1 (!((arcEnd ε F ξ).symm p).2)

omit [Nonempty (Triangle T)] in
theorem otherEnd_otherEnd (ξ : RowBlock ε F) (p : Fin 5 × Fin 4) :
    otherEnd ε F ξ (otherEnd ε F ξ p) = p := by
  obtain ⟨⟨j, e⟩, rfl⟩ := (arcEnd ε F ξ).surjective p
  have h : ∀ e', (blockShape ε F ξ).pattern.endAt j e' = arcEnd ε F ξ (j, e') := fun _ ↦ rfl
  simp [otherEnd, h]

omit [Nonempty (Triangle T)] in
theorem otherEnd_fst_ne (ξ : RowBlock ε F) (p : Fin 5 × Fin 4) :
    (otherEnd ε F ξ p).1 ≠ p.1 := by
  obtain ⟨⟨j, e⟩, rfl⟩ := (arcEnd ε F ξ).surjective p
  simp only [otherEnd, Equiv.symm_apply_apply]
  have := (blockShape ε F ξ).pattern.finger_ne j
  cases e
  · exact this.symm
  · exact this

variable (hK : IsSpineComplex T)
include hK

/-- An end is used if and only if it ends one of the used arcs. -/
theorem isUsedEnd_arcEnd (ξ : RowBlock ε F) (j : Fin 10) (e : Bool) :
    IsUsedEnd ε F ξ ((blockShape ε F ξ).pattern.endAt j e) ↔
      (j : ℕ) < (blockShape ε F ξ).arcCount := by
  rw [← RowShape.mem_strands_iff]
  exact ⟨fun h ↦ ⟨h.1, (isSideSlot_blockSide ε F hK h.1 _).1 h.2⟩,
    fun h ↦ ⟨h.1, (isSideSlot_blockSide ε F hK h.1 _).2 h.2⟩⟩

/-- The other end of a used arc is used and joined to the first. -/
theorem otherEnd_spec {ξ : RowBlock ε F} {p : Fin 5 × Fin 4} (h : IsUsedEnd ε F ξ p) :
    IsUsedEnd ε F ξ (otherEnd ε F ξ p) ∧
      Relation.EqvGen (Joined ε F) (endSlot ε F ξ p) (endSlot ε F ξ (otherEnd ε F ξ p)) := by
  obtain ⟨⟨j, e⟩, rfl⟩ := (arcEnd ε F ξ).surjective p
  have hp : arcEnd ε F ξ (j, e) = (blockShape ε F ξ).pattern.endAt j e := rfl
  simp only [otherEnd, Equiv.symm_apply_apply]
  rw [hp] at h ⊢
  have hj := (isUsedEnd_arcEnd ε F hK ξ j e).1 h
  have hu := fun e' ↦ (isUsedEnd_arcEnd ε F hK ξ j e').2 hj
  refine ⟨hu _, ?_⟩
  have J : Joined ε F
      (endSlot ε F ξ ((blockShape ε F ξ).pattern.endAt j (xor false (arcStrand ε F ξ j).2)))
      (endSlot ε F ξ ((blockShape ε F ξ).pattern.endAt j (xor true (arcStrand ε F ξ j).2))) :=
    ⟨ξ, j, fun e' ↦ hu (xor e' (arcStrand ε F ξ j).2), rfl, rfl⟩
  have J' := Relation.EqvGen.rel _ _ J
  cases e <;> cases hb : (arcStrand ε F ξ j).2 <;> rw [hb] at J' <;>
    first | exact J' | exact Relation.EqvGen.symm _ _ J'

/-- Joined strands have one triangle. -/
theorem label_eq_of_joined {a b : RowJoint ε F × Fin 4}
    (h : Relation.EqvGen (Joined ε F) a b) :
    (jointStrand ε F a.1 a.2).1 = (jointStrand ε F b.1 b.2).1 := by
  induction h with
  | rel a b h =>
    obtain ⟨ξ, j, hu, rfl, rfl⟩ := h
    have hj := (isUsedEnd_arcEnd ε F hK ξ j (xor false (arcStrand ε F ξ j).2)).1 (hu false)
    have key : ∀ e, (sideStrand ε F (blockSide ε F ξ ((blockShape ε F ξ).pattern.endAt j e).1)
        ((blockShape ε F ξ).pattern.endAt j e).2).1 = (arcStrand ε F ξ j).1 := fun e ↦ by
      rw [sideStrand_endAt ε F hK ξ hj]
      cases e <;> rfl
    exact (key _).trans (key _).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

omit hK in
/-- A strand is joined to one at an edge. -/
def ReachesEdge (a : RowJoint ε F × Fin 4) : Prop :=
  ∃ (v y : E) (x : RowJoint ε F × Bool) (m : Fin 4), IsNode T v y ∧ sideKey ε F x = .inr (v, y) ∧
    IsSideSlot ε F x m ∧ Relation.EqvGen (Joined ε F) a (pairSlot x m)

omit hK in
/-- All strands of a pair reach edges. -/
def JointReaches (c : RowJoint ε F) : Prop :=
  ∀ m ∈ jointSlots ε F c, ReachesEdge ε F (c, m)

/-- The strands at a finger reach edges if those at the other fingers of its block do. -/
theorem reachesEdge_of_fingers {ξ : RowBlock ε F} {p : Fin 5 × Fin 4} (hp : IsUsedEnd ε F ξ p)
    (h : ∀ l ∈ blockFingers ε F ξ, l ≠ p.1 → (∃ v y, fingerKey ε F ξ l = .inr (v, y)) ∨
      ∃ c b, fingerKey ε F ξ l = .inl (c, b) ∧ JointReaches ε F c) :
    ReachesEdge ε F (endSlot ε F ξ p) := by
  obtain ⟨⟨hl, hm⟩, hj⟩ := otherEnd_spec ε F hK hp
  have hkey := sideKey_blockSide ε F hK hl
  rcases h _ hl (otherEnd_fst_ne ε F ξ p) with ⟨v, y, e⟩ | ⟨c, b, e, hc⟩
  · rw [e] at hkey
    have hn : IsNode T v y := by
      rcases sideKey_cases ε F (blockSide ε F ξ (otherEnd ε F ξ p).1) with h | ⟨v', y', h, hn⟩
      · simp [h] at hkey
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective (h.symm.trans hkey))
        exact hn
    exact ⟨v, y, _, _, hn, hkey, hm, hj⟩
  · have hside : blockSide ε F ξ (otherEnd ε F ξ p).1 = (c, b) := by
      simp [blockSide, e]
    have hs : (pairSlot (c, b) (otherEnd ε F ξ p).2).2 ∈ jointSlots ε F c := by
      rw [hside] at hm; exact hm
    obtain ⟨v, y, x, m, h₁, h₂, h₃, h₄⟩ := hc _ hs
    refine ⟨v, y, x, m, h₁, h₂, h₃, Relation.EqvGen.trans _ _ _ hj ?_⟩
    rw [endSlot, hside]
    exact h₄

/-- The strands of a pair at a finger reach edges if those of the other fingers' pairs do. -/
theorem jointReaches_of_finger {ξ : RowBlock ε F} {k : Fin 5} (hk : k ∈ blockFingers ε F ξ)
    {c : RowJoint ε F} {b : Bool} (e : fingerKey ε F ξ k = .inl (c, b))
    (h : ∀ l ∈ blockFingers ε F ξ, l ≠ k → (∃ v y, fingerKey ε F ξ l = .inr (v, y)) ∨
      ∃ c' b', fingerKey ε F ξ l = .inl (c', b') ∧ JointReaches ε F c') :
    JointReaches ε F c := by
  intro m hm
  have hside : blockSide ε F ξ k = (c, b) := by simp [blockSide, e]
  have := reachesEdge_of_fingers ε F hK (p := (k, if b then m else m.rev))
    ⟨hk, by rw [hside]; cases b <;> simpa [IsSideSlot, pairSlot] using hm⟩ h
  rw [endSlot, hside] at this
  cases b <;> simpa [pairSlot] using this

theorem jointReaches_sector (s : Sector ε F) :
    ∀ (n : ℕ) (h : n < sectorLength ε s.1.1.1.1 (sectorStart ε F s) - 1),
      JointReaches ε F (.inr (.sector s ⟨n, h⟩)) := by
  intro n
  induction n with
  | zero =>
    intro h
    refine jointReaches_of_finger ε F hK (ξ := .sector s ⟨0, h⟩) (k := 2) (b := false)
      (by simp [blockFingers, blockShape, RowShape.fingers])
      (by simp [fingerKey, show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide])
      fun l hl hne ↦ ?_
    rcases fingerKey_sector ε F hl with ⟨-, -, e⟩ | ⟨-, h', e⟩ | ⟨-, e⟩ | ⟨hl', -⟩
    · exact .inl ⟨_, _, e⟩
    · exact absurd h' (lt_irrefl 0)
    · exact .inl ⟨_, _, e⟩
    · exact absurd hl' hne
  | succ n ih =>
    intro h
    refine jointReaches_of_finger ε F hK (ξ := .sector s ⟨n + 1, h⟩) (k := 2) (b := false)
      (by simp [blockFingers, blockShape, RowShape.fingers])
      (by simp [fingerKey, show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide])
      fun l hl hne ↦ ?_
    rcases fingerKey_sector ε F hl with ⟨-, -, e⟩ | ⟨-, h', e⟩ | ⟨-, e⟩ | ⟨hl', -⟩
    · exact .inl ⟨_, _, e⟩
    · exact .inr ⟨_, _, e, by simpa using ih (by omega)⟩
    · exact .inl ⟨_, _, e⟩
    · exact absurd hl' hne

theorem jointReaches_disc (v : DiscVertex T) :
    ∀ (n : ℕ) (h : n < discLength ε v.1 - 3), JointReaches ε F (.inr (.disc v ⟨n, h⟩)) := by
  intro n
  induction n with
  | zero =>
    intro h
    refine jointReaches_of_finger ε F hK (ξ := .disc v ⟨0, by omega⟩) (k := 2) (b := false)
      (by simp [blockFingers, blockShape, RowShape.fingers])
      (by simp [fingerKey, h, show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide])
      fun l hl hne ↦ ?_
    rcases fingerKey_disc ε F hl with
      ⟨-, -, e⟩ | ⟨-, h', e⟩ | ⟨-, e⟩ | ⟨hl', -⟩ | ⟨hl', -⟩
    · exact .inl ⟨_, _, e⟩
    · exact absurd h' (lt_irrefl 0)
    · exact .inl ⟨_, _, e⟩
    all_goals exact absurd hl' hne
  | succ n ih =>
    intro h
    refine jointReaches_of_finger ε F hK (ξ := .disc v ⟨n + 1, by omega⟩) (k := 2) (b := false)
      (by simp [blockFingers, blockShape, RowShape.fingers])
      (by simp [fingerKey, h, show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide])
      fun l hl hne ↦ ?_
    rcases fingerKey_disc ε F hl with
      ⟨-, -, e⟩ | ⟨-, h', e⟩ | ⟨-, e⟩ | ⟨hl', -⟩ | ⟨hl', -⟩
    · exact .inl ⟨_, _, e⟩
    · exact .inr ⟨_, _, e, by simpa using ih (by omega)⟩
    · exact .inl ⟨_, _, e⟩
    all_goals exact absurd hl' hne

theorem jointReaches_step (g : Germ T) :
    ∀ (d : ℕ) (j : Fin (germSteps ε F g.1.1 g.1.2).length),
      (germSteps ε F g.1.1 g.1.2).length - j = d → JointReaches ε F (.inl (.step g j)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j hd
    obtain ⟨⟨ξ, k⟩, ⟨hk, e⟩, huniq⟩ := existsUnique_fingerKey_step ε F g j
    have hw : innerFinger ε F g j ∈ blockFingers ε F (.step g j) ∧
        fingerKey ε F (.step g j) (innerFinger ε F g j) = .inl (.inl (.step g j), true) := by
      rw [blockFingers_step]
      by_cases hm : (germSteps ε F g.1.1 g.1.2).get j = .mid <;>
        simp [-List.get_eq_getElem, fingerKey, innerFinger, hm,
          show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq (.step g j, innerFinger ε F g j) hw).symm
    refine jointReaches_of_finger ε F hK hk e fun l hl hne ↦ ?_
    rcases fingerKey_step ε F hl with ⟨hl', -⟩ | ⟨-, ⟨h, e'⟩ | ⟨h, e'⟩⟩ | ⟨hm, -, e'⟩
    · exact absurd hl' hne
    · exact .inr ⟨_, _, e', ih _ (by simp only; omega) _ rfl⟩
    · exact .inl ⟨_, _, e'⟩
    · rcases sectorKey_cases ε F g (hasSector_of_get_mid ε F g j hm) with ⟨h, b⟩ | ⟨-, b⟩
      · exact .inr ⟨_, _, e'.trans (b (Nat.sub_lt_sub_left h Nat.one_lt_two)),
          jointReaches_sector ε F hK _ _ _⟩
      · exact .inl ⟨_, _, e'.trans b⟩

/-- **Every strand is joined to one at an edge.** -/
theorem reachesEdge (c : RowJoint ε F) : JointReaches ε F c := by
  obtain (e | ⟨g, j⟩ | ⟨v, s⟩) | (e | ⟨s, i⟩ | ⟨v, i⟩) := c
  · intro m hm
    exact ⟨e.1.2, e.1.1, (.inl (.edge e), true), m, .inl (isSingularEdge_swap e.2.1), rfl, hm,
      .refl _⟩
  · exact jointReaches_step ε F hK g _ j rfl
  · refine jointReaches_of_finger ε F hK (ξ := .trueCore v (cond s 2 0)) (k := 1) (b := true)
      (by cases s <;> simp [blockFingers, blockShape, RowShape.fingers])
      (by cases s <;> simp [fingerKey]) fun l hl hne ↦ ?_
    rcases fingerKey_trueCore ε F hl with ⟨hp, -, -⟩ | ⟨-, hl', -⟩ | ⟨p, -, e⟩
    · cases s <;> simp at hp
    · exact absurd hl' hne
    · exact .inr ⟨_, _, e, jointReaches_step ε F hK _ _ _ rfl⟩
  · intro m hm
    exact ⟨e.1.1, e.1.2, (.inr (.edge e), true), m, .inr e.2.1, rfl, hm, .refl _⟩
  · exact jointReaches_sector ε F hK s _ i.2
  · exact jointReaches_disc ε F hK v _ i.2

omit hK [Nonempty (Triangle T)] in
/-- The vertex of a pair within a vertex. -/
def jointVertex : RowJoint ε F → E
  | .inl (.edge e) => e.1.1
  | .inl (.step g _) => g.1.1
  | .inl (.core v _) => v.1
  | .inr (.edge e) => e.1.1
  | .inr (.sector s _) => s.1.1.1.1
  | .inr (.disc v _) => v.1

omit hK [Nonempty (Triangle T)] in
/-- Both sides of a pair within a vertex are at blocks of that vertex. -/
theorem blockVertex_eq {ξ : RowBlock ε F} {k : Fin 5} (hk : k ∈ blockFingers ε F ξ)
    {c : RowJoint ε F} {b : Bool} (e : fingerKey ε F ξ k = .inl (c, b)) :
    blockVertex ε F ξ = jointVertex ε F c := by
  cases ξ with
  | pairCore w =>
    simp only [fingerKey, coreSide, Sum.inl.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    rfl
  | trueCore w part =>
    rcases fingerKey_trueCore ε F hk with ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨p, -, e'⟩ <;>
    · rw [e] at e'
      simp only [coreSide, Sum.inl.injEq, Prod.mk.injEq] at e'
      obtain ⟨rfl, -⟩ := e'
      rfl
  | step g j =>
    rcases fingerKey_step ε F hk with ⟨-, e'⟩ | ⟨-, ⟨h, e'⟩ | ⟨h, e'⟩⟩ | ⟨hm, -, e'⟩
    · rw [e] at e'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inl_injective e')
      rfl
    · rw [e] at e'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inl_injective e')
      rfl
    · simp [e] at e'
    · rcases sectorKey_cases ε F g (hasSector_of_get_mid ε F g j hm) with ⟨h, b⟩ | ⟨-, b⟩
      · rw [e, b (Nat.sub_lt_sub_left h Nat.one_lt_two)] at e'
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inl_injective e')
        rfl
      · simp [e, b] at e'
  | sector s i =>
    rcases fingerKey_sector ε F hk with ⟨-, -, e'⟩ | ⟨-, h, e'⟩ | ⟨-, e'⟩ | ⟨-, e'⟩
    all_goals first
      | (simp [e] at e'; done)
      | (rw [e] at e'
         obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inl_injective e')
         rfl)
  | disc w i =>
    rcases fingerKey_disc ε F hk with
      ⟨-, -, e'⟩ | ⟨-, h, e'⟩ | ⟨-, e'⟩ | ⟨-, h, e'⟩ | ⟨-, -, e'⟩
    all_goals first
      | (simp [e] at e'; done)
      | (rw [e] at e'
         obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inl_injective e')
         rfl)

omit hK [Nonempty (Triangle T)] in
/-- The same strand on the other side of its pair. -/
theorem pairSlot_rev (c : RowJoint ε F) (b : Bool) (m : Fin 4) :
    pairSlot (c, !b) m.rev = pairSlot (c, b) m := by
  cases b <;> simp [pairSlot]

/-- **The two strands of a triangle at the edges of a corner are joined.** -/
theorem eqvGen_corner {v a b : E} (h : T.IsOrderedFace ![v, a, b]) {xa xb : RowJoint ε F × Bool}
    (hxa : sideKey ε F xa = .inr (v, a)) (hxb : sideKey ε F xb = .inr (v, b)) {ma mb : Fin 4}
    (hma : IsSideSlot ε F xa ma) (hmb : IsSideSlot ε F xb mb)
    (ea : (sideStrand ε F xa ma).1 = toTriangle {v, a, b})
    (eb : (sideStrand ε F xb mb).1 = toTriangle {v, a, b}) :
    Relation.EqvGen (Joined ε F) (pairSlot xa ma) (pairSlot xb mb) := by
  classical
  have := finite_rowBlock ε F hK
  let _ := Fintype.ofFinite (RowBlock ε F)
  let S : Finset (RowBlock ε F × (Fin 5 × Fin 4)) := Finset.univ.filter fun u ↦
    blockVertex ε F u.1 = v ∧ IsUsedEnd ε F u.1 u.2 ∧
      Relation.EqvGen (Joined ε F) (pairSlot xa ma) (endSlot ε F u.1 u.2)
  let edgeEnd : RowBlock ε F × (Fin 5 × Fin 4) → Prop := fun u ↦
    ∃ p, fingerKey ε F u.1 u.2.1 = .inr p
  have hS : ∀ {u}, u ∈ S ↔ blockVertex ε F u.1 = v ∧ IsUsedEnd ε F u.1 u.2 ∧
      Relation.EqvGen (Joined ε F) (pairSlot xa ma) (endSlot ε F u.1 u.2) := fun {u} ↦ by
    simp [S]
  have hall : Even S.card := by
    refine even_card_of_involution (fun u _ ↦ (u.1, otherEnd ε F u.1 u.2)) (fun u _ hu ↦ ?_)
      (fun u hu ↦ ?_) fun u _ ↦ Prod.ext rfl (otherEnd_otherEnd ε F u.1 u.2)
    · exact otherEnd_fst_ne ε F u.1 u.2 (congrArg (fun w ↦ w.2.1) hu)
    · obtain ⟨h₁, h₂, h₃⟩ := hS.1 hu
      exact hS.2 ⟨h₁, (otherEnd_spec ε F hK h₂).1, h₃.trans _ _ _ (otherEnd_spec ε F hK h₂).2⟩
  let opp : RowBlock ε F × (Fin 5 × Fin 4) → RowBlock ε F × (Fin 5 × Fin 4) := fun u ↦
    let x := blockSide ε F u.1 u.2.1
    let q := (existsUnique_blockSide ε F hK (x.1, !x.2)).exists.choose
    (q.1, (q.2, u.2.2.rev))
  have hopp : ∀ u, (opp u).2.1 ∈ blockFingers ε F (opp u).1 ∧
      blockSide ε F (opp u).1 (opp u).2.1 =
        ((blockSide ε F u.1 u.2.1).1, !(blockSide ε F u.1 u.2.1).2) := fun u ↦
    (existsUnique_blockSide ε F hK ((blockSide ε F u.1 u.2.1).1,
      !(blockSide ε F u.1 u.2.1).2)).exists.choose_spec
  have hint : Even (S.filter fun u ↦ ¬edgeEnd u).card := by
    refine even_card_of_involution (fun u _ ↦ opp u) (fun u _ hu ↦ ?_) (fun u hu ↦ ?_)
      (fun u hu ↦ ?_)
    · have := (hopp u).2
      rw [hu] at this
      exact absurd (congrArg Prod.snd this) (by simp)
    · obtain ⟨hu, hne⟩ := Finset.mem_filter.1 hu
      obtain ⟨h₁, ⟨hk, hm⟩, h₃⟩ := hS.1 hu
      obtain ⟨hk', hside⟩ := hopp u
      have hkey := sideKey_blockSide ε F hK hk
      have hkey' := sideKey_blockSide ε F hK hk'
      rcases hxk : fingerKey ε F u.1 u.2.1 with ⟨c, b⟩ | p
      · have hs : blockSide ε F u.1 u.2.1 = (c, b) := by simp [blockSide, hxk]
        rw [hs, hxk] at hkey
        rw [hside, hs] at hkey'
        have hkey'' : fingerKey ε F (opp u).1 (opp u).2.1 = .inl (c, !b) := by
          rw [← hkey']
          obtain (e | _ | _) | (e | _ | _) := c <;> first | rfl | simp [sideKey] at hkey
        refine Finset.mem_filter.2 ⟨hS.2 ⟨?_, ⟨hk', ?_⟩, ?_⟩, fun ⟨p, hp⟩ ↦ by simp [hp] at hkey''⟩
        · rw [blockVertex_eq ε F hk' hkey'', ← blockVertex_eq ε F hk hxk]
          exact h₁
        · rw [IsSideSlot, hside, hs]
          rw [IsSideSlot, hs] at hm
          exact (congrArg (fun q : RowJoint ε F × Fin 4 ↦ q.2 ∈ jointSlots ε F c)
            (pairSlot_rev ε F c b u.2.2)).mpr hm
        · rw [endSlot, hside, hs]
          rw [endSlot, hs] at h₃
          exact (congrArg (Relation.EqvGen (Joined ε F) (pairSlot xa ma))
            (pairSlot_rev ε F c b u.2.2)).mpr h₃
      · exact absurd ⟨p, hxk⟩ hne
    · obtain ⟨hu, -⟩ := Finset.mem_filter.1 hu
      have e := (existsUnique_blockSide ε F hK (blockSide ε F u.1 u.2.1)).unique
        (y₁ := ((opp (opp u)).1, (opp (opp u)).2.1)) (y₂ := (u.1, u.2.1))
        ⟨(hopp _).1, by rw [(hopp _).2, (hopp u).2, Bool.not_not]⟩
        ⟨(hS.1 hu).2.1.1, rfl⟩
      exact Prod.ext (congrArg Prod.fst e :)
        (Prod.ext (congrArg Prod.snd e :) (Fin.rev_rev u.2.2))
  have hedge : Even (S.filter edgeEnd).card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := S) edgeEnd
    rw [← hsum] at hall
    exact (Nat.even_add.1 hall).2 hint
  have hend : ∀ {y x m}, sideKey ε F x = .inr (v, y) → IsSideSlot ε F x m →
      ∃ u, blockVertex ε F u.1 = v ∧ IsUsedEnd ε F u.1 u.2 ∧ edgeEnd u ∧
        blockSide ε F u.1 u.2.1 = x ∧ u.2.2 = m := by
    intro y x m hx hm
    obtain ⟨⟨ξ, k⟩, ⟨hk, hs⟩, -⟩ := existsUnique_blockSide ε F hK x
    have e : fingerKey ε F ξ k = .inr (v, y) := by
      rw [← sideKey_blockSide ε F hK hk, hs, hx]
    exact ⟨(ξ, (k, m)), (fst_eq_blockVertex ε F hk e).symm, ⟨hk, hs.symm ▸ hm⟩, ⟨_, e⟩, hs, rfl⟩
  obtain ⟨ua, hva, hua, hea, hsa, hma'⟩ := hend hxa hma
  obtain ⟨ub, -, -, -, hsb, hmb'⟩ := hend hxb hmb
  have hmem : ua ∈ S.filter edgeEnd :=
    Finset.mem_filter.2 ⟨hS.2 ⟨hva, hua, by rw [endSlot, hsa, hma']; exact .refl _⟩, hea⟩
  obtain ⟨u, hu, hune⟩ := Finset.exists_mem_ne (s := S.filter edgeEnd) (by
    obtain ⟨r, hr⟩ := hedge
    have := Finset.card_pos.2 ⟨ua, hmem⟩
    omega) ua
  obtain ⟨hu, ⟨⟨v', y⟩, hy⟩⟩ := Finset.mem_filter.1 hu
  obtain ⟨hv, ⟨hk, hm⟩, hP⟩ := hS.1 hu
  obtain rfl : v' = v := (fst_eq_blockVertex ε F hk hy).trans hv
  have hkey := (sideKey_blockSide ε F hK hk).trans hy
  have hn : IsNode T v' y := by
    rcases sideKey_cases ε F (blockSide ε F u.1 u.2.1) with h | ⟨_, _, h, hn⟩
    · simp [h] at hkey
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective (h.symm.trans hkey))
      exact hn
  have hlab : (sideStrand ε F (blockSide ε F u.1 u.2.1) u.2.2).1 = toTriangle {v', a, b} :=
    ((label_eq_of_joined ε F hK hP).symm.trans ea :)
  have hedgeSide : ∀ {y' x}, IsNode T v' y' → sideKey ε F x = .inr (v', y') →
      edgeSide ε F v' y' x = x := fun hn' hx ↦
    sideKey_injective ε F ((sideKey_edgeSide ε F hn' _).trans hx.symm)
  have hxs := hedgeSide hn hkey
  obtain ⟨z, hz, hzl⟩ := exists_triangle_of_edgeSlot ε F hK hn (blockSide ε F u.1 u.2.1)
    (m := u.2.2) (by rwa [hxs])
  rw [hxs] at hzl
  have hset : ({v', y, z} : Finset E) = {v', a, b} := by
    rw [← val_toTriangle hz, ← val_toTriangle h]
    exact congrArg Subtype.val (hzl.symm.trans hlab)
  obtain ⟨hvy, -, -, -⟩ := isOrderedFace_triple.1 hz
  have hy' : y = a ∨ y = b := by
    have : y ∈ ({v', a, b} : Finset E) := hset ▸ by simp
    simpa [hvy.symm] using this
  rcases hy' with rfl | rfl
  · have hside : blockSide ε F u.1 u.2.1 = xa := sideKey_injective ε F (hkey.trans hxa.symm)
    refine absurd ?_ hune
    have e := (existsUnique_blockSide ε F hK xa).unique (y₁ := (u.1, u.2.1))
      (y₂ := (ua.1, ua.2.1)) ⟨hk, hside⟩ ⟨hua.1, hsa⟩
    refine Prod.ext (congrArg Prod.fst e :) (Prod.ext (congrArg Prod.snd e :) ?_)
    refine (existsUnique_edgeSlot ε F hK h xa).unique ?_ ?_ <;> rw [hedgeSide hn hxa]
    · exact ⟨hside ▸ hm, hside ▸ hlab⟩
    · exact ⟨hma'.symm ▸ hma, hma'.symm ▸ ea⟩
  · have hside : blockSide ε F u.1 u.2.1 = xb := sideKey_injective ε F (hkey.trans hxb.symm)
    have hf : T.IsOrderedFace ![v', y, a] := by
      obtain ⟨h₁, h₂, h₃, hf'⟩ := isOrderedFace_triple.1 h
      exact isOrderedFace_triple.2 ⟨h₂, h₁, h₃.symm, by rwa [Finset.pair_comm y a]⟩
    have hm' : u.2.2 = mb := by
      refine (existsUnique_edgeSlot ε F hK hf xb).unique ?_ ?_ <;> rw [hedgeSide hn hxb]
      · exact ⟨hside ▸ hm, by rw [Finset.pair_comm y a]; exact hside ▸ hlab⟩
      · exact ⟨hmb, by rw [Finset.pair_comm y a]; exact eb⟩
    rw [endSlot, hside, hm'] at hP
    exact hP

omit hK [Nonempty (Triangle T)] in
/-- The key of a side is at an edge only if that is a node. -/
theorem isNode_of_sideKey {x : RowJoint ε F × Bool} {v y : E} (h : sideKey ε F x = .inr (v, y)) :
    IsNode T v y := by
  rcases sideKey_cases ε F x with e | ⟨_, _, e, hn⟩
  · simp [h] at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective (e.symm.trans h))
    exact hn

omit hK [Nonempty (Triangle T)] in
/-- The opposite side of the pair of an edge has the edge backwards. -/
theorem sideKey_opposite {x : RowJoint ε F × Bool} {v y : E} (h : sideKey ε F x = .inr (v, y)) :
    sideKey ε F (x.1, !x.2) = .inr (y, v) := by
  obtain ⟨(e | _ | _) | (e | _ | _), b⟩ := x
  all_goals first
    | (simp [sideKey] at h; done)
    | (cases b <;> simp [sideKey, Prod.ext_iff] at h ⊢ <;> exact ⟨h.2, h.1⟩)

omit hK in
/-- A strand seen from the other side. -/
theorem opposite_spec {x : RowJoint ε F × Bool} {m : Fin 4} (hm : IsSideSlot ε F x m) :
    IsSideSlot ε F (x.1, !x.2) m.rev ∧ pairSlot (x.1, !x.2) m.rev = pairSlot x m ∧
      (sideStrand ε F (x.1, !x.2) m.rev).1 = (sideStrand ε F x m).1 := by
  obtain ⟨c, b⟩ := x
  exact ⟨(congrArg (fun q : RowJoint ε F × Fin 4 ↦ q.2 ∈ jointSlots ε F c)
    (pairSlot_rev ε F c b m)).mpr hm, pairSlot_rev ε F c b m,
    congrArg (fun q : RowJoint ε F × Fin 4 ↦ (jointStrand ε F c q.2).1) (pairSlot_rev ε F c b m)⟩

/-- A triangle has one strand at a side of an edge. -/
theorem slot_eq_of_sideKey {v y z : E} (hz : T.IsOrderedFace ![v, y, z])
    {x x' : RowJoint ε F × Bool} (hx : sideKey ε F x = .inr (v, y))
    (hx' : sideKey ε F x' = .inr (v, y)) {m m' : Fin 4} (hm : IsSideSlot ε F x m)
    (hm' : IsSideSlot ε F x' m') (hl : (sideStrand ε F x m).1 = toTriangle {v, y, z})
    (hl' : (sideStrand ε F x' m').1 = toTriangle {v, y, z}) :
    pairSlot x m = pairSlot x' m' := by
  obtain rfl := sideKey_injective ε F (hx.trans hx'.symm)
  have hxs := sideKey_injective ε F
    ((sideKey_edgeSide ε F (isNode_of_sideKey ε F hx) x).trans hx.symm)
  rw [(existsUnique_edgeSlot ε F hK hz x).unique (y₁ := m) (y₂ := m')
    (by rw [hxs]; exact ⟨hm, hl⟩) (by rw [hxs]; exact ⟨hm', hl'⟩)]

/-- The strands of a triangle at two of its edges are joined. -/
theorem eqvGen_edges {v y z : E} (hz : T.IsOrderedFace ![v, y, z]) {x : RowJoint ε F × Bool}
    (hx : sideKey ε F x = .inr (v, y)) {m : Fin 4} (hm : IsSideSlot ε F x m)
    (hl : (sideStrand ε F x m).1 = toTriangle {v, y, z}) {a c : E}
    (hac : a ∈ ({v, y, z} : Finset E)) (hca : c ∈ ({v, y, z} : Finset E))
    {x' : RowJoint ε F × Bool} (hx' : sideKey ε F x' = .inr (a, c)) {m' : Fin 4}
    (hm' : IsSideSlot ε F x' m') (hl' : (sideStrand ε F x' m').1 = toTriangle {v, y, z}) :
    Relation.EqvGen (Joined ε F) (pairSlot x m) (pairSlot x' m') := by
  obtain ⟨hm₀, hp₀, hl₀⟩ := opposite_spec ε F hm
  obtain ⟨hm₁, hp₁, hl₁⟩ := opposite_spec ε F hm'
  rw [hl] at hl₀
  rw [hl'] at hl₁
  obtain ⟨hvy, hvz, hyz, hf⟩ := isOrderedFace_triple.1 hz
  have hne : a ≠ c := by
    rcases isNode_of_sideKey ε F hx' with h | h <;> exact h.1
  have hzy : T.IsOrderedFace ![y, v, z] :=
    isOrderedFace_triple.2 ⟨hvy.symm, hyz, hvz, by rwa [Finset.insert_comm]⟩
  have e₁ : ({y, v, z} : Finset E) = {v, y, z} := Finset.insert_comm _ _ _
  have hx₀ := sideKey_opposite ε F hx
  have hx₁ := sideKey_opposite ε F hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hac hca
  rcases hac with rfl | rfl | rfl <;> rcases hca with rfl | rfl | rfl <;>
    first | exact absurd rfl hne | skip
  · rw [slot_eq_of_sideKey ε F hK hz hx hx' hm hm' hl hl']
    exact .refl _
  · exact eqvGen_corner ε F hK hz hx hx' hm hm' hl hl'
  · rw [slot_eq_of_sideKey ε F hK hz hx hx₁ hm hm₁ hl hl₁, hp₁]
    exact .refl _
  · exact hp₀ ▸ eqvGen_corner ε F hK hzy hx₀ hx' hm₀ hm' (e₁ ▸ hl₀) (e₁ ▸ hl')
  · exact hp₁ ▸ eqvGen_corner ε F hK hz hx hx₁ hm hm₁ hl hl₁
  · exact hp₀ ▸ hp₁ ▸
      eqvGen_corner ε F hK hzy hx₀ hx₁ hm₀ hm₁ (e₁ ▸ hl₀) (e₁ ▸ hl₁)

/-- **The strands of a triangle are one component.** -/
theorem eqvGen_of_label {s t : RowJoint ε F × Fin 4} (hs : s.2 ∈ jointSlots ε F s.1)
    (ht : t.2 ∈ jointSlots ε F t.1)
    (h : (jointStrand ε F s.1 s.2).1 = (jointStrand ε F t.1 t.2).1) :
    Relation.EqvGen (Joined ε F) s t := by
  obtain ⟨v, y, x, m, hn, hx, hm, hs'⟩ := reachesEdge ε F hK s.1 s.2 hs
  obtain ⟨v', y', x', m', hn', hx', hm', ht'⟩ := reachesEdge ε F hK t.1 t.2 ht
  have key : ∀ {v y x} {m : Fin 4}, IsNode T v y → sideKey ε F x = .inr (v, y) →
      IsSideSlot ε F x m → ∃ z, T.IsOrderedFace ![v, y, z] ∧
        (sideStrand ε F x m).1 = toTriangle {v, y, z} := by
    intro v y x m hn hx hm
    have hxs := sideKey_injective ε F ((sideKey_edgeSide ε F hn x).trans hx.symm)
    obtain ⟨z, hz, hzl⟩ := exists_triangle_of_edgeSlot ε F hK hn x (m := m) (by rwa [hxs])
    exact ⟨z, hz, by rwa [hxs] at hzl⟩
  obtain ⟨z, hz, hzl⟩ := key hn hx hm
  obtain ⟨z', hz', hzl'⟩ := key hn' hx' hm'
  have hlab : (sideStrand ε F x m).1 = (sideStrand ε F x' m').1 :=
    ((label_eq_of_joined ε F hK hs').symm.trans h).trans (label_eq_of_joined ε F hK ht')
  have hset : ({v', y', z'} : Finset E) = {v, y, z} := by
    rw [← val_toTriangle hz, ← val_toTriangle hz']
    exact congrArg Subtype.val (hzl'.symm.trans (hlab.symm.trans hzl))
  exact hs'.trans _ _ _ (Relation.EqvGen.trans _ _ _
    (eqvGen_edges ε F hK hz hx hm hzl (hset ▸ by simp) (hset ▸ by simp) hx' hm'
      (hlab.symm.trans hzl)) ht'.symm)

end Canon.ShadowRow
