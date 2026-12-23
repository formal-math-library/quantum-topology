/-
The sign of the action of a graph with a short loop under a change of its vertex.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.LoopSlots

/-!
# The sign at the vertex of a loop

With the loop and the coefficient of its vertex in front of all other factors, the sign of the
action changes under a change of the vertex by the sign at that vertex alone.

## Main definitions

* `BVBFV.frontKey`: the keys in which the loop stands in front.
* `BVBFV.restSlots`: the slots off the loop.

## Main results

* `BVBFV.pairwise_frontKey`, `BVBFV.sortingSign_actionSlots_change`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The blocks of a list of blocks, rearranged inside a middle one. -/
theorem sortingSign_rearrange_middle {α J : Type*} [LinearOrder α] (deg : J → ℤ) (key : J → α)
    (pre post : List J) {B B' : List J} (h : B.Perm B') :
    sortingSign (keyed deg key (pre ++ B ++ post)) * sortingSign (keyed deg key B') =
      sortingSign (keyed deg key (pre ++ B' ++ post)) * sortingSign (keyed deg key B) := by
  simp only [keyed, List.map_append, sortingSign_append]
  rw [crossParity_perm_right (h.map fun a => (deg a, key a)),
    crossParity_perm_left ((h.map fun a => (deg a, key a)).append_left
      (pre.map fun a => (deg a, key a)))]
  ac_rfl

/-- With the loop first, the coefficient next and the other fields in their order the keys
increase. -/
theorem pairwise_loopKey {A : ℕ} {a b : Fin A} (hne : b ≠ a) :
    ((some a :: some b :: none :: (otherFields a b).map some).map (loopKey a b)).Pairwise
      (· < ·) := by
  have hother : ∀ p ∈ otherFields a b, loopKey a b (some p) = 3 + p.1 := fun p hp => by
    obtain ⟨h₁, h₂⟩ := mem_otherFields.mp hp
    simp [loopKey, h₁, h₂]
  simp only [List.map_cons, List.map_map, List.pairwise_cons, List.mem_cons, List.mem_map,
    Function.comp_apply]
  refine ⟨?_, ?_, ?_, List.pairwise_map.mpr
    (((List.pairwise_lt_finRange _).filter _).imp_of_mem fun {p q} hp hq h => ?_)⟩
  · rintro _ (rfl | rfl | ⟨p, hp, rfl⟩)
    · simp [loopKey, hne]
    · simp [loopKey]
    · rw [hother p hp]; simp [loopKey]
  · rintro _ (rfl | ⟨p, hp, rfl⟩)
    · simp [loopKey, hne]
    · rw [hother p hp]; simp [loopKey, hne]; omega
  · rintro _ ⟨p, hp, rfl⟩
    rw [hother p hp]; simp [loopKey]; omega
  · simp only [Function.comp_apply, hother p hp, hother q hq]
    exact Nat.add_lt_add_left h 3

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N} {k : ℕ}
  {V : Interaction n M ι} {l : List (G.variables ι).Point} {v : Fin k}

/-- The keys in which the loop stands in front. -/
def frontKey (y : LoopConfiguration V l v) (r : G.Res) (s : GraphSlot V G y.monomial l) : ℕ :=
  if s = Sum.inr (Sum.inl ⟨v, y.start⟩) then 0
  else if s = Sum.inr (Sum.inl ⟨v, y.finish⟩) then 1
  else if s = Sum.inl (Sum.inl v) then 2
  else 3 + slotKey (HalfEdge.rank (y.cut r)) (cutSlot V y.component r s)

open Classical in
/-- The slots off the loop, in the order of their factors. -/
def restSlots (y : LoopConfiguration V l v) (r : G.Res) : List (GraphSlot V G y.monomial l) :=
  ((graphSlots V G y.monomial (cutList l y.component r) (y.cut r)).map
    (cutSlotEquiv V y.monomial y.component r).symm).filter fun s => decide (s ∉ y.loopSlots)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The slots off the loop are the other slots of the cut graph. -/
theorem mem_restSlots {y : LoopConfiguration V l v} {r : G.Res}
    {s : GraphSlot V G y.monomial l} :
    s ∈ restSlots y r ↔ cutSlot V y.component r s ∈
      graphSlots V G y.monomial (cutList l y.component r) (y.cut r) ∧ s ∉ y.loopSlots := by
  classical
  rw [restSlots, List.mem_filter, List.mem_map, ← cutSlotEquiv_apply, decide_eq_true_eq]
  refine and_congr_left fun _ => ⟨?_, fun h => ⟨_, h, Equiv.symm_apply_apply _ _⟩⟩
  rintro ⟨t, ht, rfl⟩
  rwa [Equiv.apply_symm_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The blocks with the loop in front stand by the keys. -/
theorem pairwise_frontKey (y : LoopConfiguration V l v) (r : G.Res) :
    (y.loopSlots ++ (restSlots y r).flatMap (slotBlock y.joins)).Pairwise
      fun s s' => frontKey y r s < frontKey y r s' := by
  set σ := cutSlotEquiv V y.monomial y.component r
  set L := graphSlots V G y.monomial (cutList l y.component r) (y.cut r)
  have hP := y.isGraph_cut r
  have hab : (Sum.inr (Sum.inl ⟨v, y.finish⟩) : GraphSlot V G y.monomial l) ≠
      Sum.inr (Sum.inl ⟨v, y.start⟩) := fun e => y.cuttable.ne (Sum.inr.inj e)
  have hk₀ : frontKey y r (Sum.inr (Sum.inl ⟨v, y.start⟩)) = 0 := if_pos rfl
  have hk₁ : frontKey y r (Sum.inr (Sum.inl ⟨v, y.finish⟩)) = 1 := by simp [frontKey, hab]
  have hk₂ : frontKey y r (Sum.inl (Sum.inl v)) = 2 := by simp [frontKey]
  have hrest : ∀ s ∈ restSlots y r, ∀ t ∈ slotBlock y.joins s,
      t ∉ y.loopSlots ∧ frontKey y r t =
        3 + slotKey (HalfEdge.rank (y.cut r)) (cutSlot V y.component r t) := by
    intro s hs t ht
    have hs' := (mem_restSlots.mp hs).2
    have hnot : t ∉ y.loopSlots := by
      rcases s with u | h
      · rw [show t = Sum.inl u from List.mem_singleton.mp ht]
        exact hs'
      · have hh₁ : h ≠ Sum.inl ⟨v, y.start⟩ := fun e => hs' (by simp [LoopConfiguration.loopSlots, e])
        have hh₂ : h ≠ Sum.inl ⟨v, y.finish⟩ := fun e => hs' (by simp [LoopConfiguration.loopSlots, e])
        rcases hx : y.joins h with g | a
        · simp only [slotBlock, hx, Sum.getLeft?_inl, Option.map_some, Option.toList_some,
            List.mem_cons, List.not_mem_nil, or_false] at ht
          obtain ⟨e, -⟩ := y.cuttable.join h g hh₁ hh₂ hx
          rcases ht with rfl | rfl
          · exact hs'
          · simp only [LoopConfiguration.loopSlots, List.mem_cons, List.not_mem_nil, or_false,
              Sum.inr.injEq, reduceCtorEq]
            rintro (rfl | rfl)
            · rw [y.cuttable.forward] at e
              exact hh₂ (Sum.inl.inj e).symm
            · rw [y.cuttable.backward] at e
              exact hh₁ (Sum.inl.inj e).symm
        · simp only [slotBlock, hx, Sum.getLeft?_inr, Option.map_none, Option.toList_none,
            List.mem_cons, List.not_mem_nil, or_false] at ht
          subst ht
          exact hs'
    refine ⟨hnot, ?_⟩
    simp only [LoopConfiguration.loopSlots, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    simp [frontKey, hnot.1, hnot.2.1, hnot.2.2]
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · simp [LoopConfiguration.loopSlots, hk₀, hk₁, hk₂]
  · have hsub : List.Sublist (((restSlots y r).flatMap (slotBlock y.joins)).map
        (cutSlot V y.component r)) (L.flatMap (slotBlock (y.cut r))) := by
      rw [List.map_flatMap, List.flatMap_congr fun s hs =>
        (y.slotBlock_cut_of_notMem r (mem_restSlots.mp hs).2).symm, ← List.flatMap_map]
      refine List.Sublist.flatMap ?_ _
      classical
      rw [restSlots, List.filter_map, List.map_map, show cutSlot V y.component r ∘ σ.symm = id from
        funext fun t => (cutSlotEquiv_apply _ _ _).symm.trans (σ.apply_symm_apply t), List.map_id]
      exact List.filter_sublist
    refine (List.pairwise_map.mp ((pairwise_slotKey_rank hP).sublist hsub)).imp_of_mem
      fun {a b} ha hb h => ?_
    obtain ⟨s, hs, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨s', hs', hb⟩ := List.mem_flatMap.mp hb
    rw [(hrest s hs a ha).2, (hrest s' hs' b hb).2]
    exact Nat.add_lt_add_left h 3
  · intro a ha b hb
    obtain ⟨s, hs, hb⟩ := List.mem_flatMap.mp hb
    rw [(hrest s hs b hb).2]
    simp only [LoopConfiguration.loopSlots, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp only [hk₀, hk₁, hk₂] <;> omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The keys of different slots differ. -/
theorem frontKey_injective (y : LoopConfiguration V l v) (r : G.Res) :
    Function.Injective (frontKey y r) := by
  have hP := y.isGraph_cut r
  have hall : ∀ t, t ∈ (graphSlots V G y.monomial (cutList l y.component r) (y.cut r)).flatMap
      (slotBlock (y.cut r)) := fun t => by
    rw [(flatMap_slotBlock_perm hP).mem_iff, actionSlots_perm.mem_iff]
    rcases t with (u | b) | h <;> simp [mem_insertionList]
  have hkey : Function.Injective (slotKey (HalfEdge.rank (y.cut r))) := fun s t e =>
    List.inj_on_of_nodup_map
      (List.pairwise_map.2 ((pairwise_slotKey_rank hP).imp ne_of_lt)) (hall s) (hall t) e
  intro s t e
  simp only [frontKey] at e
  split_ifs at e with h₁ h₂ h₃ h₄ h₅ h₆ <;> first
    | exact h₁.trans h₂.symm
    | (subst_vars; rfl)
    | omega
    | exact (cutSlotEquiv V y.monomial y.component r).injective (by
        rw [cutSlotEquiv_apply, cutSlotEquiv_apply]; exact hkey (by omega))

/-- The items at a bulk vertex: its coefficient and its fields. -/
def vertexItem (τ : Fin k → V.Monomial) (v : Fin k) :
    Option (Fin (V.arity (τ v))) → GraphSlot V G τ l :=
  fun o => o.elim (Sum.inl (Sum.inl v)) fun p => Sum.inr (Sum.inl ⟨v, p⟩)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The sign of the action** after a change differs by the signs at the vertex alone. -/
theorem sortingSign_actionSlots_change {x y : LoopConfiguration V l v} (c : VertexChange x y)
    (r : G.Res) :
    sortingSign (keyed slotItemDegree
        (fun s => frontKey y r (c.slotMap ((cutSlotEquiv V x.monomial x.component r).symm s)))
        (actionSlots V G x.monomial (cutList l x.component r))) =
      c.loopSign *
        (sortingSign (keyed slotItemDegree (frontKey y r) (actionSlots V G y.monomial l)) *
          sortingSign (keyed slotItemDegree (frontKey y r)
            ((none :: (List.finRange (V.arity (y.monomial v))).map some).map
              (vertexItem (G := G) (l := l) y.monomial v))) *
          sortingSign (keyed slotItemDegree (frontKey y r)
            ((some y.start :: some y.finish :: none ::
              (otherFields y.start y.finish).map some).map
                (vertexItem (G := G) (l := l) y.monomial v)))) := by
  classical
  set κ := frontKey y r
  set toSlot := vertexItem (G := G) (l := l) y.monomial v with htoSlot
  set A₀ := none :: (List.finRange (V.arity (y.monomial v))).map some
  set Blk := some y.start :: some y.finish :: none :: (otherFields y.start y.finish).map some
    with hBlk
  set O := none :: (List.finRange (V.arity (x.monomial v))).map some with hO
  set Ax := O.map (Option.map (c.equiv v))
  have hhead : sortingSign (keyed slotItemDegree
      (fun s => κ (c.slotMap ((cutSlotEquiv V x.monomial x.component r).symm s)))
      (actionSlots V G x.monomial (cutList l x.component r))) =
        sortingSign (keyed slotItemDegree κ ((actionSlots V G x.monomial l).map c.slotMap)) := by
    rw [actionSlots_cutList]
    simp only [keyed, List.map_map, Function.comp_def]
    refine congrArg sortingSign (List.map_congr_left fun s _ => ?_)
    rw [slotItemDegree_cutSlot, ← cutSlotEquiv_apply, Equiv.symm_apply_apply,
      c.slotItemDegree_slotMap]
  obtain ⟨bef, aft, hsplit⟩ := List.append_of_mem (List.mem_finRange v)
  have hnd : (bef ++ v :: aft).Nodup := hsplit ▸ List.nodup_finRange k
  have hv : ∀ u ∈ bef ++ aft, u ≠ v := fun u hu e => by
    rw [List.perm_middle.nodup_iff, List.nodup_cons] at hnd
    exact hnd.1 (e ▸ hu)
  set block : ∀ τ : Fin k → V.Monomial, Fin k → List (GraphSlot V G τ l) := fun τ u =>
    Sum.inl (Sum.inl u) :: (bulkInsertions V G τ l u).map Sum.inr with hblock
  set tail : ∀ τ : Fin k → V.Monomial, List (GraphSlot V G τ l) := fun τ =>
    (List.finRange (boundaryCount G l)).flatMap fun b => Sum.inl (Sum.inr b) ::
      (boundaryInsertions V G τ l b).map Sum.inr with htail
  have hact : ∀ τ : Fin k → V.Monomial, actionSlots V G τ l =
      bef.flatMap (block τ) ++ block τ v ++ (aft.flatMap (block τ) ++ tail τ) := fun τ => by
    simp only [actionSlots, hsplit, List.flatMap_append, List.flatMap_cons, List.append_assoc,
      block, tail]
  have hoff : ∀ u, u ≠ v → (block x.monomial u).map c.slotMap = block y.monomial u := by
    intro u hu
    have hlist : (List.finRange (V.arity (x.monomial u))).map (c.equiv u) =
        List.finRange (V.arity (y.monomial u)) := by
      apply List.ext_getElem
      · simp [c.monomial_eq u hu]
      · intro i h₁ h₂
        apply Fin.ext
        simp [c.val_eq u hu]
    simp only [block, List.map_cons, bulkInsertions, List.map_map]
    rw [← hlist, List.map_map]
    rfl
  have htailmap : (tail x.monomial).map c.slotMap = tail y.monomial := by
    simp only [tail, List.map_flatMap, List.map_cons, boundaryInsertions, List.map_map]
    rfl
  have hmid : (block x.monomial v).map c.slotMap = Ax.map toSlot := by
    simp only [block, Ax, O, bulkInsertions, List.map_cons, List.map_map]
    rfl
  have hy : block y.monomial v = A₀.map toSlot := by
    simp only [block, A₀, bulkInsertions, List.map_cons, List.map_map]
    rfl
  have hAx : Ax.Perm A₀ := by
    refine (List.perm_ext_iff_of_nodup (List.Nodup.map ?_ ?_) ?_).mpr fun o => ?_
    · exact Option.map_injective (c.equiv v).injective
    · simp [O, List.nodup_finRange, List.nodup_map_iff, Option.some_injective]
    · simp [A₀, List.nodup_finRange, List.nodup_map_iff, Option.some_injective]
    · rcases o with _ | p
      · simp [O, A₀]
      · simp [O, A₀]
        exact (c.equiv v).surjective p
  have hmapx : (actionSlots V G x.monomial l).map c.slotMap =
      bef.flatMap (block y.monomial) ++ Ax.map toSlot ++
        (aft.flatMap (block y.monomial) ++ tail y.monomial) := by
    rw [hact, List.map_append, List.map_append, List.map_append, hmid, htailmap,
      List.map_flatMap, List.map_flatMap,
      List.flatMap_congr fun u hu => hoff u (hv u (List.mem_append_left _ hu)),
      List.flatMap_congr fun u hu => hoff u (hv u (List.mem_append_right _ hu))]
  have hswap := sortingSign_rearrange_middle slotItemDegree κ (bef.flatMap (block y.monomial))
    (aft.flatMap (block y.monomial) ++ tail y.monomial) (hAx.map toSlot)
  rw [← hmapx, show bef.flatMap (block y.monomial) ++ A₀.map toSlot ++
      (aft.flatMap (block y.monomial) ++ tail y.monomial) = actionSlots V G y.monomial l by
    rw [hact, hy]] at hswap
  -- the block of the vertex in the order of the loop
  have hne : y.finish ≠ y.start := fun e => y.cuttable.ne (by rw [e])
  have hloop := pairwise_loopKey hne
  have hkinj : ∀ {L : List (Option (Fin (V.arity (y.monomial v))))}, L.Perm Blk →
      (L.map (fun o => κ (toSlot o))).Nodup ∧ (L.map (loopKey y.start y.finish)).Nodup := by
    have hinj : Function.Injective toSlot := fun o o' e => by
      rcases o with _ | p <;> rcases o' with _ | q <;> simp [toSlot, vertexItem] at e ⊢
      exact e
    intro L hL
    refine ⟨?_, (hL.map _).nodup_iff.mpr (hloop.imp ne_of_lt)⟩
    rw [(hL.map _).nodup_iff]
    exact List.Nodup.map ((frontKey_injective y r).comp hinj)
      (List.Nodup.of_map _ (hloop.imp ne_of_lt))
  have hBlk' : A₀.Perm Blk := by
    refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun o => ?_
    · simp [A₀, List.nodup_finRange, List.nodup_map_iff, Option.some_injective]
    · exact List.Nodup.of_map _ (hkinj (List.Perm.refl _)).2
    · rcases o with _ | p
      · simp [A₀, Blk]
      · simp only [A₀, Blk, List.mem_cons, List.mem_map, mem_otherFields, List.mem_finRange,
          Option.some.injEq, reduceCtorEq, false_or, true_and, exists_eq_right]
        tauto
  have hsort : sortingSign (keyed slotItemDegree κ (Ax.map toSlot)) =
      c.loopSign * sortingSign (keyed slotItemDegree κ (Blk.map toSlot)) := by
    obtain ⟨hf, hg⟩ := hkinj (hAx.trans hBlk')
    have e := sortingSign_perm (fun o => slotItemDegree (toSlot o))
      (f := fun o => κ (toSlot o)) (g := loopKey y.start y.finish) (hAx.trans hBlk') hf hg
      (List.pairwise_map.mp (List.Pairwise.imp (fun h => le_of_lt h) hloop))
    simp only [keyed, List.map_map, Function.comp_def] at e ⊢
    rw [e]
    congr 1
    simp only [VertexChange.loopSign, keyed, Ax, List.map_map, O]
    refine congrArg sortingSign (List.map_congr_left fun o _ => Prod.ext ?_ rfl)
    rcases o with _ | p
    · exact congrArg (fun q : ℕ => (q : ℤ)) c.coeffDegree_eq.symm
    · exact c.fieldDegree_eq p
  rw [hhead]
  have e1 : sortingSign (keyed slotItemDegree κ ((actionSlots V G x.monomial l).map c.slotMap)) =
      sortingSign (keyed slotItemDegree κ (actionSlots V G y.monomial l)) *
        sortingSign (keyed slotItemDegree κ (Ax.map toSlot)) *
          sortingSign (keyed slotItemDegree κ (A₀.map toSlot)) := by
    rw [← hswap, mul_assoc, Int.units_mul_self, mul_one]
  rw [e1, hsort]
  ac_rfl

end BVBFV
