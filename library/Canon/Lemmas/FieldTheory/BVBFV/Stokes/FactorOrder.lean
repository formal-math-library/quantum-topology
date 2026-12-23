/-
The integrand of a graph with its factors in any order.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SignedProduct
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Slots

/-!
# The integrand of a graph in any order of its factors

The Koszul sign of the integrand of a graph rearranges the product of the vertices with their
fields into the product of the factors, each edge with its `A`-end first.  Any order of the
factors gives the same integrand, with the sign of sorting into that order.

## Main definitions

* `BVBFV.actionSlots`: vertices and insertions in the order of the action.
* `BVBFV.slotItemDegree`, `BVBFV.slotKey`: their degrees and the keys given by a rank.
* `BVBFV.slotBlock P`: the items that make up the factor at a slot.

## Main results

* `BVBFV.pairwise_position_insertionList`: the insertions are listed by position.
* `BVBFV.graphIntegrand_eq_signedProduct`: the integrand in any order of the factors.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

section Generic

variable {J K : Type*}

/-- Heads and tails of blocks, taken apart. -/
theorem flatMap_cons_perm (L : List J) (c : J → K) (g : J → List K) :
    (L.flatMap fun a => c a :: g a).Perm (L.map c ++ L.flatMap g) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    refine ((ih.append_left (g a)).trans ?_).cons (c a)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

end Generic

variable (V G τ l)

/-- The vertices and insertions in the order of the action. -/
def actionSlots : List (GraphSlot V G τ l) :=
  ((List.finRange k).flatMap fun v => Sum.inl (Sum.inl v) ::
      (bulkInsertions V G τ l v).map Sum.inr) ++
    (List.finRange (boundaryCount G l)).flatMap fun b => Sum.inl (Sum.inr b) ::
      (boundaryInsertions V G τ l b).map Sum.inr

variable {V G τ l}

/-- The degree of a vertex or insertion in the product of the action. -/
def slotItemDegree : GraphSlot V G τ l → ℤ
  | Sum.inl (Sum.inl v) => (V.coeffDegree (τ v) : ℤ)
  | Sum.inl (Sum.inr b) => compositeDegree n (blockAt G l b).1 (blockAt G l b).2.length
  | Sum.inr h => fieldDegree n h.field

/-- The key of a vertex or insertion for a rank of the insertions. -/
def slotKey (rank : HalfEdge V G τ l → ℕ) : GraphSlot V G τ l → ℕ
  | Sum.inl (Sum.inl v) => v.1
  | Sum.inl (Sum.inr b) => k + b.1
  | Sum.inr h => rank h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The order of the action as a keyed list. -/
theorem actionOrder_eq_keyed (rank : HalfEdge V G τ l → ℕ) :
    actionOrder V G τ l rank = keyed slotItemDegree (slotKey rank) (actionSlots V G τ l) := by
  simp [actionOrder, actionSlots, keyed, List.map_flatMap, Function.comp_def, slotItemDegree,
    slotKey]

/-- The items of the factor at a slot: an edge is its `A`-end and its `B`-end. -/
def slotBlock (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    GraphSlot V G τ l → List (GraphSlot V G τ l)
  | Sum.inl v => [Sum.inl v]
  | Sum.inr h => Sum.inr h :: ((P h).getLeft?.map Sum.inr).toList

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The positions of the insertions at a bulk vertex come before those at later ones. -/
theorem position_inl_lt_of_lt {v v' : Fin k} (h : v < v') (p : Fin (V.arity (τ v)))
    (p' : Fin (V.arity (τ v'))) :
    HalfEdge.position (Sum.inl ⟨v, p⟩ : HalfEdge V G τ l) < HalfEdge.position (Sum.inl ⟨v', p'⟩ : HalfEdge V G τ l) := by
  simp only [HalfEdge.position, ← Finset.sum_filter]
  have hs : insert v (Finset.univ.filter (· < v)) ⊆ Finset.univ.filter (· < v') := fun a ha => by
    rcases Finset.mem_insert.1 ha with rfl | ha
    · simpa using h
    · simpa using lt_trans (by simpa using ha) h
  have hm := Finset.sum_le_sum_of_subset (f := fun a => V.arity (τ a)) hs
  rw [Finset.sum_insert (by simp)] at hm
  omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The positions of the insertions at bulk vertices lie below their number. -/
theorem position_inl_lt_sum (h : Σ v : Fin k, Fin (V.arity (τ v))) :
    HalfEdge.position (Sum.inl h : HalfEdge V G τ l) < ∑ v, V.arity (τ v) := by
  obtain ⟨v, p⟩ := h
  simp only [HalfEdge.position, ← Finset.sum_filter]
  have hm := Finset.sum_le_sum_of_subset (f := fun a => V.arity (τ a))
    (Finset.subset_univ (insert v (Finset.univ.filter (· < v))))
  rw [Finset.sum_insert (by simp)] at hm
  omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The positions of the insertions at a boundary vertex come before those at later ones. -/
theorem position_inr_lt_of_lt {b b' : Fin (boundaryCount G l)} (h : b < b')
    (p : Fin (blockAt G l b).2.length) (p' : Fin (blockAt G l b').2.length) :
    HalfEdge.position (Sum.inr ⟨b, p⟩ : HalfEdge V G τ l) < HalfEdge.position (Sum.inr ⟨b', p'⟩ : HalfEdge V G τ l) := by
  simp only [HalfEdge.position, ← Finset.sum_filter]
  have hs : insert b (Finset.univ.filter (· < b)) ⊆ Finset.univ.filter (· < b') := fun a ha => by
    rcases Finset.mem_insert.1 ha with rfl | ha
    · simpa using h
    · simpa using lt_trans (by simpa using ha) h
  have hm := Finset.sum_le_sum_of_subset (f := fun a => (blockAt G l a).2.length) hs
  rw [Finset.sum_insert (by simp)] at hm
  omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The insertions are listed by position.** -/
theorem pairwise_position_insertionList :
    (insertionList V G τ l).Pairwise fun h h' => h.position < h'.position := by
  simp only [insertionList, List.pairwise_append, List.pairwise_flatMap]
  refine ⟨⟨fun v _ => ?_, ?_⟩, ⟨fun b _ => ?_, ?_⟩, ?_⟩
  · refine List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun {p p'} h => ?_)
    simp only [HalfEdge.position]
    exact Nat.add_lt_add_left h _
  · refine (List.pairwise_lt_finRange k).imp fun {v v'} h a ha b hb => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨p', -, rfl⟩ := List.mem_map.1 hb
    exact position_inl_lt_of_lt h p p'
  · refine List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun {p p'} h => ?_)
    simp only [HalfEdge.position]
    exact Nat.add_lt_add_left h _
  · refine (List.pairwise_lt_finRange _).imp fun {b b'} h a ha c hc => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨p', -, rfl⟩ := List.mem_map.1 hc
    exact position_inr_lt_of_lt h p p'
  · intro a ha c hc
    obtain ⟨v, -, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨b, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨p', -, rfl⟩ := List.mem_map.1 hc
    refine (position_inl_lt_sum (G := G) (l := l) ⟨v, p⟩).trans_le ?_
    simp only [HalfEdge.position]
    omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Every insertion is listed. -/
theorem mem_insertionList (h : HalfEdge V G τ l) : h ∈ insertionList V G τ l := by
  rcases h with ⟨v, p⟩ | ⟨b, p⟩ <;> simp [insertionList, bulkInsertions, boundaryInsertions]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- No insertion is listed twice. -/
theorem nodup_insertionList : (insertionList V G τ l).Nodup :=
  pairwise_position_insertionList.imp fun h he => h.ne (congrArg HalfEdge.position he)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The action lists the vertices and all insertions. -/
theorem actionSlots_perm :
    (actionSlots V G τ l).Perm ((((List.finRange k).map Sum.inl ++
      (List.finRange (boundaryCount G l)).map Sum.inr).map Sum.inl) ++
        (insertionList V G τ l).map Sum.inr) := by
  simp only [actionSlots, insertionList, List.map_append, List.map_map, List.map_flatMap]
  refine (List.Perm.append (flatMap_cons_perm _ _ _) (flatMap_cons_perm _ _ _)).trans ?_
  simp only [List.append_assoc, Function.comp_def]
  refine List.Perm.append_left _ ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The blocks of the insertions with a factor exhaust the insertions. -/
theorem flatMap_insertionBlock_perm
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P) :
    (((insertionList V G τ l).filter (HalfEdge.hasFactor P)).flatMap
      fun h => h :: (P h).getLeft?.toList).Perm (insertionList V G τ l) := by
  classical
  refine (List.perm_ext_iff_of_nodup ?_ nodup_insertionList).2 fun a =>
    ⟨fun _ => mem_insertionList a, fun _ => ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun h hh => ?_, ?_⟩
    · rcases hPh : P h with h' | a
      · simp only [Sum.getLeft?_inl, Option.toList_some, List.nodup_cons, List.mem_singleton,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, and_true]
        rintro rfl
        rcases (hP.1 h h hPh).2.1 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;> simp [h1] at h2
      · simp
    · refine (nodup_insertionList.filter _).pairwise_of_forall_ne fun h hh g hg hne => ?_
      simp only [Function.onFun, List.disjoint_left, List.mem_cons, Option.mem_toList,
        Sum.getLeft?_eq_some_iff]
      have hmate : ∀ {u v : HalfEdge V G τ l}, P u = Sum.inl v → HalfEdge.hasFactor P u →
          HalfEdge.hasFactor P v = false := fun {u v} e hu => by
        obtain ⟨e', ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := hP.1 u v e <;>
          simp_all [HalfEdge.hasFactor]
      rw [List.mem_filter] at hh hg
      rintro a (rfl | ha) (rfl | hb)
      · exact hne rfl
      · simp [hmate hb hg.2] at hh
      · simp [hmate ha hh.2] at hg
      · exact hne (Sum.inl.inj (((hP.1 h a ha).1).symm.trans (hP.1 g a hb).1))
  · by_cases ha : HalfEdge.hasFactor P a
    · exact List.mem_flatMap.2 ⟨a, List.mem_filter.2 ⟨mem_insertionList a, ha⟩, List.mem_cons_self⟩
    · rcases hPa : P a with h | b
      · obtain ⟨e', hj, -⟩ := hP.1 a h hPa
        refine List.mem_flatMap.2 ⟨h, List.mem_filter.2 ⟨mem_insertionList h, ?_⟩,
          List.mem_cons_of_mem _ (by simp [e'])⟩
        rcases hj with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;> simp_all [HalfEdge.hasFactor]
      · simp [HalfEdge.hasFactor, hPa] at ha

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The blocks of the factors exhaust the action. -/
theorem flatMap_slotBlock_perm
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P) :
    ((graphSlots V G τ l P).flatMap (slotBlock P)).Perm (actionSlots V G τ l) := by
  refine List.Perm.trans ?_ actionSlots_perm.symm
  simp only [graphSlots, List.flatMap_append, List.flatMap_map, slotBlock, List.map_append,
    List.map_map]
  refine List.Perm.append ?_ ?_
  · rw [← List.map_eq_flatMap, ← List.map_eq_flatMap]
    rfl
  · refine List.Perm.trans (List.Perm.of_eq ?_) ((flatMap_insertionBlock_perm hP).map Sum.inr)
    rw [List.map_flatMap]
    refine List.flatMap_congr fun h _ => ?_
    rcases P h with h' | a <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degrees of the items of a factor add up to its total degree. -/
theorem degreeTotal_slotBlock {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) (hdeg : ∀ r, G.deg r ≤ n + 1) (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    {s : GraphSlot V G τ l} (hs : s ∈ graphSlots V G τ l P) {α : Type*} [LinearOrder α]
    (f : GraphSlot V G τ l → α) :
    Even (degreeTotal (keyed slotItemDegree f (slotBlock P s)) -
      factorDegree (slotFactor P x y s)) := by
  rcases s with (v | b) | h
  · simp [slotBlock, degreeTotal, keyed, slotItemDegree, factorDegree, slotFactor, slotDegree,
      slotPosition, parameterDegree]
  · have hb : blockAt G l b = ((CompositeIndex.block?
        (l.get ((boundaryPositions G l).get b)).1).getD (true, [])) := rfl
    simp only [slotBlock, keyed, List.map_cons, List.map_nil, degreeTotal, List.sum_cons,
      List.sum_nil, slotItemDegree, factorDegree, slotFactor, slotDegree, slotPosition,
      parameterDegree, hb]
    have hsome := isSome_block_boundaryPositions (G := G) (l := l) b
    revert hsome
    rcases l.get ((boundaryPositions G l).get b) with ⟨(⟨_, _, _⟩ | ⟨inA, I, q⟩), v⟩ <;> intro hsome
    · simp [CompositeIndex.block?] at hsome
    · refine ⟨0, ?_⟩
      simp only [CompositeIndex.block?, Option.getD_some, variableFormDegree]
      rw [show (G.variables ι).degree (Sum.inr (inA, I, q)) =
        compositeDegree n inA I.1.length - (q : ℤ) from rfl]
      ring
  · have hf : HalfEdge.hasFactor P h := by
      simp only [graphSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
        and_false, exists_false, false_or, exists_eq_right, List.mem_filter] at hs
      exact hs.2
    rcases hPh : P h with h' | a
    · obtain ⟨-, hj, -⟩ := hP.1 h h' hPh
      rcases hj with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
      · refine ⟨0, ?_⟩
        simp [slotBlock, hPh, keyed, degreeTotal, slotItemDegree, factorDegree, slotFactor,
          slotDegree, insertionDegree, slotPosition, parameterDegree, fieldDegree, h1, h2]
      · simp [HalfEdge.hasFactor, hPh, h1] at hf
    · obtain ⟨i, r, hl⟩ := hP.2.1 h a hPh
      simp only [slotBlock, hPh, Sum.getLeft?_inr, Option.map_none, Option.toList_none, keyed,
        List.map_cons, List.map_nil, degreeTotal, List.sum_cons, List.sum_nil, slotItemDegree,
        factorDegree, slotFactor, slotDegree, insertionDegree, slotPosition, parameterDegree]
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨0, ?_⟩
        simp only [variableFormDegree, h1, h2, fieldDegree]
        rw [show (G.variables ι).degree (Sum.inl (true, i, r)) = 1 - (G.deg r : ℤ) from rfl]
        ring
      · refine ⟨0, ?_⟩
        simp only [variableFormDegree, h1, h2, fieldDegree, Nat.cast_sub (hdeg r)]
        rw [show (G.variables ι).degree (Sum.inl (false, i, r)) = (G.deg r : ℤ) - 2 from rfl]
        push_cast
        ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The parameters of the factors are those of different variables. -/
theorem nodup_slotPositions {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) :
    ((graphSlots V G τ l P).filterMap (slotPosition P)).Nodup := by
  have hb : (boundaryPositions G l).Nodup := (List.nodup_finRange _).filter _
  have hleaf : ∀ h a, slotPosition P (Sum.inr h) = some a → P h = Sum.inr a := fun h a e => by
    cases hPh : P h with
    | inl h' => simp [slotPosition, hPh] at e
    | inr c => simpa [slotPosition, hPh] using e
  have hv : ((List.finRange k).filterMap
      (slotPosition P ∘ fun v => (Sum.inl (Sum.inl v) : GraphSlot V G τ l))) = [] :=
    List.filterMap_eq_nil_iff.2 fun _ _ => rfl
  simp only [graphSlots, List.filterMap_append, List.filterMap_map, hv, List.nil_append,
    List.nodup_append]
  refine ⟨?_, ?_, fun a ha a' ha' he => ?_⟩
  · refine (List.nodup_finRange _).filterMap fun b b' a ha ha' => ?_
    exact List.nodup_iff_injective_get.1 hb
      ((Option.some.inj (Option.mem_def.1 ha)).trans (Option.some.inj (Option.mem_def.1 ha')).symm)
  · refine (nodup_insertionList.filter _).filterMap fun h h' a ha ha' => ?_
    have e := hleaf h a ha
    exact (hP.2.2 a (block_eq_none_of_isGraph hP h a e)).unique e (hleaf h' a ha')
  · obtain ⟨h, -, hh⟩ := List.mem_filterMap.1 ha'
    obtain ⟨b, -, hb'⟩ := List.mem_filterMap.1 ha
    have h1 := block_eq_none_of_isGraph hP h a' (hleaf h a' hh)
    have h2 := isSome_block_boundaryPositions (G := G) (l := l) b
    rw [show (boundaryPositions G l).get b = a from Option.some.inj hb', he, h1] at h2
    simp at h2

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The ranks in the block of an insertion with a factor. -/
theorem rank_of_mem_insertionBlock {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) {h : HalfEdge V G τ l} (hh : HalfEdge.hasFactor P h) :
    HalfEdge.rank P h = k + boundaryCount G l + 2 * h.position ∧
      ∀ h', P h = Sum.inl h' →
        HalfEdge.rank P h' = k + boundaryCount G l + (2 * h.position + 1) := by
  refine ⟨?_, fun h' e => ?_⟩
  · rcases hPh : P h with h' | a <;> rcases hf : h.field with i | i <;>
      simp_all [HalfEdge.rank, HalfEdge.hasFactor]
  · obtain ⟨e', ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := hP.1 h h' e <;>
      simp_all [HalfEdge.rank, HalfEdge.hasFactor]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The blocks of the factors stand by the rank. -/
theorem pairwise_slotKey_rank {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) :
    ((graphSlots V G τ l P).flatMap (slotBlock P)).Pairwise
      fun s s' => slotKey (HalfEdge.rank P) s < slotKey (HalfEdge.rank P) s' := by
  have hval : ∀ h, HalfEdge.hasFactor P h → ∀ z ∈ slotBlock P (Sum.inr h),
      k + boundaryCount G l + 2 * h.position ≤ slotKey (HalfEdge.rank P) z ∧
        slotKey (HalfEdge.rank P) z ≤ k + boundaryCount G l + (2 * h.position + 1) := by
    intro h hh z hz
    obtain ⟨e1, e2⟩ := rank_of_mem_insertionBlock hP hh
    rcases hPh : P h with h' | a
    · simp only [slotBlock, hPh, Sum.getLeft?_inl, Option.map_some, Option.toList_some,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · simp only [slotKey, e1]; omega
      · simp only [slotKey, e2 h' hPh]; omega
    · simp only [slotBlock, hPh, Sum.getLeft?_inr, Option.map_none, Option.toList_none,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz
      simp only [slotKey, e1]; omega
  simp only [graphSlots, List.flatMap_append, List.pairwise_append, List.mem_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.flatMap_map, slotBlock]
    rw [← List.map_eq_flatMap, List.pairwise_map]
    exact (List.pairwise_lt_finRange k).imp fun h => h
  · simp only [List.flatMap_map, slotBlock]
    rw [← List.map_eq_flatMap, List.pairwise_map]
    exact (List.pairwise_lt_finRange _).imp fun h => Nat.add_lt_add_left h k
  · intro a ha a' ha'
    obtain ⟨v, rfl⟩ : ∃ v : Fin k, a = Sum.inl (Sum.inl v) := by simpa [slotBlock] using ha
    obtain ⟨b, rfl⟩ : ∃ b, a' = Sum.inl (Sum.inr b) := by simpa [slotBlock] using ha'
    simp only [slotKey]; omega
  · simp only [List.flatMap_map, List.pairwise_flatMap]
    refine ⟨fun h hh => ?_, (pairwise_position_insertionList.filter _).imp_of_mem
      fun {h h'} hh hh' hlt z hz z' hz' => ?_⟩
    · have hh := (List.mem_filter.1 hh).2
      obtain ⟨e1, e2⟩ := rank_of_mem_insertionBlock hP hh
      rcases hPh : P h with h' | a
      · simp only [slotBlock, hPh, Sum.getLeft?_inl, Option.map_some, Option.toList_some,
          List.pairwise_pair, slotKey, e1, e2 h' hPh]
        omega
      · simp [slotBlock, hPh]
    · have h1 := hval h (List.mem_filter.1 hh).2 z hz
      have h2 := hval h' (List.mem_filter.1 hh').2 z' hz'
      omega
  · intro a ha a' ha'
    obtain ⟨h, hh, hz⟩ := List.mem_flatMap.1 ha'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hh
    have h2 := hval g (List.mem_filter.1 hg).2 a' hz
    rcases ha with ha | ha
    · obtain ⟨v, rfl⟩ : ∃ v : Fin k, a = Sum.inl (Sum.inl v) := by simpa [slotBlock] using ha
      simp only [slotKey] at h2 ⊢; omega
    · obtain ⟨b, rfl⟩ : ∃ b, a = Sum.inl (Sum.inr b) := by simpa [slotBlock] using ha
      simp only [slotKey] at h2 ⊢; omega

variable {α : Type*} [LinearOrder α]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The integrand of a graph in any order of its factors**: the sign of sorting the action into
that order times the signed product of the factors in it. -/
theorem graphIntegrand_eq_signedProduct
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P)
    (hdeg : ∀ r, G.deg r ≤ n + 1) (f : GraphSlot V G τ l → α) {L : List (GraphSlot V G τ l)}
    (hL : L.Perm (graphSlots V G τ l P))
    (hf : (L.flatMap (slotBlock P)).Pairwise fun s s' => f s < f s')
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N) {N' : ℕ}
    (w : Fin N' → ConfigurationVector n k (boundaryCount G l)) (dim : ℕ) :
    signValue (sortingSign (actionOrder V G τ l (HalfEdge.rank P))) *
        signedProduct (graphFactors V G τ l P x y) dim w =
      signValue (sortingSign (keyed slotItemDegree f (actionSlots V G τ l))) *
        signedProduct (L.map (slotFactor P x y)) dim w := by
  set L₀ := graphSlots V G τ l P with hL₀
  have h0 := flatMap_slotBlock_perm hP
  have hfull : ((L₀.flatMap (slotBlock P)).map f).Nodup :=
    ((hL.flatMap_right _).map f).nodup_iff.1 (List.pairwise_map.2 (hf.imp ne_of_lt))
  have e1 := sortingSign_perm slotItemDegree (f := f) (g := slotKey (HalfEdge.rank P)) h0.symm
    ((h0.map f).nodup_iff.1 hfull)
    ((h0.map _).nodup_iff.1 (List.pairwise_map.2 ((pairwise_slotKey_rank hP).imp ne_of_lt)))
    ((pairwise_slotKey_rank hP).imp fun h => h.le)
  obtain ⟨hin, hout⟩ := List.pairwise_flatMap.1 hf
  have hself : ∀ s, s ∈ slotBlock P s := fun s => by
    rcases s with v | h <;> simp [slotBlock]
  have hLf : L.Pairwise fun s s' => f s < f s' :=
    hout.imp fun {s s'} h => h s (hself s) s' (hself s')
  have hblocks : ∀ s ∈ L, ∀ s' ∈ L, f s < f s' →
      ∀ z ∈ slotBlock P s, ∀ z' ∈ slotBlock P s', f z < f z' := by
    intro s hs s' hs' hlt z hz z' hz'
    have hne : s ≠ s' := fun h => hlt.ne (congrArg f h)
    let S : GraphSlot V G τ l → GraphSlot V G τ l → Prop := fun a b =>
      (∀ z ∈ slotBlock P a, ∀ z' ∈ slotBlock P b, f z < f z') ∨
        ∀ z ∈ slotBlock P b, ∀ z' ∈ slotBlock P a, f z < f z'
    have : Std.Symm S := ⟨fun _ _ h => h.symm⟩
    rcases (hout.imp (S := S) fun h => Or.inl h).forall hs hs' hne with h | h
    · exact h z hz z' hz'
    · exact absurd (h s' (hself s') s (hself s)) hlt.not_gt
  have hg : (L₀.map f).Nodup :=
    (hL.map f).nodup_iff.1 (List.pairwise_map.2 (hLf.imp ne_of_lt))
  have e2 := sortingSign_flatMap (fun s => keyed slotItemDegree f (slotBlock P s)) f L₀ hg
    fun s hs s' hs' hlt z hz z' hz' => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hz'
      exact hblocks s (hL.mem_iff.2 hs) s' (hL.mem_iff.2 hs') hlt a ha a' ha'
  rw [List.prod_eq_one (fun z hz => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz
      exact sortingSign_eq_one (List.pairwise_map.2 ((hin s (hL.mem_iff.2 hs)).imp fun h => h.le))),
    mul_one, sortingSign_congr_degree (deg' := fun s => factorDegree (slotFactor P x y s)) f L₀
      (fun s hs => degreeTotal_slotBlock hP hdeg x y hs f)] at e2
  rw [show (L₀.flatMap fun s => keyed slotItemDegree f (slotBlock P s)) =
    keyed slotItemDegree f (L₀.flatMap (slotBlock P)) from List.map_flatMap.symm] at e2
  have e3 := signedProduct_perm (slotFactor P x y) f dim hL.symm hg (nodup_slotPositions hP) w
  rw [sortingSign_eq_one (l := keyed (fun s => factorDegree (slotFactor P x y s)) f L)
    (List.pairwise_map.2 (hLf.imp fun h => h.le)), show signValue 1 = 1 by simp [signValue],
    one_mul] at e3
  rw [graphFactors_eq_map_slots P (block_eq_none_of_isGraph hP) x y, ← hL₀,
    actionOrder_eq_keyed, e1, e2, signValue_mul, ← e3]
  set S := sortingSign (keyed (fun s => factorDegree (slotFactor P x y s)) f L₀)
  linear_combination -(signValue (sortingSign (keyed slotItemDegree (slotKey (HalfEdge.rank P))
    (actionSlots V G τ l))) * signedProduct (L₀.map (slotFactor P x y)) dim w) * signValue_mul_self S

end BVBFV
