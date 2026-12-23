/-
The graphs with one edge cut into two residual fields.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.GraphTransport

/-!
# A propagator cut into two residual fields

An edge of a graph on the list `l`, joining a field `A^j` to a field `B_j`, and a basis element `r`
give a graph on `z⁺ :: z :: l`, the residual coordinates of `j` and `r`, in which the two ends
carry these coordinates.

## Main definitions

* `BVBFV.cutList`: the list `z⁺ :: z :: l`.
* `BVBFV.cutGraph`: the graph with the edge cut.
* `BVBFV.IsCuttable`: an edge or short loop that may be cut.

## Main results

* `BVBFV.isGraph_cutGraph`
* `BVBFV.sortingSign_actionSlots_cut`: the order of the action is that of the graph before.
* `BVBFV.cutSlots_perm`, `BVBFV.pairwise_cutSlots`: the factors in the order of the slots before.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

/-- The list with the coordinates `z⁺` and `z` of a component and a basis element in front. -/
abbrev cutList (l : List (G.variables ι).Point) (j : ι) (r : G.Res) :
    List (G.variables ι).Point :=
  residualPoint G false j r :: residualPoint G true j r :: l

/-- A position of the list among those of the longer one. -/
def cutPosition (l : List (G.variables ι).Point) (j : ι) (r : G.Res) (a : Fin l.length) :
    Fin (cutList l j r).length :=
  a.succ.succ

variable {l : List (G.variables ι).Point} {j : ι} {r : G.Res}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary vertices are those of the list. -/
theorem boundaryPositions_cutList :
    boundaryPositions G (cutList l j r) = (boundaryPositions G l).map (cutPosition l j r) := by
  have hfin : List.finRange (cutList l j r).length =
      0 :: 1 :: (List.finRange l.length).map (cutPosition l j r) := by
    show List.finRange (l.length + 1 + 1) = _
    rw [List.finRange_succ, List.finRange_succ, List.map_cons, List.map_map]
    rfl
  rw [boundaryPositions, boundaryPositions, hfin,
    List.filter_cons_of_neg (by simp [residualPoint, CompositeIndex.block?]),
    List.filter_cons_of_neg (by simp [residualPoint, CompositeIndex.block?]), List.filter_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The variables keep their words. -/
theorem block_cutList (a : Fin l.length) :
    CompositeIndex.block? ((cutList l j r).get (cutPosition l j r a)).1 =
      CompositeIndex.block? (l.get a).1 :=
  rfl

variable {k : ℕ} {τ : Fin k → V.Monomial}

variable (V j r) in
/-- The insertions on the longer list. -/
abbrev cutRelabel : HalfEdge V G τ l ≃ HalfEdge V G τ (cutList l j r) :=
  relabel V boundaryPositions_cutList block_cutList τ

open Classical in
/-- The graph with the edge from `g` to `g'` cut: `g` carries `z` and `g'` carries `z⁺`. -/
def cutGraph (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (g g' : HalfEdge V G τ l)
    (j : ι) (r : G.Res) (h : HalfEdge V G τ (cutList l j r)) :
    HalfEdge V G τ (cutList l j r) ⊕ Fin (cutList l j r).length :=
  let h₀ := (cutRelabel V j r).symm h
  if h₀ = g then Sum.inr (Fin.succ 0)
  else if h₀ = g' then Sum.inr 0
  else Sum.map (cutRelabel V j r) (cutPosition l j r) (P h₀)

variable {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} {g g' : HalfEdge V G τ l}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The `A`-end carries `z`. -/
theorem cutGraph_left : cutGraph P g g' j r (cutRelabel V j r g) = Sum.inr (Fin.succ 0) := by
  simp [cutGraph]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The `B`-end carries `z⁺`. -/
theorem cutGraph_right (hne : g' ≠ g) :
    cutGraph P g g' j r (cutRelabel V j r g') = Sum.inr 0 := by
  simp [cutGraph, hne]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- All other insertions are joined as before. -/
theorem cutGraph_of_ne {h : HalfEdge V G τ l} (h₁ : h ≠ g) (h₂ : h ≠ g') :
    cutGraph P g g' j r (cutRelabel V j r h) =
      Sum.map (cutRelabel V j r) (cutPosition l j r) (P h) := by
  simp [cutGraph, h₁, h₂]

/-- An edge from the `A^j`-insertion `g` to the `B_j`-insertion `g'` that may be cut: the rest of the
joins is that of a graph, and the two ends may lie at one vertex. -/
structure IsCuttable (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (g g' : HalfEdge V G τ l) (j : ι) : Prop where
  /-- The edge from its `A`-end. -/
  forward : P g = Sum.inl g'
  /-- The edge from its `B`-end. -/
  backward : P g' = Sum.inl g
  /-- The field at the `A`-end. -/
  field_left : g.field = Sum.inl j
  /-- The field at the `B`-end. -/
  field_right : g'.field = Sum.inr j
  /-- The other edges are those of a graph. -/
  join : ∀ h h', h ≠ g → h ≠ g' → P h = Sum.inl h' → P h' = Sum.inl h ∧ h.CanJoin h'
  /-- The leaves are those of a graph. -/
  leaf : ∀ h a, P h = Sum.inr a → h.CanBeLeaf a
  /-- Every residual variable is carried once. -/
  covered : ∀ a, CompositeIndex.block? (l.get a).1 = none → ∃! h, P h = Sum.inr a

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The two ends of a cuttable edge differ. -/
theorem IsCuttable.ne (hc : IsCuttable P g g' j) : g' ≠ g := fun he => by
  have := hc.field_right
  rw [he, hc.field_left] at this
  cases this

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The cut graph is a graph.** -/
theorem isGraph_cutGraph (hc : IsCuttable P g g' j) :
    IsGraph V G τ (cutList l j r) (cutGraph P g g' j r) := by
  obtain ⟨hg, hg', hgA, hfg', hjoin, hleaf, hcov⟩ := hc
  have hne : g' ≠ g := fun he => by rw [he, hgA] at hfg'; cases hfg'
  set ρ := cutRelabel V (G := G) (τ := τ) (l := l) j r
  refine ⟨fun h h₁ e => ?_, fun h a e => ?_, fun a ha => ?_⟩
  · obtain ⟨h, rfl⟩ := ρ.surjective h
    rcases eq_or_ne h g with rfl | n₁
    · rw [cutGraph_left] at e; cases e
    rcases eq_or_ne h g' with rfl | n₂
    · rw [cutGraph_right hne] at e; cases e
    rw [cutGraph_of_ne n₁ n₂] at e
    rcases hPh : P h with h₂ | c
    · rw [hPh] at e
      obtain rfl : ρ h₂ = h₁ := Sum.inl.inj e
      obtain ⟨e₂, hj⟩ := hjoin h h₂ n₁ n₂ hPh
      have m₁ : h₂ ≠ g := fun he => n₂ (Sum.inl.inj (e₂.symm.trans (he ▸ hg)))
      have m₂ : h₂ ≠ g' := fun he => n₁ (Sum.inl.inj (e₂.symm.trans (he ▸ hg')))
      exact ⟨by rw [cutGraph_of_ne m₁ m₂, e₂]; rfl,
        (canJoin_relabel boundaryPositions_cutList block_cutList h h₂).mpr hj⟩
    · rw [hPh] at e; cases e
  · obtain ⟨h, rfl⟩ := ρ.surjective h
    rcases eq_or_ne h g with rfl | n₁
    · rw [cutGraph_left] at e
      cases e
      exact ⟨j, r, Or.inl ⟨(field_relabel _ _ h).trans hgA, rfl⟩⟩
    rcases eq_or_ne h g' with rfl | n₂
    · rw [cutGraph_right hne] at e
      cases e
      exact ⟨j, r, Or.inr ⟨(field_relabel _ _ h).trans hfg', rfl⟩⟩
    rw [cutGraph_of_ne n₁ n₂] at e
    rcases hPh : P h with h₂ | c
    · rw [hPh] at e; cases e
    · rw [hPh] at e
      obtain rfl : cutPosition l j r c = a := Sum.inr.inj e
      obtain ⟨i, r', hl⟩ := hleaf h c hPh
      exact ⟨i, r', by rwa [field_relabel boundaryPositions_cutList block_cutList h]⟩
  · obtain ⟨a, rfl⟩ | rfl | rfl : (∃ c, a = cutPosition l j r c) ∨ a = 0 ∨ a = Fin.succ 0 := by
      refine Fin.cases (Or.inr (Or.inl rfl)) (fun b => ?_) a
      refine Fin.cases (Or.inr (Or.inr rfl)) (fun c => Or.inl ⟨c, rfl⟩) b
    · obtain ⟨h, e, hu⟩ := hcov a ha
      have n₁ : h ≠ g := fun he => by rw [he, hg] at e; cases e
      have n₂ : h ≠ g' := fun he => by rw [he, hg'] at e; cases e
      refine ⟨ρ h, show cutGraph P g g' j r (ρ h) = _ by rw [cutGraph_of_ne n₁ n₂, e]; rfl,
        fun q hq => ?_⟩
      obtain ⟨q, rfl⟩ := ρ.surjective q
      rcases eq_or_ne q g with rfl | m₁
      · rw [cutGraph_left] at hq
        simp [cutPosition, Fin.ext_iff] at hq
      rcases eq_or_ne q g' with rfl | m₂
      · rw [cutGraph_right hne] at hq
        simp [cutPosition, Fin.ext_iff] at hq
      rw [cutGraph_of_ne m₁ m₂] at hq
      rcases hPq : P q with q₂ | c
      · rw [hPq] at hq; cases hq
      · rw [hPq] at hq
        have : c = a := by simpa [cutPosition, Fin.ext_iff] using Sum.inr.inj hq
        rw [hu q (this ▸ hPq)]
    · refine ⟨ρ g', cutGraph_right hne, fun q hq => ?_⟩
      obtain ⟨q, rfl⟩ := ρ.surjective q
      rcases eq_or_ne q g' with rfl | m₂
      · rfl
      rcases eq_or_ne q g with rfl | m₁
      · rw [cutGraph_left] at hq
        simp at hq
      rw [cutGraph_of_ne m₁ m₂] at hq
      rcases hPq : P q with q₂ | c <;> rw [hPq] at hq
      · cases hq
      · simp [cutPosition, Fin.ext_iff] at hq
    · refine ⟨ρ g, cutGraph_left, fun q hq => ?_⟩
      obtain ⟨q, rfl⟩ := ρ.surjective q
      rcases eq_or_ne q g with rfl | m₁
      · rfl
      rcases eq_or_ne q g' with rfl | m₂
      · rw [cutGraph_right hne] at hq
        simp at hq
      rw [cutGraph_of_ne m₁ m₂] at hq
      rcases hPq : P q with q₂ | c <;> rw [hPq] at hq
      · cases hq
      · simp [cutPosition, Fin.ext_iff] at hq

variable (hP : IsGraph V G τ l P) (hg : P g = Sum.inl g') (hgA : g.field = Sum.inl j)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hP hg hgA in
/-- The other end of the edge. -/
theorem cut_partner : P g' = Sum.inl g ∧ g'.field = Sum.inr j ∧ g' ≠ g := by
  obtain ⟨e, hj, -⟩ := hP.1 g g' hg
  have hf : g'.field = Sum.inr j := by
    rcases hj with ⟨i, h₁, h₂⟩ | ⟨i, h₁, h₂⟩
    · rw [hgA] at h₁; rw [h₂, Sum.inl.inj h₁]
    · rw [hgA] at h₁; cases h₁
  exact ⟨e, hf, fun he => by rw [he, hgA] at hf; cases hf⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hP hg hgA in
/-- An edge of a graph may be cut. -/
theorem isCuttable_of_isGraph : IsCuttable P g g' j :=
  have h := cut_partner hP hg hgA
  ⟨hg, h.1, hgA, h.2.1, fun u u' _ _ e => hP.1 u u' e, hP.2.1, hP.2.2⟩

variable (V j r) in
/-- The slots on the longer list. -/
abbrev cutSlot : GraphSlot V G τ l → GraphSlot V G τ (cutList l j r) :=
  slotTransport V boundaryPositions_cutList block_cutList τ

/-- The keys of the graph before, on the longer list. -/
def cutKey (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (j : ι) (r : G.Res) :
    GraphSlot V G τ (cutList l j r) → ℕ :=
  slotKey fun h => HalfEdge.rank P ((cutRelabel V j r).symm h)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The keys of the graph before are carried over. -/
theorem cutKey_cutSlot (s : GraphSlot V G τ l) :
    cutKey P j r (cutSlot V j r s) = slotKey (HalfEdge.rank P) s := by
  rcases s with (v | b) | h
  · rfl
  · rfl
  · exact congrArg (HalfEdge.rank P) ((cutRelabel V j r).symm_apply_apply h)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The order of the action** is that of the graph before. -/
theorem sortingSign_actionSlots_cut :
    sortingSign (keyed slotItemDegree (cutKey P j r) (actionSlots V G τ (cutList l j r))) =
      sortingSign (actionOrder V G τ l (HalfEdge.rank P)) := by
  rw [cutKey, ← actionOrder_eq_keyed, actionOrder_relabel boundaryPositions_cutList block_cutList]
  congr 2
  funext h
  exact congrArg (HalfEdge.rank P) ((cutRelabel V j r).symm_apply_apply h)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The transport of slots is injective. -/
theorem cutSlot_injective : Function.Injective (cutSlot V (G := G) (τ := τ) (l := l) j r) :=
  Sum.map_injective.2 ⟨Sum.map_injective.2 ⟨Function.injective_id, Fin.cast_injective _⟩,
    (cutRelabel V j r).injective⟩

variable {pre post : List (GraphSlot V G τ l)}
  (hsplit : graphSlots V G τ l P = pre ++ Sum.inr g :: post)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hP hg hgA hsplit in
/-- The slots other than that of the edge hold neither of its ends. -/
theorem ne_of_mem_cut {s : GraphSlot V G τ l} (hs : s ∈ pre ++ post) :
    s ≠ Sum.inr g ∧ s ≠ Sum.inr g' := by
  obtain ⟨hg', hfg', -⟩ := cut_partner hP hg hgA
  have hnd := nodup_graphSlots P
  rw [hsplit] at hnd
  have hnd' := List.nodup_cons.mp (List.perm_middle.nodup_iff.mp hnd)
  refine ⟨fun he => hnd'.1 (he ▸ hs), fun he => ?_⟩
  have hmem : Sum.inr g' ∈ graphSlots V G τ l P := by
    rw [hsplit]
    rcases List.mem_append.mp (he ▸ hs) with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  simp [graphSlots, HalfEdge.hasFactor, hg', hfg'] at hmem

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hP hg hgA hsplit in
/-- The slots of the cut graph. -/
theorem cutSlots_perm :
    (pre.map (cutSlot V j r) ++ cutSlot V j r (Sum.inr g) :: cutSlot V j r (Sum.inr g') ::
        post.map (cutSlot V j r)).Perm
      (graphSlots V G τ (cutList l j r) (cutGraph P g g' j r)) := by
  classical
  obtain ⟨hg', hfg', hne⟩ := cut_partner hP hg hgA
  have hnd := nodup_graphSlots P
  rw [hsplit] at hnd
  have hnot : Sum.inr g' ∉ pre ++ Sum.inr g :: post := by
    rw [← hsplit]
    simp [graphSlots, HalfEdge.hasFactor, hg', hfg']
  have hperm : (pre ++ Sum.inr g :: Sum.inr g' :: post).Perm
      (Sum.inr g' :: (pre ++ Sum.inr g :: post)) := by
    rw [show pre ++ Sum.inr g :: Sum.inr g' :: post = (pre ++ [Sum.inr g]) ++ Sum.inr g' :: post by simp,
      show pre ++ Sum.inr g :: post = (pre ++ [Sum.inr g]) ++ post by simp]
    exact List.perm_middle
  have hmap : pre.map (cutSlot V j r) ++ cutSlot V j r (Sum.inr g) ::
      cutSlot V j r (Sum.inr g') :: post.map (cutSlot V j r) =
        (pre ++ Sum.inr g :: Sum.inr g' :: post).map (cutSlot V j r) := by simp
  rw [hmap]
  refine (List.perm_ext_iff_of_nodup
    ((hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnot, hnd⟩)).map cutSlot_injective)
    (nodup_graphSlots _)).mpr fun s => ?_
  have hfac : ∀ h, HalfEdge.hasFactor (cutGraph P g g' j r) (cutRelabel V j r h) =
      (HalfEdge.hasFactor P h || decide (h = g')) := fun h => by
    rcases eq_or_ne h g with rfl | n₁
    · simp [HalfEdge.hasFactor, cutGraph_left, hgA]
    rcases eq_or_ne h g' with rfl | n₂
    · simp [HalfEdge.hasFactor, cutGraph_right hne]
    rw [HalfEdge.hasFactor, cutGraph_of_ne n₁ n₂, field_relabel, HalfEdge.hasFactor]
    rcases P h <;> simp [n₂]
  rw [(hperm.map _).mem_iff, List.map_cons, List.mem_cons, ← hsplit, List.mem_map]
  constructor
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨cutRelabel V j r g',
        List.mem_filter.mpr ⟨mem_insertionList _, by rw [hfac]; simp⟩, rfl⟩)
    · rcases t with (v | b) | h
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩))
      · simp only [graphSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
          and_false, exists_false, false_or, exists_eq_right, List.mem_filter] at ht
        exact List.mem_append_right _ (List.mem_map.mpr ⟨cutRelabel V j r h,
          List.mem_filter.mpr ⟨mem_insertionList _, by rw [hfac, ht.2]; rfl⟩, rfl⟩)
  · intro hs
    rcases s with (v | b) | h
    · exact Or.inr ⟨Sum.inl (Sum.inl v), List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)), rfl⟩
    · exact Or.inr ⟨Sum.inl (Sum.inr (Fin.cast (boundaryCount_relabel boundaryPositions_cutList) b)),
        List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩)), rfl⟩
    · obtain ⟨h, rfl⟩ := (cutRelabel V j r).surjective h
      simp only [graphSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
        and_false, exists_false, false_or, exists_eq_right, List.mem_filter, hfac, Bool.or_eq_true,
        decide_eq_true_eq] at hs
      rcases hs.2 with hs | rfl
      · exact Or.inr ⟨Sum.inr h, List.mem_append_right _ (List.mem_map.mpr ⟨h,
          List.mem_filter.mpr ⟨mem_insertionList h, hs⟩, rfl⟩), rfl⟩
      · exact Or.inl rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hP hg hgA hsplit in
/-- The slots of the cut graph stand by the keys of the graph before. -/
theorem pairwise_cutSlots :
    ((pre.map (cutSlot V j r) ++ cutSlot V j r (Sum.inr g) :: cutSlot V j r (Sum.inr g') ::
        post.map (cutSlot V j r)).flatMap (slotBlock (cutGraph P g g' j r))).Pairwise
      fun s s' => cutKey P j r s < cutKey P j r s' := by
  obtain ⟨hg', hfg', hne⟩ := cut_partner hP hg hgA
  have hother : ∀ s ∈ pre ++ post,
      slotBlock (cutGraph P g g' j r) (cutSlot V j r s) =
        (slotBlock P s).map (cutSlot V j r) := fun s hs => by
    obtain ⟨n₁, n₂⟩ := ne_of_mem_cut hP hg hgA hsplit hs
    rcases s with v | h
    · rcases v with v | b <;> rfl
    · show Sum.inr (cutRelabel V j r h) :: _ = _
      rw [cutGraph_of_ne (fun e => n₁ (congrArg Sum.inr e)) fun e => n₂ (congrArg Sum.inr e)]
      rcases hPh : P h with h' | c <;>
        simp only [slotBlock, hPh, Sum.map_inl, Sum.map_inr, Sum.getLeft?_inl, Sum.getLeft?_inr] <;> rfl
  have hlist : (pre.map (cutSlot V j r) ++ cutSlot V j r (Sum.inr g) ::
      cutSlot V j r (Sum.inr g') :: post.map (cutSlot V j r)).flatMap
        (slotBlock (cutGraph P g g' j r)) =
      ((pre ++ Sum.inr g :: post).flatMap (slotBlock P)).map (cutSlot V j r) := by
    simp only [List.flatMap_append, List.flatMap_cons, List.map_append, List.flatMap_map,
      List.map_flatMap]
    rw [List.flatMap_congr fun s hs => hother s (List.mem_append_left _ hs),
      List.flatMap_congr fun s hs => hother s (List.mem_append_right _ hs)]
    show _ ++ ((Sum.inr (cutRelabel V j r g) ::
      ((cutGraph P g g' j r (cutRelabel V j r g)).getLeft?.map Sum.inr).toList) ++
      ((Sum.inr (cutRelabel V j r g') ::
        ((cutGraph P g g' j r (cutRelabel V j r g')).getLeft?.map Sum.inr).toList) ++ _)) = _
    rw [cutGraph_left, cutGraph_right hne]
    simp [slotBlock, hg]
    exact ⟨rfl, rfl⟩
  rw [hlist, List.pairwise_map, ← hsplit]
  exact (pairwise_slotKey_rank hP).imp fun h => by rwa [cutKey_cutSlot, cutKey_cutSlot]

end BVBFV
