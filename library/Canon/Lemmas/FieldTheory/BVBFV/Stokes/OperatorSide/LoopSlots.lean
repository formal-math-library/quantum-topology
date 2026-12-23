/-
The factors of graphs with a short loop under a change of its vertex.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.LoopChange
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.LoopContraction

/-!
# The slots under a change of the vertex of a loop

A change of the vertex carries the slots to slots, with the same degrees, parameters and forms
outside the loop and the coefficient at the vertex.

## Main definitions

* `BVBFV.cutSlotEquiv`: the slots on the longer list.
* `BVBFV.VertexChange.slotMap`: the slots under a change.
* `BVBFV.LoopConfiguration.loopSlots`: the two ends and the coefficient at the vertex.

## Main results

* `BVBFV.VertexChange.slotHom_slotMap`, `BVBFV.VertexChange.slotItemDegree_slotMap`
* `BVBFV.VertexChange.mem_graphSlots_slotMap`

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
  {ι : Type} {G : GaugeData n M N} {k : ℕ}
  {V : Interaction n M ι} {l : List (G.variables ι).Point}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Membership among the slots of joins. -/
theorem mem_graphSlots_iff {τ : Fin k → V.Monomial}
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (s : GraphSlot V G τ l) :
    s ∈ graphSlots V G τ l P ↔ ∀ h, s = Sum.inr h → HalfEdge.hasFactor P h := by
  rcases s with (u | b) | h
  · exact iff_of_true (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩))) fun _ e => by cases e
  · exact iff_of_true (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩))) fun _ e => by cases e
  · simp [graphSlots, mem_insertionList]

variable (V) in
/-- The slots on the list with two coordinates in front. -/
def cutSlotEquiv (τ : Fin k → V.Monomial) (j : ι) (r : G.Res) :
    GraphSlot V G τ l ≃ GraphSlot V G τ (cutList l j r) :=
  Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _)
    (finCongr (boundaryCount_relabel (boundaryPositions_cutList (l := l) (j := j) (r := r))).symm))
    (cutRelabel V j r)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- It is the transport of the slots. -/
theorem cutSlotEquiv_apply {τ : Fin k → V.Monomial} (j : ι) (r : G.Res) (s : GraphSlot V G τ l) :
    cutSlotEquiv V τ j r s = cutSlot V j r s := by
  rcases s with (u | b) | h <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degrees of the items are those on the list. -/
theorem slotItemDegree_cutSlot {τ : Fin k → V.Monomial} (j : ι) (r : G.Res)
    (s : GraphSlot V G τ l) :
    slotItemDegree (cutSlot V j r s) = slotItemDegree s := by
  rcases s with (u | b) | h
  · rfl
  · exact congrArg (fun z : Bool × List ι => compositeDegree n z.1 z.2.length)
      (blockAt_relabel boundaryPositions_cutList block_cutList b)
  · exact congrArg (fieldDegree n) (field_relabel _ _ h)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The items in the order of the action are those on the list. -/
theorem actionSlots_cutList {τ : Fin k → V.Monomial} (j : ι) (r : G.Res) :
    actionSlots V G τ (cutList l j r) = (actionSlots V G τ l).map (cutSlot V j r) := by
  have hc := boundaryCount_relabel (boundaryPositions_cutList (l := l) (j := j) (r := r))
  have hfin : List.finRange (boundaryCount G (cutList l j r)) =
      (List.finRange (boundaryCount G l)).map (Fin.cast hc.symm) := by
    apply List.ext_getElem <;> simp [hc]
  simp only [actionSlots, List.map_append, List.map_flatMap, List.map_cons, List.map_map]
  congr 1
  · refine List.flatMap_congr fun u _ => ?_
    simp only [bulkInsertions, List.map_map]
    rfl
  · rw [hfin, List.flatMap_map]
    refine List.flatMap_congr fun b _ => ?_
    have e := blockAt_relabel (boundaryPositions_cutList (l := l) (j := j) (r := r)) block_cutList b
    have hlen : (blockAt G (cutList l j r) (Fin.cast hc.symm b)).2.length =
        (blockAt G l b).2.length := congrArg (fun z => z.2.length) e
    simp only [boundaryInsertions, List.map_map]
    rw [show List.finRange (blockAt G (cutList l j r) (Fin.cast hc.symm b)).2.length =
      (List.finRange (blockAt G l b).2.length).map (Fin.cast hlen.symm) by
        apply List.ext_getElem <;> simp [hlen], List.map_map]
    rfl

variable {v : Fin k} {x y : LoopConfiguration V l v}

namespace LoopConfiguration

/-- The `A`-end, the `B`-end and the coefficient at the vertex of the loop. -/
def loopSlots (x : LoopConfiguration V l v) : List (GraphSlot V G x.monomial l) :=
  [Sum.inr (Sum.inl ⟨v, x.start⟩), Sum.inr (Sum.inl ⟨v, x.finish⟩), Sum.inl (Sum.inl v)]

/-- The graph with the loop cut. -/
abbrev cut (x : LoopConfiguration V l v) (r : G.Res) :
    HalfEdge V G x.monomial (cutList l x.component r) →
      HalfEdge V G x.monomial (cutList l x.component r) ⊕
        Fin (cutList l x.component r).length :=
  cutGraph x.joins (Sum.inl ⟨v, x.start⟩) (Sum.inl ⟨v, x.finish⟩) x.component r

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- It is a graph. -/
theorem isGraph_cut (x : LoopConfiguration V l v) (r : G.Res) :
    IsGraph V G x.monomial (cutList l x.component r) (x.cut r) :=
  isGraph_cutGraph x.cuttable

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A leaf carries a residual variable. -/
theorem block_of_leaf (x : LoopConfiguration V l v) (h : HalfEdge V G x.monomial l)
    (a : Fin l.length) (e : x.joins h = Sum.inr a) :
    CompositeIndex.block? (l.get a).1 = none := by
  obtain ⟨i, r, ⟨-, hl⟩ | ⟨-, hl⟩⟩ := x.cuttable.leaf h a e <;> rw [hl] <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertions with a factor after cutting. -/
theorem hasFactor_cut (x : LoopConfiguration V l v) (r : G.Res)
    (h : HalfEdge V G x.monomial l) :
    HalfEdge.hasFactor (x.cut r) (cutRelabel V x.component r h) =
      (HalfEdge.hasFactor x.joins h || decide (h = Sum.inl ⟨v, x.finish⟩)) := by
  have hc := x.cuttable
  rcases eq_or_ne h (Sum.inl ⟨v, x.start⟩) with rfl | n₁
  · simp [HalfEdge.hasFactor, cut, cutGraph_left, hc.field_left]
  rcases eq_or_ne h (Sum.inl ⟨v, x.finish⟩) with rfl | n₂
  · simp [HalfEdge.hasFactor, cut, cutGraph_right hc.ne]
  rw [HalfEdge.hasFactor, cut, cutGraph_of_ne n₁ n₂, field_relabel, HalfEdge.hasFactor]
  rcases x.joins h <;> simp [n₂]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The loop slots are slots of the cut graph. -/
theorem mem_graphSlots_cut_of_loopSlots (x : LoopConfiguration V l v) (r : G.Res)
    {s : GraphSlot V G x.monomial l} (hs : s ∈ x.loopSlots) :
    cutSlot V x.component r s ∈
      graphSlots V G x.monomial (cutList l x.component r) (x.cut r) := by
  rw [mem_graphSlots_iff]
  intro h e
  simp only [loopSlots, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · cases e
    rw [hasFactor_cut]
    simp [HalfEdge.hasFactor, x.cuttable.field_left]
  · cases e
    rw [hasFactor_cut]
    simp
  · cases e

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The blocks of the loop slots after cutting are single. -/
theorem slotBlock_cut_of_mem (x : LoopConfiguration V l v) (r : G.Res)
    {s : GraphSlot V G x.monomial l} (hs : s ∈ x.loopSlots) :
    slotBlock (x.cut r) (cutSlot V x.component r s) = [cutSlot V x.component r s] := by
  simp only [loopSlots, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · show Sum.inr (cutRelabel V x.component r _) :: _ = _
    rw [cut, cutGraph_left]
    rfl
  · show Sum.inr (cutRelabel V x.component r _) :: _ = _
    rw [cut, cutGraph_right x.cuttable.ne]
    rfl
  · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The blocks of the other slots are those before cutting. -/
theorem slotBlock_cut_of_notMem (x : LoopConfiguration V l v) (r : G.Res)
    {s : GraphSlot V G x.monomial l} (hs : s ∉ x.loopSlots) :
    slotBlock (x.cut r) (cutSlot V x.component r s) =
      (slotBlock x.joins s).map (cutSlot V x.component r) := by
  rcases s with u | h
  · rcases u with u | b <;> rfl
  have n₁ : h ≠ Sum.inl ⟨v, x.start⟩ := fun e => hs (by simp [loopSlots, e])
  have n₂ : h ≠ Sum.inl ⟨v, x.finish⟩ := fun e => hs (by simp [loopSlots, e])
  show Sum.inr (cutRelabel V x.component r h) :: _ = _
  rw [cut, cutGraph_of_ne n₁ n₂]
  rcases hx : x.joins h with u | u <;> simp [slotBlock, hx] <;>
    first | rfl | exact ⟨rfl, rfl⟩

end LoopConfiguration

namespace VertexChange

/-- The slots under a change. -/
def slotMap (c : VertexChange x y) : GraphSlot V G x.monomial l ≃ GraphSlot V G y.monomial l :=
  Equiv.sumCongr (Equiv.refl _) (vertexwiseInsertion c.equiv)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The loop slots correspond. -/
theorem map_loopSlots (c : VertexChange x y) : x.loopSlots.map c.slotMap = y.loopSlots := by
  simp [LoopConfiguration.loopSlots, slotMap, vertexwiseInsertion, c.map_start, c.map_finish]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Being a loop slot is kept. -/
theorem mem_loopSlots_iff (c : VertexChange x y) (s : GraphSlot V G x.monomial l) :
    c.slotMap s ∈ y.loopSlots ↔ s ∈ x.loopSlots := by
  rw [← c.map_loopSlots, List.mem_map]
  exact ⟨fun ⟨t, ht, e⟩ => c.slotMap.injective e ▸ ht, fun h => ⟨s, h, rfl⟩⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Off the vertex the fields are the same. -/
theorem field_off (c : VertexChange x y) (u : Fin k) (hu : u ≠ v)
    (p : Fin (V.arity (x.monomial u))) :
    V.field (y.monomial u) (c.equiv u p) = V.field (x.monomial u) p := by
  have key : ∀ (t t' : V.Monomial) (_ : t = t') (p : Fin (V.arity t))
      (q : Fin (V.arity t')), q.1 = p.1 → V.field t' q = V.field t p := by
    rintro t t' rfl p q hq
    rw [Fin.ext hq]
  exact key _ _ (c.monomial_eq u hu) p _ (c.val_eq u hu p)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The kinds of the fields are kept. -/
theorem isRight_field (c : VertexChange x y) (h : HalfEdge V G x.monomial l) :
    (vertexwiseInsertion c.equiv h).field.isRight = h.field.isRight := by
  rcases h with ⟨u, p⟩ | h
  · show (V.field (y.monomial u) (c.equiv u p)).isRight = (V.field (x.monomial u) p).isRight
    by_cases hu : u = v
    · subst hu
      by_cases h₁ : p = x.start
      · rw [h₁, c.map_start, x.field_ends.1, y.field_ends.1]; rfl
      by_cases h₂ : p = x.finish
      · rw [h₂, c.map_finish, x.field_ends.2, y.field_ends.2]; rfl
      rw [c.field_eq p h₁ h₂]
    · rw [c.field_off u hu p]
  · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The degrees of the items are kept.** -/
theorem slotItemDegree_slotMap (c : VertexChange x y) (s : GraphSlot V G x.monomial l) :
    slotItemDegree (c.slotMap s) = slotItemDegree s := by
  rcases s with (u | b) | h
  · show (V.coeffDegree (y.monomial u) : ℤ) = (V.coeffDegree (x.monomial u) : ℤ)
    by_cases hu : u = v
    · subst hu; rw [c.coeffDegree_eq]
    · rw [c.monomial_eq u hu]
  · rfl
  · rcases h with ⟨u, p⟩ | h
    · show fieldDegree n (V.field (y.monomial u) (c.equiv u p)) =
        fieldDegree n (V.field (x.monomial u) p)
      by_cases hu : u = v
      · subst hu; exact c.fieldDegree_eq p
      · rw [c.field_off u hu p]
    · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The blocks correspond. -/
theorem slotBlock_slotMap (c : VertexChange x y) (s : GraphSlot V G x.monomial l) :
    slotBlock y.joins (c.slotMap s) = (slotBlock x.joins s).map c.slotMap := by
  rcases s with u | h
  · rfl
  · show Sum.inr (vertexwiseInsertion c.equiv h) :: _ = _
    rw [c.joins_eq]
    rcases hx : x.joins h with u | u <;> simp [slotBlock, hx, slotMap]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The slots of the cut graphs correspond.** -/
theorem mem_graphSlots_slotMap (c : VertexChange x y) (r : G.Res)
    (s : GraphSlot V G x.monomial l) :
    cutSlot V y.component r (c.slotMap s) ∈
        graphSlots V G y.monomial (cutList l y.component r) (y.cut r) ↔
      cutSlot V x.component r s ∈
        graphSlots V G x.monomial (cutList l x.component r) (x.cut r) := by
  rw [mem_graphSlots_iff, mem_graphSlots_iff]
  rcases s with u | h
  · exact iff_of_true (fun _ e => by cases e) fun _ e => by cases e
  have key : HalfEdge.hasFactor (y.cut r) (cutRelabel V y.component r (vertexwiseInsertion c.equiv h)) =
      HalfEdge.hasFactor (x.cut r) (cutRelabel V x.component r h) := by
    rw [LoopConfiguration.hasFactor_cut, LoopConfiguration.hasFactor_cut, HalfEdge.hasFactor,
      HalfEdge.hasFactor, c.joins_eq, c.isRight_field]
    have hfin : vertexwiseInsertion (G := G) (l := l) c.equiv (Sum.inl ⟨v, x.finish⟩) =
        Sum.inl ⟨v, y.finish⟩ := by
      simp [vertexwiseInsertion, c.map_finish]
    have : decide (vertexwiseInsertion c.equiv h = Sum.inl ⟨v, y.finish⟩) =
        decide (h = Sum.inl ⟨v, x.finish⟩) := by
      rw [← hfin, decide_eq_decide]
      exact (vertexwiseInsertion c.equiv).injective.eq_iff
    rw [this]
    rcases x.joins h <;> rfl
  constructor
  · rintro H g ⟨⟩
    exact key ▸ H _ rfl
  · rintro H g ⟨⟩
    exact key.symm ▸ H _ rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The factors off the loop are kept.** -/
theorem slotHom_slotMap (c : VertexChange x y) {s : GraphSlot V G x.monomial l}
    (hs : s ∉ x.loopSlots) (z : Fin k → M) (w : Fin (boundaryCount G l) → N) :
    slotHom y.joins z w (c.slotMap s) = slotHom x.joins z w s ∧
      slotData y.joins (c.slotMap s) = slotData x.joins s := by
  rcases s with (u | b) | h
  · have hu : u ≠ v := fun e => hs (by simp [LoopConfiguration.loopSlots, e])
    refine ⟨?_, ?_⟩
    · show HomForm.comp (V.coeffAt (y.monomial u) (z u)) _ =
        HomForm.comp (V.coeffAt (x.monomial u) (z u)) _
      rw [c.monomial_eq u hu]
    · show ((V.coeffDegree (y.monomial u) : ℤ), _) = ((V.coeffDegree (x.monomial u) : ℤ), _)
      rw [c.monomial_eq u hu]
      rfl
  · exact ⟨rfl, rfl⟩
  · rcases hx : x.joins h with h₁ | a
    · refine ⟨?_, ?_⟩
      · show (⟨insertionDegree _, insertionFormAt z w (vertexwiseInsertion c.equiv h) _⟩ : HomForm _) =
          ⟨insertionDegree _, insertionFormAt z w h _⟩
        rw [c.joins_eq, hx]
        rcases h with h | h <;> rcases h₁ with g | g <;> rfl
      · simp [slotData, slotMap, slotDegree, slotPosition, c.joins_eq, hx, insertionDegree]
    · refine ⟨?_, ?_⟩
      · show (⟨insertionDegree _, insertionFormAt z w (vertexwiseInsertion c.equiv h) _⟩ : HomForm _) =
          ⟨insertionDegree _, insertionFormAt z w h _⟩
        rw [c.joins_eq, hx]
        rcases h with h | h <;> rfl
      · simp [slotData, slotMap, slotDegree, slotPosition, c.joins_eq, hx, insertionDegree]

end VertexChange

end BVBFV
