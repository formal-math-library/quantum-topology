/-
The order of the factors of a graph split along a cluster.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Split
import Mathlib.Data.Sum.Order

/-!
# The factors of a split graph, outer ones first

The factors of a graph glued from joins inside a cluster and an outer graph are those of the outer
graph followed by the internal factors of the cluster.  In this order each edge has its `A`-end
first.

## Main definitions

* `BVBFV.OuterSlot`: the places of factors and items of an outer graph.
* `BVBFV.outerSlot`, `BVBFV.innerSlot`: their places in the whole graph.
* `BVBFV.outerFactorSlots`, `BVBFV.innerFactorSlots`: the places with a factor, in order.
* `BVBFV.splitKey`: the keys of this order.

## Main results

* `BVBFV.splitFactorSlots_perm`: these are all factors of the glued graph.
* `BVBFV.pairwise_splitKey`: their items follow the keys.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type}

variable (V : Interaction n M ι) (G : GaugeData n M N) (r : ℕ) {o : ℕ}

/-- A place in an outer graph: a vertex, a numbered external insertion of the cluster or an
insertion at an outer vertex. -/
abbrev OuterSlot (τ' : Fin o → V.Monomial) (l : List (G.variables ι).Point) : Type :=
  (Fin o ⊕ Fin (boundaryCount G l)) ⊕ (Fin r ⊕ HalfEdge V G τ' l)

variable {V G r} {K j : ℕ} {l : List (G.variables ι).Point} {τ' : Fin o → V.Monomial}

/-- The place of an insertion in the order of the outer graph: the numbered ones first. -/
def outerPlace : Fin r ⊕ HalfEdge V G τ' l → ℕ :=
  Sum.elim Fin.val fun g => r + g.position

/-- The rank of an insertion of an outer graph. -/
def outerRank (w : Fin r → ι ⊕ ι)
    (P : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length)
    (a : Fin r ⊕ HalfEdge V G τ' l) : ℕ :=
  o + boundaryCount G l +
    match P a, slotField w a with
    | Sum.inl a', Sum.inr _ => 2 * outerPlace a' + 1
    | _, _ => 2 * outerPlace a

/-- An insertion of an outer graph has a factor: it is a leaf or the `A`-end of an edge. -/
def outerHasFactor (w : Fin r → ι ⊕ ι)
    (P : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length)
    (a : Fin r ⊕ HalfEdge V G τ' l) : Bool :=
  !((P a).isLeft && (slotField w a).isRight)

/-- The key of a place in an outer graph. -/
def outerItemKey (w : Fin r → ι ⊕ ι)
    (P : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length) :
    OuterSlot V G r τ' l → ℕ
  | Sum.inl (Sum.inl i) => i.1
  | Sum.inl (Sum.inr b) => o + b.1
  | Sum.inr a => outerRank w P a

variable (V G r τ' l) in
/-- The insertions of an outer graph, the numbered ones first. -/
def outerInsertionList : List (Fin r ⊕ HalfEdge V G τ' l) :=
  (List.finRange r).map Sum.inl ++ (insertionList V G τ' l).map Sum.inr

/-- The places of the factors of an outer graph, in order. -/
def outerFactorSlots (w : Fin r → ι ⊕ ι)
    (P : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length) :
    List (OuterSlot V G r τ' l) :=
  ((List.finRange o).map fun i => Sum.inl (Sum.inl i)) ++
    ((List.finRange (boundaryCount G l)).map fun b => Sum.inl (Sum.inr b)) ++
      ((outerInsertionList V G r l τ').filter (outerHasFactor w P)).map Sum.inr

/-- The places are listed in order. -/
theorem pairwise_outerPlace :
    (outerInsertionList V G r l τ').Pairwise fun a a' => outerPlace a < outerPlace a' := by
  simp only [outerInsertionList, List.pairwise_append, List.pairwise_map]
  refine ⟨(List.pairwise_lt_finRange r).imp fun h => h,
    pairwise_position_insertionList.imp fun h => Nat.add_lt_add_left h r, fun a ha a' ha' => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 ha'
  simp only [outerPlace, Sum.elim_inl, Sum.elim_inr]
  omega

/-- All insertions are listed. -/
theorem mem_outerInsertionList (a : Fin r ⊕ HalfEdge V G τ' l) :
    a ∈ outerInsertionList V G r l τ' := by
  rcases a with i | g <;> simp [outerInsertionList, mem_insertionList]

variable (e : Fin (j + 2) ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point))}
  (s : {g // Q g = none} ≃ Fin r)

/-- A place of an outer graph in the whole graph. -/
def outerSlot : OuterSlot V G r (fun i => τ (e (Sum.inr i))) l → GraphSlot V G τ l
  | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl (e (Sum.inr i)))
  | Sum.inl (Sum.inr b) => Sum.inl (Sum.inr b)
  | Sum.inr a => Sum.inr (slotInsertion e s a)

/-- A place in the cluster in the whole graph. -/
def innerSlot :
    GraphSlot V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
      GraphSlot V G τ l
  | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl (e (Sum.inl i)))
  | Sum.inl (Sum.inr b) => b.elim0
  | Sum.inr g => Sum.inr (clusterInsertion e g)

variable (Q) in
/-- The places of the internal factors of a cluster, in order. -/
def innerFactorSlots :
    List (GraphSlot V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)) :=
  ((List.finRange (j + 2)).map fun i => Sum.inl (Sum.inl i)) ++
    ((insertionList V G _ ([] : List (G.variables ι).Point)).filter fun g =>
      (Q g).isSome && g.field.isLeft).map Sum.inr

open Classical in
/-- The keys of the order with the outer graph first. -/
def splitKey (w : Fin r → ι ⊕ ι)
    (P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
      (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length) :
    GraphSlot V G τ l → ℕ ⊕ₗ ℕ
  | Sum.inl (Sum.inl v) => match e.symm v with
      | Sum.inl i => toLex (Sum.inr i.1)
      | Sum.inr i => toLex (Sum.inl i.1)
  | Sum.inl (Sum.inr b) => toLex (Sum.inl (o + b.1))
  | Sum.inr h => match (insertionSplit e).symm h with
      | Sum.inl g =>
          if hg : Q g = none then toLex (Sum.inl (outerRank w P' (Sum.inl (s ⟨g, hg⟩))))
          else toLex (Sum.inr (collapsedRank V G _ [] Q (fun _ => 0) g))
      | Sum.inr g => toLex (Sum.inl (outerRank w P' (Sum.inr g)))

variable {w : Fin r → ι ⊕ ι}
  {P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
      (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length}

/-- The key of a place of the outer graph. -/
theorem splitKey_outerSlot (a : OuterSlot V G r (fun i => τ (e (Sum.inr i))) l) :
    splitKey e s w P' (outerSlot e s a) = toLex (Sum.inl (outerItemKey w P' a)) := by
  rcases a with (i | b) | (i | g)
  · simp [splitKey, outerSlot, outerItemKey]
  · simp [splitKey, outerSlot, outerItemKey]
  · simp [splitKey, outerSlot, outerItemKey, slotInsertion, (s.symm i).2]
  · simp [splitKey, outerSlot, outerItemKey, slotInsertion]

/-- The key of an internal insertion. -/
theorem splitKey_cluster
    {g g' : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)}
    (hg : Q g = some g') :
    splitKey e s w P' (Sum.inr (clusterInsertion e g)) =
      toLex (Sum.inr (collapsedRank V G _ [] Q (fun _ => 0) g)) := by
  simp [splitKey, hg]

/-- The glued graph has a factor at a slot where the outer one has. -/
theorem hasFactor_slotInsertion (hw : ∀ g, w (s g) = g.1.field)
    (a : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) :
    HalfEdge.hasFactor (glueGraph e s P') (slotInsertion e s a) = outerHasFactor w P' a := by
  rw [HalfEdge.hasFactor, outerHasFactor, glueGraph_slotInsertion, field_slotInsertion e s hw]
  rcases P' a with a' | c <;> simp

/-- The glued graph has a factor inside the cluster at the `A`-ends. -/
theorem hasFactor_clusterInsertion
    {g g' : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)}
    (hg : Q g = some g') :
    HalfEdge.hasFactor (glueGraph e s P') (clusterInsertion e (l := l) g) = g.field.isLeft := by
  rw [HalfEdge.hasFactor, glueGraph_internal e s hg, field_clusterInsertion]
  cases g.field <;> simp

/-- The items at the factor at a slot of the outer graph. -/
theorem slotBlock_slotInsertion (a : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) :
    slotBlock (glueGraph e s P') (Sum.inr (slotInsertion e s a)) =
      (a :: (P' a).getLeft?.toList).map fun a => Sum.inr (slotInsertion e s a) := by
  rw [slotBlock, glueGraph_slotInsertion]
  rcases P' a with a' | c <;> simp

/-- The items at an internal factor. -/
theorem slotBlock_clusterInsertion
    {g g' : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)}
    (hg : Q g = some g') :
    slotBlock (glueGraph e s P') (Sum.inr (clusterInsertion e (l := l) g)) =
      [Sum.inr (clusterInsertion e g), Sum.inr (clusterInsertion e g')] := by
  simp [slotBlock, glueGraph_internal e s hg]

/-- The ranks in the block of an insertion with a factor of an outer graph. -/
theorem outerRank_block (hP' : IsOuterGraph w P')
    {a : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l} (ha : outerHasFactor w P' a) :
    outerRank w P' a = o + boundaryCount G l + 2 * outerPlace a ∧
      ∀ a', P' a = Sum.inl a' →
        outerRank w P' a' = o + boundaryCount G l + (2 * outerPlace a + 1) := by
  refine ⟨?_, fun a' h => ?_⟩
  · rcases hPa : P' a with a' | c <;> rcases hf : slotField w a with i | i <;>
      simp_all [outerRank, outerHasFactor]
  · obtain ⟨e', ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := hP'.1 a a' h <;>
      simp_all [outerRank, outerHasFactor]

/-- The ranks in an internal block. -/
theorem collapsedRank_block
    (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q)
    (key : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) → ℕ)
    {g g' : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)}
    (hg : Q g = some g') (hf : g.field.isLeft) :
    collapsedRank V G _ [] Q key g =
        j + 2 + boundaryCount G ([] : List (G.variables ι).Point) + 2 * g.position ∧
      collapsedRank V G _ [] Q key g' =
        j + 2 + boundaryCount G ([] : List (G.variables ι).Point) + (2 * g.position + 1) := by
  obtain ⟨e', ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := hQ g g' hg
  · simp [collapsedRank, hg, e', h1, h2]
  · simp [h1] at hf

/-- An insertion of a cluster lies among those at its vertices. -/
theorem position_lt_arity
    (g : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)) :
    g.position < ∑ v, V.arity (τ (e (Sum.inl v))) := by
  rcases g with g | g
  · exact position_inl_lt_sum g
  · exact g.1.elim0

/-- The factors of the glued graph, the outer ones first. -/
theorem pairwise_splitKey (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q)
    (hP' : IsOuterGraph w P') :
    (((outerFactorSlots w P').map (outerSlot e s) ++
        (innerFactorSlots e Q).map (innerSlot e)).flatMap
      (slotBlock (glueGraph e s P'))).Pairwise
        fun z z' => splitKey e s w P' z < splitKey e s w P' z' := by
  have hout : ∀ a ∈ outerFactorSlots w P', ∀ z ∈ slotBlock (glueGraph e s P') (outerSlot e s a),
      ∃ c, splitKey e s w P' z = toLex (Sum.inl c) ∧
        outerItemKey w P' a ≤ c ∧ c ≤ outerItemKey w P' a + 1 ∧
          ((∀ a', a ≠ Sum.inr a') → c = outerItemKey w P' a) := by
    intro a ha z hz
    rcases a with v | a
    · rcases v with i | b <;> simp only [outerSlot, slotBlock, List.mem_singleton] at hz <;>
        subst hz
      · exact ⟨i.1, splitKey_outerSlot e s (Sum.inl (Sum.inl i)), le_rfl, Nat.le_succ _, fun _ => rfl⟩
      · exact ⟨o + b.1, splitKey_outerSlot e s (Sum.inl (Sum.inr b)), le_rfl, Nat.le_succ _,
          fun _ => rfl⟩
    · have hf : outerHasFactor w P' a := by
        simp only [outerFactorSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
          and_false, exists_false, false_or, exists_eq_right, List.mem_filter] at ha
        exact ha.2
      obtain ⟨e1, e2⟩ := outerRank_block e hP' hf
      rw [outerSlot, slotBlock_slotInsertion] at hz
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hz
      refine ⟨outerRank w P' a', splitKey_outerSlot e s (Sum.inr a'), ?_, ?_, fun h => absurd rfl (h a)⟩
      all_goals
        rcases List.mem_cons.1 ha' with rfl | ha'
        · simp only [outerItemKey]; omega
        · have := e2 a' (by simpa using ha')
          simp only [outerItemKey]; omega
  have hin : ∀ a ∈ innerFactorSlots e Q,
      ∀ z ∈ slotBlock (glueGraph e s P') (innerSlot e (l := l) a),
      ∃ c, splitKey e s w P' z = toLex (Sum.inr c) ∧
        slotKey (collapsedRank V G _ [] Q fun _ => 0) a ≤ c ∧
          c ≤ slotKey (collapsedRank V G _ [] Q fun _ => 0) a + 1 ∧
          ((∀ g, a ≠ Sum.inr g) → c = slotKey (collapsedRank V G _ [] Q fun _ => 0) a) := by
    intro a ha z hz
    rcases a with (i | b) | g
    · simp only [innerSlot, slotBlock, List.mem_singleton] at hz
      subst hz
      exact ⟨i.1, by simp [splitKey], le_rfl, Nat.le_succ _, fun _ => rfl⟩
    · exact b.elim0
    · simp only [innerFactorSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
        and_false, exists_false, false_or, exists_eq_right, List.mem_filter, Bool.and_eq_true] at ha
      obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 ha.2.1
      obtain ⟨e1, e2⟩ := collapsedRank_block e hQ (fun _ => 0) hg ha.2.2
      rw [innerSlot, slotBlock_clusterInsertion e s hg] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨_, splitKey_cluster e s hg, le_rfl, Nat.le_succ _, fun h => absurd rfl (h g)⟩
      · exact ⟨_, splitKey_cluster e s (hQ g g' hg).1, by simp only [slotKey]; omega,
          by simp only [slotKey]; omega, fun h => absurd rfl (h g)⟩
  rw [List.flatMap_append, List.pairwise_append]
  simp only [List.flatMap_map]
  refine ⟨List.pairwise_flatMap.2 ⟨fun a ha => ?_, ?_⟩, List.pairwise_flatMap.2 ⟨fun a ha => ?_, ?_⟩,
    fun z hz z' hz' => ?_⟩
  · rcases a with v | a
    · rcases v with i | b <;> simp [outerSlot, slotBlock]
    · simp only [outerFactorSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
        and_false, exists_false, false_or, exists_eq_right, List.mem_filter] at ha
      obtain ⟨e1, e2⟩ := outerRank_block e hP' ha.2
      rw [outerSlot, slotBlock_slotInsertion, List.pairwise_map]
      rcases hPa : P' a with a' | c
      · simp only [Sum.getLeft?_inl, Option.toList_some, List.pairwise_pair]
        have h1 := splitKey_outerSlot (w := w) (P' := P') e s (Sum.inr a)
        have h2 := splitKey_outerSlot (w := w) (P' := P') e s (Sum.inr a')
        simp only [outerSlot, outerItemKey] at h1 h2
        rw [h1, h2, Sum.Lex.inl_lt_inl_iff, e1, e2 a' hPa]
        omega
      · simp
  · have hkey : (outerFactorSlots w P').Pairwise fun a a' =>
        outerItemKey w P' a + (if a'.isRight && a.isRight then 1 else 0) < outerItemKey w P' a' := by
      simp only [outerFactorSlots, List.pairwise_append, List.pairwise_map]
      refine ⟨⟨(List.pairwise_lt_finRange o).imp fun {a b} h => by simpa [outerItemKey] using h,
        (List.pairwise_lt_finRange _).imp fun {a b} h => by simpa [outerItemKey] using h,
        fun a ha a' ha' => ?_⟩, ?_, fun a ha a' ha' => ?_⟩
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha'
        simp only [outerItemKey, Sum.isRight_inl, Bool.and_self, Bool.false_eq_true, if_false]
        omega
      · refine (pairwise_outerPlace.filter _).imp_of_mem fun {a a'} ha ha' hlt => ?_
        simp only [outerItemKey, (outerRank_block e hP' (List.mem_filter.1 ha).2).1,
          (outerRank_block e hP' (List.mem_filter.1 ha').2).1, Sum.isRight_inr, Bool.and_self, if_true]
        omega
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha'
        have := (outerRank_block e hP' (List.mem_filter.1 hg).2).1
        rcases List.mem_append.1 ha with ha | ha <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha <;>
          · simp only [outerItemKey, this, Sum.isRight_inl, Bool.and_false, Bool.false_eq_true,
              if_false]
            omega
    refine hkey.imp_of_mem fun {a a'} ha ha' hlt z hz z' hz' => ?_
    obtain ⟨c, hc, hc1, hc2, hc3⟩ := hout a ha z hz
    obtain ⟨c', hc', hc1', hc2', -⟩ := hout a' ha' z' hz'
    rw [hc, hc', Sum.Lex.inl_lt_inl_iff]
    rcases a with v | a
    · have := hc3 (fun _ => by simp)
      simp only [Sum.isRight_inl, Bool.and_false, Bool.false_eq_true, if_false] at hlt
      omega
    · rcases a' with v' | a'
      · exfalso
        have h1 := (outerRank_block e hP' (a := a) (by
          simp only [outerFactorSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
            and_false, exists_false, false_or, exists_eq_right, List.mem_filter] at ha
          exact ha.2)).1
        rcases v' with i | b <;> simp only [outerItemKey] at hlt <;> omega
      · simp only [Sum.isRight_inr, Bool.and_self, if_true] at hlt
        omega
  · rcases a with (i | b) | g
    · simp [innerSlot, slotBlock]
    · exact b.elim0
    · simp only [innerFactorSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
        and_false, exists_false, false_or, exists_eq_right, List.mem_filter, Bool.and_eq_true] at ha
      obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 ha.2.1
      obtain ⟨e1, e2⟩ := collapsedRank_block e hQ (fun _ => 0) hg ha.2.2
      rw [innerSlot, slotBlock_clusterInsertion e s hg, List.pairwise_pair,
        splitKey_cluster e s hg, splitKey_cluster e s (hQ g g' hg).1, Sum.Lex.inr_lt_inr_iff, e1, e2]
      omega
  · have hmem : ∀ g, Sum.inr g ∈ innerFactorSlots e Q →
        collapsedRank V G _ [] Q (fun _ => 0) g =
          j + 2 + boundaryCount G ([] : List (G.variables ι).Point) + 2 * g.position := by
      intro g ha
      simp only [innerFactorSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
        and_false, exists_false, false_or, exists_eq_right, List.mem_filter, Bool.and_eq_true] at ha
      obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 ha.2.1
      exact (collapsedRank_block e hQ (fun _ => 0) hg ha.2.2).1
    have hkey : (innerFactorSlots e Q).Pairwise fun a a' =>
        slotKey (collapsedRank V G _ [] Q fun _ => 0) a + (if a.isRight then 1 else 0) <
          slotKey (collapsedRank V G _ [] Q fun _ => 0) a' := by
      simp only [innerFactorSlots, List.pairwise_append, List.pairwise_map]
      refine ⟨(List.pairwise_lt_finRange _).imp fun {a b} h => by simpa [slotKey] using h,
        (pairwise_position_insertionList.filter _).imp_of_mem fun {a a'} ha ha' hlt => ?_,
        fun a ha a' ha' => ?_⟩
      · simp only [slotKey, hmem a (List.mem_append_right _ (List.mem_map_of_mem ha)),
          hmem a' (List.mem_append_right _ (List.mem_map_of_mem ha')), Sum.isRight_inr, if_true]
        omega
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha'
        simp only [slotKey, hmem g (List.mem_append_right _ (List.mem_map_of_mem hg)),
          Sum.isRight_inl, Bool.false_eq_true, if_false]
        omega
    refine hkey.imp_of_mem fun {a a'} ha ha' hlt z hz z' hz' => ?_
    obtain ⟨c, hc, hc1, hc2, hc3⟩ := hin a ha z hz
    obtain ⟨c', hc', hc1', -, -⟩ := hin a' ha' z' hz'
    rw [hc, hc', Sum.Lex.inr_lt_inr_iff]
    rcases a with v | a
    · have := hc3 (fun _ => by simp)
      simp only [Sum.isRight_inl, Bool.false_eq_true, if_false] at hlt
      omega
    · simp only [Sum.isRight_inr, if_true] at hlt
      omega
  · obtain ⟨a, ha, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨a', ha', hz'⟩ := List.mem_flatMap.1 hz'
    obtain ⟨c, hc, -⟩ := hout a ha z hz
    obtain ⟨c', hc', -⟩ := hin a' ha' z' hz'
    rw [hc, hc']
    exact Sum.Lex.inl_lt_inr c c'

/-- These are the factors of the glued graph. -/
theorem splitFactorSlots_perm (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q)
    (hw : ∀ g, w (s g) = g.1.field) (hP' : IsOuterGraph w P') :
    ((outerFactorSlots w P').map (outerSlot e s) ++ (innerFactorSlots e Q).map (innerSlot e)).Perm
      (graphSlots V G τ l (glueGraph e s P')) := by
  classical
  have hP := isGraph_glueGraph e s hQ hw hP'
  have hnodup : ∀ L : List (GraphSlot V G τ l), ∀ {α : Type} [LinearOrder α]
      (f : GraphSlot V G τ l → α),
      (L.flatMap (slotBlock (glueGraph e s P'))).Pairwise (fun z z' => f z < f z') → L.Nodup := by
    intro L α _ f h
    refine ((List.pairwise_flatMap.1 h).2).imp fun {a a'} h' => ?_
    rintro rfl
    have : a ∈ slotBlock (glueGraph e s P') a := by rcases a with v | g <;> simp [slotBlock]
    exact lt_irrefl _ (h' a this a this)
  refine (List.perm_ext_iff_of_nodup (hnodup _ _ (pairwise_splitKey e s hQ hP'))
    (hnodup _ _ (pairwise_slotKey_rank hP))).2 fun z => ?_
  simp only [outerFactorSlots, innerFactorSlots, graphSlots, List.mem_append, List.mem_map,
    List.mem_filter, List.mem_finRange, true_and, mem_insertionList, mem_outerInsertionList,
    or_assoc]
  rcases z with (v | b) | h
  · obtain ⟨u, rfl⟩ := e.surjective v
    rcases u with i | i
    · exact iff_of_true (Or.inr ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩) (Or.inl ⟨_, rfl⟩)
    · exact iff_of_true (Or.inl ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩) (Or.inl ⟨_, rfl⟩)
  · exact iff_of_true (Or.inl ⟨_, Or.inr (Or.inl ⟨b, rfl⟩), rfl⟩) (Or.inr (Or.inl ⟨_, rfl⟩))
  · simp only [Sum.inr.injEq, exists_eq_right, reduceCtorEq, exists_false, false_or]
    constructor
    · rintro (⟨a, ha | ha | ⟨c, hc, rfl⟩, ha'⟩ | ⟨a, ha | ⟨c, hc, rfl⟩, ha'⟩)
      · obtain ⟨i, rfl⟩ := ha; simp [outerSlot] at ha'
      · obtain ⟨i, rfl⟩ := ha; simp [outerSlot] at ha'
      · obtain rfl := Sum.inr.inj ha'
        rwa [hasFactor_slotInsertion e s hw]
      · obtain ⟨i, rfl⟩ := ha; simp [innerSlot] at ha'
      · obtain rfl := Sum.inr.inj ha'
        simp only [Bool.and_eq_true] at hc
        obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hc.1
        rw [hasFactor_clusterInsertion e s hg]
        exact hc.2
    · intro hf
      rcases slot_or_internal e s h with ⟨a, rfl⟩ | ⟨g, g', rfl, hg⟩
      · exact Or.inl ⟨Sum.inr a, Or.inr (Or.inr ⟨a, by rwa [← hasFactor_slotInsertion e s hw], rfl⟩), rfl⟩
      · exact Or.inr ⟨Sum.inr g, Or.inr ⟨g, by
          simpa [hg, hasFactor_clusterInsertion e s hg] using hf, rfl⟩, rfl⟩

end BVBFV
