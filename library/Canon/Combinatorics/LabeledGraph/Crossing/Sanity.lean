import Canon.Combinatorics.LabeledGraph.Crossing
import Canon.Diagram.Witnesses.Standard
import Canon.Skein.Web.Diagram
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Sign.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Tests for crossings of labeled graphs

General facts. Around a vertex of valency four a cyclic order runs through the four edge
directions and returns after four steps; the edge direction opposite to `e` is the one two steps
after `e`, so the four split into two disjoint pairs of opposite ones. The strand in front at a
crossing is one of these two pairs, the two strands alternate around the vertex, and opposite
edge directions carry labels exchanged by the label involution; in a partially directed graph
each strand enters the crossing on one side and leaves it on the other. A crossing is determined
by its vertex and its marking, a vertex carries exactly two crossings or none, and it carries one
exactly when it has valency four, its edge directions are cyclically ordered and the labels two
steps apart are exchanged by the label involution.

Examples. Two straight strands through one vertex (`cross`): the oriented crossing, its two
markings, and the ways to fail: all four edges directed away from the centre, one strand directed
through the centre and the other not, two adjacent edge directions in front, the external
vertices, a map that is not a cyclic order. Three strands through one vertex (`bouquet`) do not
form a crossing.

Link diagram codes. Every crossing of a code `Diagram.PD` is a crossing of its graph, with the
overcrossing darts in front; the other marking is that of `Diagram.PD.crossingChange`.

Drawn graphs. Every crossing point of a graph with crossings drawn in a manifold, in the sense of
`LabeledManifoldGraph.WithCrossings`, is the vertex of a crossing of the labeled graph of the
drawing, with the two ends marked as passing over in front, for every cyclic order of the ends
around the point in which the two strands alternate; such an order exists.
-/

namespace AbstractLabeledGraph.CrossingSanity

open ExternalVertexChoice (valency)

universe u v

variable {Λ : Type u} {ν : Λ → Λ}

/-! ### The four edge directions around a vertex of valency four -/

/-- If two iterates of a map at a point coincide, every iterate is one of those before the later
of the two. -/
theorem exists_lt_iterate_eq {α : Type*} (f : α → α) (x : α) {i j : ℕ} (hij : i < j)
    (h : f^[i] x = f^[j] x) (k : ℕ) : ∃ m < j, f^[m] x = f^[k] x := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < j
    · exact ⟨k, hk, rfl⟩
    · obtain ⟨m, hm, hm'⟩ := ih (k - j + i) (by omega)
      refine ⟨m, hm, hm'.trans ?_⟩
      rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply]
      congr 1
      omega

/-- Following a cyclic order around a vertex from an edge direction at the vertex stays at the
vertex. -/
theorem tail_iterate (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E} {v : Γ.V}
    (hc : Γ.IsCyclicOrderAt next v) {e : Γ.E} (he : Γ.tail e = v) (k : ℕ) :
    Γ.tail (next^[k] e) = v := by
  induction k with
  | zero => exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hc.1 _ ih

/-- Around a vertex of valency four with a cyclic order, the edge directions met from an edge
direction `e` in fewer than four steps are distinct. -/
theorem iterate_injOn (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E} {v : Γ.V}
    (hval : valency Γ.tail v = 4) (hc : Γ.IsCyclicOrderAt next v) {e : Γ.E} (he : Γ.tail e = v)
    {i j : ℕ} (hi : i < 4) (hj : j < 4) (h : next^[i] e = next^[j] e) : i = j := by
  classical
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this hj hi h.symm (Ne.symm hne) (by omega)
  have hsub : {e' | Γ.tail e' = v} ⊆
      ((Finset.range j).image fun m => next^[m] e : Finset Γ.E) := by
    intro e' he'
    obtain ⟨k, rfl⟩ := hc.2 e e' he he'
    obtain ⟨m, hm, hm'⟩ := exists_lt_iterate_eq next e hij h k
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨m, Finset.mem_range.2 hm, hm'⟩)
  have h4 : (4 : ℕ∞) ≤ ((Finset.range j).image fun m => next^[m] e).card := by
    rw [← Set.encard_coe_eq_coe_finsetCard, ← hval]
    exact Set.encard_le_encard hsub
  have h5 := (Nat.cast_le (α := ℕ∞)).1 (by exact_mod_cast h4 : ((4 : ℕ) : ℕ∞) ≤ _)
  have h6 := Finset.card_image_le (s := Finset.range j) (f := fun m => next^[m] e)
  rw [Finset.card_range] at h6
  omega

/-- Around a vertex of valency four with a cyclic order, every edge direction at the vertex is
met from an edge direction `e` in fewer than four steps. -/
theorem exists_iterate_eq (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E} {v : Γ.V}
    (hval : valency Γ.tail v = 4) (hc : Γ.IsCyclicOrderAt next v) {e : Γ.E} (he : Γ.tail e = v)
    {e' : Γ.E} (he' : Γ.tail e' = v) : ∃ i < 4, next^[i] e = e' := by
  classical
  have hsub : (((Finset.range 4).image fun m => next^[m] e : Finset Γ.E) : Set Γ.E) ⊆
      {e' | Γ.tail e' = v} := by
    intro x hx
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact tail_iterate Γ hc he m
  have hcard : ((Finset.range 4).image fun m => next^[m] e).card = 4 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact iterate_injOn Γ hval hc he (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij
  have heq := (Finset.finite_toSet _).eq_of_subset_of_encard_le hsub (by
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]
    exact hval.le)
  have hmem : e' ∈ (((Finset.range 4).image fun m => next^[m] e : Finset Γ.E) : Set Γ.E) := by
    rw [heq]
    exact he'
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hmem)
  exact ⟨m, Finset.mem_range.1 hm, rfl⟩

/-- Around a vertex of valency four, a cyclic order returns to each edge direction after four
steps. -/
theorem iterate_four (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E} {v : Γ.V}
    (hval : valency Γ.tail v = 4) (hc : Γ.IsCyclicOrderAt next v) {e : Γ.E} (he : Γ.tail e = v) :
    next^[4] e = e := by
  obtain ⟨j, hj, hj'⟩ := exists_iterate_eq Γ hval hc he (tail_iterate Γ hc he 4)
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · exact hj'.symm
  · exfalso
    have h1 : next^[j - 1] (next e) = next^[3] (next e) := by
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
      rw [show (j - 1).succ = j by omega]
      exact hj'
    obtain ⟨k, hk⟩ := hc.2 (next e) e (hc.1 e he) he
    obtain ⟨m, hm, hm'⟩ := exists_lt_iterate_eq next (next e) (by omega : j - 1 < 3) h1 k
    rw [hk, ← Function.iterate_succ_apply] at hm'
    have := iterate_injOn Γ hval hc he (by omega : m.succ < 4) (by omega : 0 < 4) hm'
    omega

/-! ### Opposite edge directions -/

/-- Being opposite is symmetric. -/
theorem areOpposite_comm (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E} {v : Γ.V}
    {e e' : Γ.E} : Γ.AreOpposite next v e e' ↔ Γ.AreOpposite next v e' e :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h3.symm, h5, h4⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h3.symm, h5, h4⟩⟩

/-- Around a vertex of valency four with a cyclic order, the edge direction opposite to `e` is
the one two steps after `e`: each edge direction has exactly one opposite. -/
theorem areOpposite_iff (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E} {v : Γ.V}
    (hval : valency Γ.tail v = 4) (hc : Γ.IsCyclicOrderAt next v) {e e' : Γ.E}
    (he : Γ.tail e = v) : Γ.AreOpposite next v e e' ↔ e' = next (next e) := by
  have h4 : next (next^[3] e) = e :=
    (Function.iterate_succ_apply' next 3 e).symm.trans (iterate_four Γ hval hc he)
  constructor
  · rintro ⟨-, he', hne, h1, h2⟩
    obtain ⟨i, hi, rfl⟩ := exists_iterate_eq Γ hval hc he he'
    interval_cases i
    · exact absurd rfl hne
    · exact absurd rfl h1
    · rfl
    · exact absurd h4 h2
  · rintro rfl
    refine ⟨he, tail_iterate Γ hc he 2, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact absurd (iterate_injOn Γ hval hc he (i := 0) (j := 2) (by omega) (by omega) h)
        (by omega)
    · exact absurd (iterate_injOn Γ hval hc he (i := 1) (j := 2) (by omega) (by omega) h)
        (by omega)
    · exact absurd (iterate_injOn Γ hval hc he (i := 3) (j := 0) (by omega) (by omega) h)
        (by omega)

/-- Around a vertex of valency four with a cyclic order, the four edge directions split into two
pairs of opposite ones: every pair of opposite edge directions is the pair of `e` and the second
edge direction after it, or the pair of the first and the third edge directions after `e`. -/
theorem pair_eq_or_of_areOpposite (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E}
    {v : Γ.V} (hval : valency Γ.tail v = 4) (hc : Γ.IsCyclicOrderAt next v) {e : Γ.E}
    (he : Γ.tail e = v) {a b : Γ.E} (h : Γ.AreOpposite next v a b) :
    ({a, b} : Set Γ.E) = {e, next (next e)} ∨
      ({a, b} : Set Γ.E) = {next e, next (next (next e))} := by
  have h4 : next (next (next (next e))) = e := iterate_four Γ hval hc he
  obtain rfl := (areOpposite_iff Γ hval hc h.1).1 h
  obtain ⟨i, hi, rfl⟩ := exists_iterate_eq Γ hval hc he h.1
  interval_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl
  · left
    show ({next (next e), next (next (next (next e)))} : Set Γ.E) = _
    rw [h4, Set.pair_comm]
  · right
    show ({next (next (next e)), next (next (next (next (next e))))} : Set Γ.E) = _
    rw [h4, Set.pair_comm]

/-- The two pairs of opposite edge directions around a vertex of valency four have no edge
direction in common, and together they are the four edge directions at the vertex. -/
theorem disjoint_pairs_and_union_eq (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E}
    {v : Γ.V} (hval : valency Γ.tail v = 4) (hc : Γ.IsCyclicOrderAt next v) {e : Γ.E}
    (he : Γ.tail e = v) :
    Disjoint ({e, next (next e)} : Set Γ.E) {next e, next (next (next e))} ∧
      ({e, next (next e)} : Set Γ.E) ∪ {next e, next (next (next e))} = {e' | Γ.tail e' = v} := by
  have hinj : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → next^[i] e ≠ next^[j] e := fun i j hi hj hij h =>
    hij (iterate_injOn Γ hval hc he hi hj h)
  constructor
  · rw [Set.disjoint_left]
    rintro x (rfl | rfl) (h | h)
    · exact hinj 0 1 (by omega) (by omega) (by omega) h
    · exact hinj 0 3 (by omega) (by omega) (by omega) h
    · exact hinj 2 1 (by omega) (by omega) (by omega) h
    · exact hinj 2 3 (by omega) (by omega) (by omega) h
  · ext x
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact he
      · exact tail_iterate Γ hc he 2
      · exact tail_iterate Γ hc he 1
      · exact tail_iterate Γ hc he 3
    · intro hx
      obtain ⟨i, hi, rfl⟩ := exists_iterate_eq Γ hval hc he hx
      interval_cases i
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)

/-! ### The marking of a crossing -/

/-- A crossing is determined by its vertex and its strand in front. -/
theorem crossing_ext (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E}
    {c c' : Γ.Crossing next} (hv : c.vertex = c'.vertex) (ho : c.over = c'.over) : c = c' := by
  obtain ⟨x, h1, h2, o, h3, h4⟩ := c
  obtain ⟨x', h1', h2', o', h3', h4'⟩ := c'
  obtain rfl : x = x' := hv
  obtain rfl : o = o' := ho
  rfl

/-- The strand in front at a crossing is one of the two pairs of opposite edge directions at its
vertex: for each edge direction `e` at the vertex it is the pair of `e` and the second edge
direction after `e`, or the pair of the first and the third. -/
theorem over_eq_or (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E}
    (c : Γ.Crossing next) {e : Γ.E} (he : Γ.tail e = c.vertex) :
    c.over = {e, next (next e)} ∨ c.over = {next e, next (next (next e))} := by
  obtain ⟨a, b, hab, ho⟩ := c.exists_over_eq
  rw [ho]
  exact pair_eq_or_of_areOpposite Γ c.valency_eq_four c.isCyclicOrderAt he hab

/-- The strand in front at a crossing consists of two edge directions. -/
theorem encard_over (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E}
    (c : Γ.Crossing next) : c.over.encard = 2 := by
  obtain ⟨a, b, hab, ho⟩ := c.exists_over_eq
  rw [ho]
  exact Set.encard_pair hab.2.2.1

/-- The edge directions of the strand in front start at the vertex of the crossing. -/
theorem tail_eq_of_mem_over (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E}
    (c : Γ.Crossing next) {e : Γ.E} (he : e ∈ c.over) : Γ.tail e = c.vertex := by
  obtain ⟨a, b, hab, ho⟩ := c.exists_over_eq
  rw [ho] at he
  rcases he with rfl | rfl
  · exact hab.1
  · exact hab.2.1

/-- Around the vertex of a crossing the two strands alternate: the edge direction after `e` is
in front exactly when `e` is not. -/
theorem next_mem_over_iff (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E}
    (c : Γ.Crossing next) {e : Γ.E} (he : Γ.tail e = c.vertex) :
    next e ∈ c.over ↔ e ∉ c.over := by
  obtain ⟨hd, -⟩ := disjoint_pairs_and_union_eq Γ c.valency_eq_four c.isCyclicOrderAt he
  rw [Set.disjoint_left] at hd
  rcases over_eq_or Γ c he with h | h
  · rw [h]
    exact ⟨fun h1 => absurd (Or.inl rfl) (hd h1), fun h1 => absurd (Or.inl rfl) h1⟩
  · rw [h]
    exact ⟨fun _ h2 => hd (Or.inl rfl) h2, fun _ => Or.inl rfl⟩

/-- The edge direction opposite to one in front is in front. -/
theorem next_next_mem_over_iff (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E}
    (c : Γ.Crossing next) {e : Γ.E} (he : Γ.tail e = c.vertex) :
    next (next e) ∈ c.over ↔ e ∈ c.over := by
  rw [next_mem_over_iff Γ c (c.isCyclicOrderAt.1 e he), next_mem_over_iff Γ c he, not_not]

/-- At a crossing, the label of the edge direction opposite to `e` is the image of the label of
`e` under the label involution: the two are the two directions of one label along the strand. -/
theorem label_next_next (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E}
    (c : Γ.Crossing next) {e : Γ.E} (he : Γ.tail e = c.vertex) :
    Γ.label (next (next e)) = ν (Γ.label e) := by
  have h := c.label_eq_label_rev e (next (next e))
    ((areOpposite_iff Γ c.valency_eq_four c.isCyclicOrderAt he).2 rfl)
  rw [Γ.label_rev] at h
  rw [h, Γ.involutive]

/-- In a partially directed graph, where the labels are signs exchanged by negation, an edge
direction at a crossing that follows the direction of its edge is opposite to one that goes
against the direction of its edge: the strand enters the crossing on one side and leaves it on
the other. -/
theorem label_next_next_eq_neg_one (Γ : AbstractLabeledGraph.{0, v} SignType Neg.neg)
    {next : Γ.E → Γ.E} (c : Γ.Crossing next) {e : Γ.E} (he : Γ.tail e = c.vertex)
    (h : Γ.label e = 1) : Γ.label (next (next e)) = -1 := by
  rw [label_next_next Γ c he, h]

/-- In a partially directed graph, the edge direction opposite at a crossing to one on an
undirected edge is on an undirected edge. -/
theorem label_next_next_eq_zero_iff (Γ : AbstractLabeledGraph.{0, v} SignType Neg.neg)
    {next : Γ.E → Γ.E} (c : Γ.Crossing next) {e : Γ.E} (he : Γ.tail e = c.vertex) :
    Γ.label (next (next e)) = 0 ↔ Γ.label e = 0 := by
  rw [label_next_next Γ c he]
  cases Γ.label e <;> decide

/-! ### The two crossings at a vertex -/

/-- The crossing at the same vertex with the other strand in front. -/
def flip (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E} (c : Γ.Crossing next) :
    Γ.Crossing next where
  vertex := c.vertex
  valency_eq_four := c.valency_eq_four
  isCyclicOrderAt := c.isCyclicOrderAt
  over := {e | Γ.tail e = c.vertex} \ c.over
  exists_over_eq := by
    obtain ⟨a, b, hab, ho⟩ := c.exists_over_eq
    obtain rfl := (areOpposite_iff Γ c.valency_eq_four c.isCyclicOrderAt hab.1).1 hab
    obtain ⟨hd, hu⟩ := disjoint_pairs_and_union_eq Γ c.valency_eq_four c.isCyclicOrderAt hab.1
    refine ⟨next a, next (next (next a)),
      (areOpposite_iff Γ c.valency_eq_four c.isCyclicOrderAt (c.isCyclicOrderAt.1 a hab.1)).2 rfl,
      ?_⟩
    rw [ho, ← hu, Set.union_sdiff_left, hd.symm.sdiff_eq_left]
  label_eq_label_rev := c.label_eq_label_rev

/-- Exchanging the strands twice gives the crossing back. -/
theorem flip_flip (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E}
    (c : Γ.Crossing next) : flip Γ (flip Γ c) = c := by
  refine crossing_ext Γ rfl ?_
  show {e | Γ.tail e = c.vertex} \ ({e | Γ.tail e = c.vertex} \ c.over) = c.over
  rw [Set.sdiff_sdiff_right_self]
  exact Set.inter_eq_right.2 fun e he => tail_eq_of_mem_over Γ c he

/-- Exchanging the strands changes the crossing. -/
theorem flip_ne (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E}
    (c : Γ.Crossing next) : flip Γ c ≠ c := fun h => by
  obtain ⟨a, b, -, ho⟩ := c.exists_over_eq
  have ha : a ∈ c.over := ho ▸ Set.mem_insert a {b}
  have ha' : a ∈ (flip Γ c).over := by
    rw [h]
    exact ha
  exact ha'.2 ha

/-- A vertex carries at most two crossings: two crossings at one vertex are equal, or each has in
front the strand that the other has behind. -/
theorem eq_or_eq_flip (Γ : AbstractLabeledGraph.{u, v} Λ ν) {next : Γ.E → Γ.E}
    (c c' : Γ.Crossing next) (h : c'.vertex = c.vertex) : c' = c ∨ c' = flip Γ c := by
  obtain ⟨a, b, hab, ho⟩ := c.exists_over_eq
  obtain rfl := (areOpposite_iff Γ c.valency_eq_four c.isCyclicOrderAt hab.1).1 hab
  obtain ⟨hd, hu⟩ := disjoint_pairs_and_union_eq Γ c.valency_eq_four c.isCyclicOrderAt hab.1
  rcases over_eq_or Γ c' (hab.1.trans h.symm) with h' | h'
  · exact Or.inl (crossing_ext Γ h (h'.trans ho.symm))
  · refine Or.inr (crossing_ext Γ h (h'.trans ?_))
    show _ = {e | Γ.tail e = c.vertex} \ c.over
    rw [ho, ← hu, Set.union_sdiff_left, hd.symm.sdiff_eq_left]

/-- A vertex carries a crossing exactly when it has valency four, the edge directions around it
are cyclically ordered, and the edge direction two steps after each edge direction `e` at the
vertex carries the image of the label of `e` under the label involution. -/
theorem exists_crossing_iff (Γ : AbstractLabeledGraph.{u, v} Λ ν) (next : Γ.E → Γ.E) (x : Γ.V) :
    (∃ c : Γ.Crossing next, c.vertex = x) ↔ valency Γ.tail x = 4 ∧ Γ.IsCyclicOrderAt next x ∧
      ∀ e, Γ.tail e = x → Γ.label (next (next e)) = ν (Γ.label e) := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.valency_eq_four, c.isCyclicOrderAt, fun e he => label_next_next Γ c he⟩
  · rintro ⟨hval, hc, hl⟩
    have hne : {e | Γ.tail e = x}.Nonempty := by
      rw [← Set.encard_ne_zero]
      intro h0
      rw [valency, h0] at hval
      exact absurd hval (by decide)
    obtain ⟨e, he⟩ := hne
    refine ⟨⟨x, hval, hc, {e, next (next e)}, ⟨e, next (next e),
      (areOpposite_iff Γ hval hc he).2 rfl, rfl⟩, fun a b hab => ?_⟩, rfl⟩
    obtain rfl := (areOpposite_iff Γ hval hc hab.1).1 hab
    rw [Γ.label_rev, hl a hab.1, Γ.involutive]

/-- In an unoriented graph, whose edge directions all carry one label, every vertex of valency
four around which the edge directions are cyclically ordered carries a crossing. -/
theorem exists_crossing_iff_of_unit (Γ : AbstractLabeledGraph.{0, v} Unit id)
    (next : Γ.E → Γ.E) (x : Γ.V) :
    (∃ c : Γ.Crossing next, c.vertex = x) ↔ valency Γ.tail x = 4 ∧ Γ.IsCyclicOrderAt next x := by
  rw [exists_crossing_iff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun _ _ => rfl⟩⟩

/-! ### Two strands through one vertex -/

/-- The valency at a vertex of a graph with finitely many edge directions is the number of edge
directions that start there. -/
theorem valency_eq_card {V E : Type*} [Fintype E] [DecidableEq V] (tail : E → V) (x : V) :
    valency tail x = (Finset.univ.filter fun e => tail e = x).card := by
  rw [valency, ← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext e
  simp

/-- The tail map of the graph with a central vertex `0` joined by the edges `0`, …, `3` to the
vertices `1`, …, `4`: the direction `(k, false)` of the edge `k` starts at the centre, the
direction `(k, true)` at the vertex `k + 1`. -/
def crossTail (e : Fin 4 × Bool) : Fin 5 :=
  bif e.2 then e.1.succ else 0

/-- The labeled graph with a central vertex `0` joined by the edges `0`, …, `3` to the external
vertices `1`, …, `4`, drawn with the edges leaving the centre in this order counterclockwise, so
that the edges `0` and `2` form one straight strand through the centre and the edges `1` and `3`
the other. The direction of the edge `k` away from the centre carries the label `l k`. -/
def cross (hν : Function.Involutive ν) (l : Fin 4 → Λ) : AbstractLabeledGraph.{u, 0} Λ ν where
  V := Fin 5
  E := Fin 4 × Bool
  tail := crossTail
  rev e := (e.1, !e.2)
  rev_involutive e := by simp
  rev_ne e h := by simpa using congrArg Prod.snd h
  label e := bif e.2 then ν (l e.1) else l e.1
  involutive := hν
  label_rev e := by
    obtain ⟨k, b⟩ := e
    cases b
    · rfl
    · exact (hν (l k)).symm
  ext := {x | x ≠ 0}
  valency_eq_one x hx := by
    rw [valency_eq_card]
    have key : ∀ x : Fin 5, x ≠ 0 → (Finset.univ.filter fun e => crossTail e = x).card = 1 := by
      decide
    exact congrArg _ (key x hx)

/-- The cyclic order of the edge directions around the centre of `cross`: counterclockwise, from
the edge `k` to the edge `k + 1`. The edge directions that start at the other vertices are kept. -/
def turn (e : Fin 4 × Bool) : Fin 4 × Bool :=
  bif e.2 then e else (e.1 + 1, false)

/-- The centre of `cross` has valency four, and the other vertices have valency one. -/
theorem valency_cross (hν : Function.Involutive ν) (l : Fin 4 → Λ) :
    valency (cross hν l).tail (0 : Fin 5) = 4 ∧
      ∀ x : Fin 5, x ≠ 0 → valency (cross hν l).tail x = 1 := by
  have key : (Finset.univ.filter fun e => crossTail e = 0).card = 4 ∧
      ∀ x : Fin 5, x ≠ 0 → (Finset.univ.filter fun e => crossTail e = x).card = 1 := by decide
  refine ⟨?_, fun x hx => ?_⟩
  · show valency crossTail 0 = 4
    rw [valency_eq_card, key.1]
    rfl
  · show valency crossTail x = 1
    rw [valency_eq_card, key.2 x hx]
    rfl

/-- The turn is a cyclic order of the edge directions around the centre of `cross`. -/
theorem isCyclicOrderAt_turn (hν : Function.Involutive ν) (l : Fin 4 → Λ) :
    (cross hν l).IsCyclicOrderAt turn (0 : Fin 5) := by
  have h1 : ∀ e, crossTail e = 0 → crossTail (turn e) = 0 := by decide
  have h2 : ∀ e e', crossTail e = 0 → crossTail e' = 0 → ∃ k < 4, turn^[k] e = e' := by decide
  exact ⟨h1, fun e e' he he' => (h2 e e' he he').imp fun _ h => h.2⟩

/-- Around the centre of `cross`, the direction of the edge `k` away from the centre is opposite
to that of the edge `k + 2`, and to no other edge direction. -/
theorem areOpposite_turn_iff (hν : Function.Involutive ν) (l : Fin 4 → Λ) (k : Fin 4)
    (e : Fin 4 × Bool) :
    (cross hν l).AreOpposite turn (0 : Fin 5) (k, false) e ↔ e = (k + 2, false) := by
  have key : ∀ (k : Fin 4) (e : Fin 4 × Bool),
      (crossTail (k, false) = 0 ∧ crossTail e = 0 ∧ (k, false) ≠ e ∧ turn (k, false) ≠ e ∧
        turn e ≠ (k, false)) ↔ e = (k + 2, false) := by decide
  exact key k e

/-- The centre of `cross` carries a crossing exactly when along each of the two strands the labels
of the two directions away from the centre are exchanged by the label involution. -/
theorem exists_crossing_cross_iff (hν : Function.Involutive ν) (l : Fin 4 → Λ) :
    (∃ c : (cross hν l).Crossing turn, c.vertex = (0 : Fin 5)) ↔ l 2 = ν (l 0) ∧ l 3 = ν (l 1) := by
  refine (exists_crossing_iff (cross hν l) turn (0 : Fin 5)).trans ?_
  constructor
  · rintro ⟨-, -, h⟩
    exact ⟨h (0, false) rfl, h (1, false) rfl⟩
  · rintro ⟨h0, h1⟩
    refine ⟨(valency_cross hν l).1, isCyclicOrderAt_turn hν l, ?_⟩
    rintro ⟨k, b⟩ he
    cases b
    · fin_cases k
      · exact h0
      · exact h1
      · show l 0 = ν (l 2)
        rw [h0, hν]
      · show l 1 = ν (l 3)
        rw [h1, hν]
    · exact absurd he (Fin.succ_ne_zero k)

/-- The crossing at the centre of `cross` with the strand of the edges `0` and `2` in front. -/
def crossing (hν : Function.Involutive ν) (l : Fin 4 → Λ) (h : l 2 = ν (l 0) ∧ l 3 = ν (l 1)) :
    (cross hν l).Crossing turn where
  vertex := (0 : Fin 5)
  valency_eq_four := (valency_cross hν l).1
  isCyclicOrderAt := isCyclicOrderAt_turn hν l
  over := {(0, false), (2, false)}
  exists_over_eq := ⟨(0, false), (2, false), (areOpposite_turn_iff hν l 0 _).2 rfl, rfl⟩
  label_eq_label_rev := by
    rintro ⟨k, b⟩ e' he
    cases b
    · obtain rfl := (areOpposite_turn_iff hν l k e').1 he
      show l k = ν (l (k + 2))
      fin_cases k
      · show l 0 = ν (l 2)
        rw [h.1, hν]
      · show l 1 = ν (l 3)
        rw [h.2, hν]
      · exact h.1
      · exact h.2
    · exact absurd he.1 (Fin.succ_ne_zero k)

/-- The crossing with the other strand in front has the directions of the edges `1` and `3` away
from the centre as its marking. -/
theorem over_flip_crossing (hν : Function.Involutive ν) (l : Fin 4 → Λ)
    (h : l 2 = ν (l 0) ∧ l 3 = ν (l 1)) :
    (flip _ (crossing hν l h)).over = {(1, false), (3, false)} := by
  ext e
  have key : ∀ e : Fin 4 × Bool, (crossTail e = 0 ∧ ¬(e = (0, false) ∨ e = (2, false))) ↔
      (e = (1, false) ∨ e = (3, false)) := by decide
  exact key e

/-- The centre of `cross` carries exactly two crossings: the one with the strand of the edges `0`
and `2` in front and the one with the strand of the edges `1` and `3` in front. -/
theorem crossing_eq_or (hν : Function.Involutive ν) (l : Fin 4 → Λ)
    (h : l 2 = ν (l 0) ∧ l 3 = ν (l 1)) (c : (cross hν l).Crossing turn)
    (hc : c.vertex = (0 : Fin 5)) : c = crossing hν l h ∨ c = flip _ (crossing hν l h) :=
  eq_or_eq_flip _ (crossing hν l h) c hc

/-- Two adjacent edge directions never form the strand in front: no crossing of `cross` has the
directions of the edges `0` and `1` as its marking. -/
theorem over_ne_adjacent (hν : Function.Involutive ν) (l : Fin 4 → Λ)
    (c : (cross hν l).Crossing turn) : c.over ≠ {(0, false), (1, false)} := fun h => by
  have h0 : ((0, false) : Fin 4 × Bool) ∈ c.over := h ▸ Set.mem_insert _ _
  have h1 : turn (0, false) ∈ c.over := h ▸ Set.mem_insert_of_mem _ rfl
  exact (next_mem_over_iff _ c (tail_eq_of_mem_over _ c h0)).1 h1 h0

/-- The external vertices of `cross` carry no crossing. -/
theorem vertex_eq_zero (hν : Function.Involutive ν) (l : Fin 4 → Λ)
    (c : (cross hν l).Crossing turn) : c.vertex = (0 : Fin 5) := by
  by_contra h
  exact absurd (((valency_cross hν l).2 c.vertex h).symm.trans c.valency_eq_four) (by decide)

/-- The strand in front at a crossing of `cross` is the pair of the directions of the edges `0`
and `2` away from the centre or the pair of those of the edges `1` and `3`. -/
theorem over_cross_eq_or (hν : Function.Involutive ν) (l : Fin 4 → Λ)
    (c : (cross hν l).Crossing turn) :
    c.over = {(0, false), (2, false)} ∨ c.over = {(1, false), (3, false)} :=
  over_eq_or _ c (e := ((0, false) : Fin 4 × Bool)) (vertex_eq_zero hν l c).symm

/-- Without a cyclic order there is no crossing: if every edge direction is followed by itself,
the centre of `cross` carries no crossing. -/
theorem not_exists_crossing_id (hν : Function.Involutive ν) (l : Fin 4 → Λ) :
    ¬∃ c : (cross hν l).Crossing id, c.vertex = (0 : Fin 5) := by
  rintro ⟨c, hc⟩
  obtain ⟨k, hk⟩ := (hc ▸ c.isCyclicOrderAt).2 ((0, false) : Fin 4 × Bool) (1, false) rfl rfl
  rw [Function.iterate_id] at hk
  exact absurd (show ((0, false) : Fin 4 × Bool) = (1, false) from hk) (by decide)

/-- A map that exchanges the two directions of each strand away from the centre is not a cyclic
order of the four, and the centre of `cross` carries no crossing for it. -/
theorem not_exists_crossing_swap (hν : Function.Involutive ν) (l : Fin 4 → Λ) :
    ¬∃ c : (cross hν l).Crossing (fun e => (e.1 + 2, e.2)), c.vertex = (0 : Fin 5) := by
  rintro ⟨c, hc⟩
  have h2 : (fun e : Fin 4 × Bool => (e.1 + 2, e.2))^[0] (0, false) =
      (fun e : Fin 4 × Bool => (e.1 + 2, e.2))^[2] (0, false) := by decide
  have h := iterate_injOn _ c.valency_eq_four c.isCyclicOrderAt (e := ((0, false) : Fin 4 × Bool))
    (i := 0) (j := 2) (hc ▸ rfl) (by omega) (by omega) h2
  omega

/-- The oriented crossing: the strand of the edges `0` and `2` is directed from the vertex `3`
through the centre to the vertex `1`, and the strand of the edges `1` and `3` from the vertex `4`
to the vertex `2`. -/
def orientedCross : AbstractLabeledGraph.{0, 0} SignType Neg.neg :=
  cross neg_involutive ![1, 1, -1, -1]

/-- The centre of the oriented crossing carries a crossing with the strand of the edges `0` and
`2` in front. -/
theorem exists_crossing_orientedCross :
    ∃ c : orientedCross.Crossing turn, c.vertex = (0 : Fin 5) ∧
      c.over = {(0, false), (2, false)} :=
  ⟨crossing neg_involutive _ ⟨by decide, by decide⟩, rfl, rfl⟩

/-- If the four edges are all directed away from the centre, the centre carries no crossing:
opposite edges do not carry equal labels when taken with coinciding orientations. -/
theorem not_exists_crossing_outward :
    ¬∃ c : (cross neg_involutive ![(1 : SignType), 1, 1, 1]).Crossing turn,
      c.vertex = (0 : Fin 5) := by
  refine fun h => absurd ((exists_crossing_cross_iff _ _).1 h) ?_
  decide

/-- The label condition is asked of both strands: if the strand of the edges `0` and `2` is
directed through the centre and the edges `1` and `3` are both directed away from it, the centre
carries no crossing. -/
theorem not_exists_crossing_one_strand :
    ¬∃ c : (cross neg_involutive ![(1 : SignType), 1, -1, 1]).Crossing turn,
      c.vertex = (0 : Fin 5) := by
  refine fun h => absurd ((exists_crossing_cross_iff _ _).1 h) ?_
  decide

/-- The labels of opposite edge directions are not asked to be equal: if all edge directions
carry the label `1`, fixed by the label involution, the centre carries a crossing, and if the
label involution moves the label, it carries none. -/
theorem exists_crossing_const_iff (hν : Function.Involutive ν) (a : Λ) :
    (∃ c : (cross hν fun _ => a).Crossing turn, c.vertex = (0 : Fin 5)) ↔ ν a = a :=
  (exists_crossing_cross_iff hν _).trans ⟨fun h => h.1.symm, fun h => ⟨h.symm, h.symm⟩⟩

/-! ### Three strands through one vertex -/

/-- The unoriented graph with one vertex and three loops: the six edge directions `0`, …, `5`
leave the vertex in this order, and the loop that leaves by `k` comes back by `k + 3`, as for
three straight strands through one point. -/
def bouquet : AbstractLabeledGraph.{0, 0} Unit id where
  V := Unit
  E := Fin 6
  tail _ := ()
  rev e := e + 3
  rev_involutive := (by decide : ∀ e : Fin 6, e + 3 + 3 = e)
  rev_ne := (by decide : ∀ e : Fin 6, e + 3 ≠ e)
  label _ := ()
  involutive _ := rfl
  label_rev _ := rfl
  ext := ∅
  valency_eq_one _ h := h.elim

/-- A point through which three strands pass is not a crossing: the vertex of `bouquet`, of
valency six, carries no crossing for the cyclic order of its edge directions. -/
theorem isEmpty_crossing_bouquet : IsEmpty (bouquet.Crossing fun e : Fin 6 => e + 1) := by
  refine ⟨fun c => ?_⟩
  have h : valency (fun _ : Fin 6 => ()) () = 6 := by
    rw [valency_eq_card]
    rfl
  exact absurd (h.symm.trans c.valency_eq_four) (by decide)

/-! ### Link diagram codes -/

/-- The unoriented labeled graph of a link diagram code: its vertices are the crossings, its edge
directions are the darts, the ends of the strands at the crossings, each starting at its crossing,
and the two darts joined by an arc are the two directions of one edge. There are no external
vertices; the components without crossings are left aside. -/
def ofPD (D : Diagram.PD) : AbstractLabeledGraph.{0, 0} Unit id where
  V := D.Crossing
  E := D.Dart
  tail d := d.1
  rev := D.edge
  rev_involutive := D.edge_edge
  rev_ne := D.edge_ne
  label _ := ()
  involutive _ := rfl
  label_rev _ := rfl
  ext := ∅
  valency_eq_one _ h := h.elim

/-- Turning `k` times counterclockwise about a crossing of a link diagram code. -/
theorem iterate_rot (D : Diagram.PD) (k : ℕ) (d : D.Dart) : D.rot^[k] d = (d.1, d.2 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [Diagram.PD.rot, add_assoc]

/-- Every crossing of a link diagram code is a crossing of its graph, for the counterclockwise
order of the darts around the crossings, with the overcrossing darts in front. -/
def crossingOfPD (D : Diagram.PD) (c : D.Crossing) : (ofPD D).Crossing D.rot where
  vertex := c
  valency_eq_four := by
    show valency (fun d : D.Dart => d.1) c = 4
    rw [valency_eq_card]
    have h : (Finset.univ.filter fun d : D.Dart => d.1 = c) =
        (Finset.univ : Finset (ZMod 4)).image fun i => (c, i) := by
      ext ⟨c', i⟩
      simp [eq_comm]
    rw [h, Finset.card_image_of_injective _ (Prod.mk_right_injective c)]
    rfl
  isCyclicOrderAt := by
    refine ⟨fun d hd => hd, fun d d' hd hd' => ⟨(d'.2 - d.2).val, ?_⟩⟩
    refine (iterate_rot D _ d).trans (Prod.ext (hd.trans hd'.symm) ?_)
    show d.2 + ((d'.2 - d.2).val : ZMod 4) = d'.2
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  over := {d | d.1 = c ∧ D.isOver d = true}
  exists_over_eq := by
    have h1 : ∀ i : ZMod 4, i ≠ i + 2 ∧ i + 1 ≠ i + 2 ∧ i + 2 + 1 ≠ i := by decide
    have h2 : ∀ (b : Bool) (j : ZMod 4), (decide (j = 1 ∨ j = 3) == b) = true ↔
        (j = (if b then 1 else 0) ∨ j = (if b then 1 else 0) + 2) := by decide
    refine ⟨(c, if D.oddOver c then 1 else 0), (c, (if D.oddOver c then 1 else 0) + 2),
      ⟨rfl, rfl, fun h => (h1 _).1 (congrArg Prod.snd h),
        fun h => (h1 _).2.1 (congrArg Prod.snd h), fun h => (h1 _).2.2 (congrArg Prod.snd h)⟩, ?_⟩
    ext ⟨c', j⟩
    constructor
    · rintro ⟨rfl, hj⟩
      rw [D.isOver_eq] at hj
      rcases (h2 _ j).1 hj with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨rfl, (D.isOver_eq _ _).trans ((h2 _ _).2 (Or.inl rfl))⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨rfl, (D.isOver_eq _ _).trans ((h2 _ _).2 (Or.inr rfl))⟩
  label_eq_label_rev _ _ _ := rfl

/-- The crossing of the graph of a link diagram code with the other strand in front is the
crossing of the code with that crossing changed: its marking is formed by the darts that are
overcrossing after the crossing change. -/
theorem over_flip_crossingOfPD (D : Diagram.PD) (c : D.Crossing) :
    (flip _ (crossingOfPD D c)).over = {d | d.1 = c ∧ (D.crossingChange c).isOver d = true} := by
  ext d
  show (d.1 = c ∧ ¬(d.1 = c ∧ D.isOver d = true)) ↔
    (d.1 = c ∧ (if d.1 = c then !D.isOver d else D.isOver d) = true)
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rw [if_pos h]
    cases hd : D.isOver d
    · rfl
    · exact absurd ⟨h, hd⟩ h'
  · rintro ⟨h, h'⟩
    rw [if_pos h] at h'
    refine ⟨h, fun h'' => ?_⟩
    rw [h''.2] at h'
    exact absurd h' (by decide)

/-- A graph all of whose vertices are crossings is a link diagram: every vertex of the graph of
a link diagram code carries exactly two crossings, the one that has the overcrossing strand of
the code in front and the one that has it behind. -/
theorem crossing_ofPD_eq_or (D : Diagram.PD) (k : (ofPD D).Crossing D.rot) :
    k = crossingOfPD D k.vertex ∨ k = flip _ (crossingOfPD D k.vertex) :=
  eq_or_eq_flip _ (crossingOfPD D k.vertex) k rfl

/-- In the standard diagram of the right-handed trefoil, the strand in front at the crossing `0`
is the one through the darts `0` and `2`. -/
theorem over_crossingOfPD_trefoilRight :
    (crossingOfPD Diagram.Example.trefoilRight (0 : Fin 3)).over =
      ({(0, 0), (0, 2)} : Set (Fin 3 × ZMod 4)) := by
  refine Set.ext fun d => ?_
  have key : ∀ d : Fin 3 × ZMod 4,
      (d.1 = 0 ∧ Diagram.PD.overOfOdd (fun _ : Fin 3 => false) d = true) ↔
        (d = (0, 0) ∨ d = (0, 2)) := by
    decide
  exact key d

/-! ### Graphs with crossings drawn in a manifold -/

section Drawn

open LabeledManifoldGraph

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {τ : Λ → Λ}

/-- The labeled graph of a graph with crossings drawn in a manifold: its vertices are the vertices
of the drawing, its edge directions are the ends of the edges, each starting at the vertex where
the end lies, the two ends of an edge are its two directions, and the labels are those of the
drawing. No vertex is external here; the closed curves of the drawing are left aside. -/
def ofWithCrossings (D : WithCrossings I M τ) : AbstractLabeledGraph.{u, 0} Λ τ where
  V := D.V
  E := Fin D.nE × Bool
  tail p := ⟨D.endPt p, D.edge_end_mem p.1 p.2⟩
  rev p := (p.1, !p.2)
  rev_involutive p := by simp
  rev_ne p h := by simpa using congrArg Prod.snd h
  label p := D.label (.inl p.1) p.2
  involutive := D.involutive
  label_rev p := D.label_not _ _
  ext := ∅
  valency_eq_one _ h := h.elim

/-- A crossing point of a graph with crossings drawn in a manifold is a vertex of valency four of
its labeled graph. -/
theorem valency_ofWithCrossings (D : WithCrossings I M τ) {x : M} (hx : x ∈ D.X) :
    valency (ofWithCrossings D).tail ⟨x, (D.X_subset hx).1⟩ = 4 := by
  classical
  have h1 := D.card_strand x hx true
  have h2 := D.card_strand x hx false
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1 h2
  show valency (fun p : Fin D.nE × Bool => (⟨D.endPt p, D.edge_end_mem p.1 p.2⟩ : D.V))
    ⟨x, (D.X_subset hx).1⟩ = 4
  rw [valency_eq_card]
  have h : (Finset.univ.filter fun p : Fin D.nE × Bool =>
      (⟨D.endPt p, D.edge_end_mem p.1 p.2⟩ : D.V) = ⟨x, (D.X_subset hx).1⟩) =
      Finset.univ.filter fun p : Fin D.nE × Bool => D.edge p.1 (if p.2 then 1 else 0) = x := by
    ext p
    simp [Subtype.ext_iff, WithCrossings.endPt]
  rw [h, ← Finset.card_filter_add_card_filter_not (fun p => D.over p = true),
    Finset.filter_filter, Finset.filter_filter]
  simp only [Bool.not_eq_true]
  rw [h1, h2]
  rfl

/-- Around every crossing point of a graph with crossings drawn in a manifold the ends of the
edges can be ordered cyclically so that the two strands alternate. -/
theorem exists_isCyclicOrderAt_ofWithCrossings (D : WithCrossings I M τ) {x : M} (hx : x ∈ D.X) :
    ∃ next : Fin D.nE × Bool → Fin D.nE × Bool,
      (ofWithCrossings D).IsCyclicOrderAt next ⟨x, (D.X_subset hx).1⟩ ∧
        ∀ p, D.endPt p = x → D.over (next p) ≠ D.over p := by
  classical
  have h1 := D.card_strand x hx true
  have h2 := D.card_strand x hx false
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1 h2
  obtain ⟨o₁, o₂, ho, hos⟩ := Finset.card_eq_two.1 h1
  obtain ⟨u₁, u₂, hu, hus⟩ := Finset.card_eq_two.1 h2
  have hmo : ∀ p : Fin D.nE × Bool, (D.endPt p = x ∧ D.over p = true) ↔ (p = o₁ ∨ p = o₂) := by
    intro p
    have := congrArg (p ∈ ·) hos
    simpa [WithCrossings.endPt] using this
  have hmu : ∀ p : Fin D.nE × Bool, (D.endPt p = x ∧ D.over p = false) ↔ (p = u₁ ∨ p = u₂) := by
    intro p
    have := congrArg (p ∈ ·) hus
    simpa [WithCrossings.endPt] using this
  have ho₁ := (hmo o₁).2 (Or.inl rfl)
  have ho₂ := (hmo o₂).2 (Or.inr rfl)
  have hu₁ := (hmu u₁).2 (Or.inl rfl)
  have hu₂ := (hmu u₂).2 (Or.inr rfl)
  have hne : ∀ {p q : Fin D.nE × Bool}, D.over p = true → D.over q = false → p ≠ q := by
    rintro p q hp hq rfl
    rw [hp] at hq
    exact absurd hq (by decide)
  have hmem : ∀ p : Fin D.nE × Bool, D.endPt p = x → p = o₁ ∨ p = u₁ ∨ p = o₂ ∨ p = u₂ := by
    intro p hp
    cases hb : D.over p
    · rcases (hmu p).1 ⟨hp, hb⟩ with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases (hmo p).1 ⟨hp, hb⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
  let next : Fin D.nE × Bool → Fin D.nE × Bool := fun p =>
    if p = o₁ then u₁ else if p = u₁ then o₂ else if p = o₂ then u₂ else if p = u₂ then o₁ else p
  have n1 : next o₁ = u₁ := if_pos rfl
  have hnext : ∀ p, next p = if p = o₁ then u₁ else if p = u₁ then o₂ else if p = o₂ then u₂
      else if p = u₂ then o₁ else p := fun _ => rfl
  have n2 : next u₁ = o₂ := by
    rw [hnext, if_neg (hne ho₁.2 hu₁.2).symm, if_pos rfl]
  have n3 : next o₂ = u₂ := by
    rw [hnext, if_neg ho.symm, if_neg (hne ho₂.2 hu₁.2), if_pos rfl]
  have n4 : next u₂ = o₁ := by
    rw [hnext, if_neg (hne ho₁.2 hu₂.2).symm, if_neg hu.symm, if_neg (hne ho₂.2 hu₂.2).symm,
      if_pos rfl]
  have htail : ∀ p : Fin D.nE × Bool,
      (ofWithCrossings D).tail p = ⟨x, (D.X_subset hx).1⟩ ↔ D.endPt p = x :=
    fun p => Subtype.ext_iff
  have hfrom : ∀ p : Fin D.nE × Bool, D.endPt p = x → ∃ i : ℕ, next^[i] o₁ = p := by
    intro p hp
    rcases hmem p hp with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, n1⟩
    · exact ⟨2, by rw [Function.iterate_succ_apply, n1]; exact n2⟩
    · exact ⟨3, by rw [Function.iterate_succ_apply, n1, Function.iterate_succ_apply, n2]; exact n3⟩
  have hto : ∀ p : Fin D.nE × Bool, D.endPt p = x → ∃ j : ℕ, next^[j] p = o₁ := by
    intro p hp
    rcases hmem p hp with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨3, by rw [Function.iterate_succ_apply, n2, Function.iterate_succ_apply, n3]; exact n4⟩
    · exact ⟨2, by rw [Function.iterate_succ_apply, n3]; exact n4⟩
    · exact ⟨1, n4⟩
  refine ⟨next, ⟨fun (p : Fin D.nE × Bool) hp => (htail (next p)).2 ?_,
    fun (p p' : Fin D.nE × Bool) hp hp' => ?_⟩, fun p hp => ?_⟩
  · rcases hmem p ((htail p).1 hp) with rfl | rfl | rfl | rfl
    · rw [n1]; exact hu₁.1
    · rw [n2]; exact ho₂.1
    · rw [n3]; exact hu₂.1
    · rw [n4]; exact ho₁.1
  · obtain ⟨j, hj⟩ := hto p ((htail p).1 hp)
    obtain ⟨i, hi⟩ := hfrom p' ((htail p').1 hp')
    exact ⟨i + j, (Function.iterate_add_apply next i j p).trans
      ((congrArg (next^[i]) hj).trans hi)⟩
  · rcases hmem p hp with rfl | rfl | rfl | rfl
    · rw [n1, hu₁.2, ho₁.2]; decide
    · rw [n2, hu₁.2, ho₂.2]; decide
    · rw [n3, hu₂.2, ho₂.2]; decide
    · rw [n4, hu₂.2, ho₁.2]; decide

/-- A crossing point `x` of a graph with crossings drawn in a manifold, as defined geometrically
by `LabeledManifoldGraph.WithCrossings`, carries a crossing of the labeled graph of the drawing
whose strand in front consists of the two ends marked as passing over. The cyclic order around
`x` is any one in which the ends of the two strands alternate, as the ends of two curves that
cross in a surface do. -/
theorem exists_crossing_ofWithCrossings (D : WithCrossings I M τ) {x : M} (hx : x ∈ D.X)
    {next : Fin D.nE × Bool → Fin D.nE × Bool}
    (hc : (ofWithCrossings D).IsCyclicOrderAt next ⟨x, (D.X_subset hx).1⟩)
    (halt : ∀ p, D.endPt p = x → D.over (next p) ≠ D.over p) :
    ∃ c : (ofWithCrossings D).Crossing next, c.vertex = ⟨x, (D.X_subset hx).1⟩ ∧
      c.over = {p | D.endPt p = x ∧ D.over p = true} := by
  have hval := valency_ofWithCrossings D hx
  have htail : ∀ p, (ofWithCrossings D).tail p = ⟨x, (D.X_subset hx).1⟩ ↔ D.endPt p = x :=
    fun p => Subtype.ext_iff
  have halt2 : ∀ p, D.endPt p = x → D.over (next (next p)) = D.over p := fun p hp => by
    have h1 := halt p hp
    have h2 := halt (next p) ((htail _).1 (hc.1 p ((htail p).2 hp)))
    revert h1 h2
    cases D.over p <;> cases D.over (next p) <;> cases D.over (next (next p)) <;> simp
  obtain ⟨e, he, heo⟩ : ∃ e, D.endPt e = x ∧ D.over e = true := by
    have h := D.card_strand x hx true
    have hne : Nonempty {p : Fin D.nE × Bool // D.edge p.1 (if p.2 then 1 else 0) = x ∧
        D.over p = true} := by
      by_contra h0
      rw [not_nonempty_iff] at h0
      rw [Nat.card_of_isEmpty] at h
      exact absurd h (by decide)
    obtain ⟨⟨p, hp, hpo⟩⟩ := hne
    exact ⟨p, hp, hpo⟩
  have he' := (htail e).2 he
  obtain ⟨-, hunion⟩ := disjoint_pairs_and_union_eq _ hval hc he'
  refine ⟨⟨_, hval, hc, {e, next (next e)}, ⟨e, next (next e),
    (areOpposite_iff _ hval hc he').2 rfl, rfl⟩, fun a b hab => ?_⟩, rfl, ?_⟩
  · obtain rfl := (areOpposite_iff _ hval hc hab.1).1 hab
    have ha := (htail a).1 hab.1
    exact (D.opposite a (next (next a)) hab.2.2.1 (by rw [show D.edge a.1 _ = x from ha]; exact hx)
      ((htail _).1 hab.2.1 |>.trans ha.symm) (halt2 a ha)).2
  · ext p
    constructor
    · rintro (rfl | rfl)
      · exact ⟨he, heo⟩
      · exact ⟨(htail _).1 (tail_iterate _ hc he' 2), (halt2 _ he).trans heo⟩
    · rintro ⟨hp, hpo⟩
      have hmem : p ∈ {e' | (ofWithCrossings D).tail e' = ⟨x, (D.X_subset hx).1⟩} :=
        (htail p).2 hp
      rw [← hunion] at hmem
      rcases hmem with h | (rfl | rfl)
      · exact h
      · exact absurd hpo (by rw [← heo]; exact halt e he)
      · have h3 := halt (next (next e)) ((htail _).1 (tail_iterate _ hc he' 2))
        rw [halt2 e he, heo] at h3
        exact absurd hpo h3

/-- Every crossing point of a graph with crossings drawn in a manifold is, for a suitable cyclic
order of the ends around it, the vertex of a crossing of the labeled graph of the drawing whose
strand in front consists of the two ends marked as passing over. -/
theorem exists_next_crossing_ofWithCrossings (D : WithCrossings I M τ) {x : M} (hx : x ∈ D.X) :
    ∃ (next : Fin D.nE × Bool → Fin D.nE × Bool) (c : (ofWithCrossings D).Crossing next),
      c.vertex = ⟨x, (D.X_subset hx).1⟩ ∧ c.over = {p | D.endPt p = x ∧ D.over p = true} := by
  obtain ⟨next, hc, halt⟩ := exists_isCyclicOrderAt_ofWithCrossings D hx
  exact ⟨next, exists_crossing_ofWithCrossings D hx hc halt⟩

end Drawn

end AbstractLabeledGraph.CrossingSanity
