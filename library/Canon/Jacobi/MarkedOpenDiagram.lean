import Canon.Jacobi.TangleSpace
import Canon.RingTheory.GradedCompletion
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-!
# Marked open diagrams

A marked open diagram is a trivalent graph each of whose edges carries a power series, written
on one of the two sides of the edge. It stands for a series of open Jacobi diagrams: an edge
marked by `c₀ + c₁ x + c₂ x² + ⋯` is replaced by the sum over `n` of `c_n` times the edge with
`n` legs attached, all on the side of the mark.

## Main definitions

* `Jacobi.MarkedOpenDiagram k`: the marked open diagrams with coefficients in `k`.
* `Jacobi.MarkedOpenDiagram.expand M`: the element of the completed space of open diagrams that
  the marked open diagram `M` stands for.
-/

noncomputable section

namespace Jacobi

/-- A **marked open diagram** with coefficients in `k`: a finite trivalent graph with a cyclic
order of the half-edges at each vertex, every edge of which is marked by a formal power series
placed on one of its two sides. The graph has vertices `V` and edges `E`. A vertex `v` has the
three half-edges `(v, 0)`, `(v, 1)`, `(v, 2)`, in this cyclic order, an edge `e` has the two ends
`(e, 0)` and `(e, 1)`, and `glue` says what sits where: it exchanges each half-edge at a vertex
with the end of an edge that occupies it, and exchanges the two ends of an edge that closes up
into a circle without vertices. The series `series e` marks the edge `e`; its side is recorded
by the order of the two ends, the legs that the mark stands for being attached on the right of
the edge run from its end `0` to its end `1`. Loops, multiple edges, circles, several components
and the empty graph are allowed.

See more: cdm-vassiliev-book p.342
See more: cdm-vassiliev-book p.342
Convention: the side of a mark is recorded by the order of the two ends of its edge: with counterclockwise orders at the vertices the legs go on the right of the edge run from end `0` to end `1`; exchanging the ends changes the side; an edge may be a circle without vertices, as in the wheels formula. -/
structure MarkedOpenDiagram (k : Type*) [CommRing k] where
  /-- The vertices of the graph. -/
  V : Type
  /-- The edges of the graph. -/
  E : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  [fintypeE : Fintype E]
  [decEqE : DecidableEq E]
  /-- The gluing of the graph: a half-edge at a vertex and the end of an edge that occupies it are
  exchanged, and so are the two ends of an edge that closes up into a circle. -/
  glue : (V × Fin 3) ⊕ (E × Fin 2) → (V × Fin 3) ⊕ (E × Fin 2)
  /-- What is glued to a place is glued back to it. -/
  glue_glue : ∀ x, glue (glue x) = x
  /-- A half-edge at a vertex is occupied by an end of an edge. -/
  glue_slot : ∀ x y, glue (Sum.inl x) ≠ Sum.inl y
  /-- An end of an edge that is not at a vertex is glued to the other end of the same edge. -/
  glue_end : ∀ e i f j, glue (Sum.inr (e, i)) = Sum.inr (f, j) → f = e ∧ j ≠ i
  /-- The power series that marks each edge. -/
  series : E → PowerSeries k

namespace MarkedOpenDiagram

variable {k : Type*} [CommRing k] (M : MarkedOpenDiagram k)

instance : Fintype M.V := M.fintypeV

instance : DecidableEq M.V := M.decEqV

instance : Fintype M.E := M.fintypeE

instance : DecidableEq M.E := M.decEqE

/-- The half-edge met on leaving the edge `e` through its end `i`, in a graph with vertices `V`
and edges `E` glued by `glue`: the half-edge at a vertex to which the end is glued. For a circle,
whose ends are glued to each other, it is the given half-edge `c`. -/
def across {V E : Type} (glue : (V × Fin 3) ⊕ (E × Fin 2) → (V × Fin 3) ⊕ (E × Fin 2))
    (n : E → ℕ) (e : E) (i : Fin 2) (c : HalfEdge (V ⊕ Σ e : E, Fin (n e)) (Σ e : E, Fin (n e))) :
    HalfEdge (V ⊕ Σ e : E, Fin (n e)) (Σ e : E, Fin (n e)) :=
  match glue (Sum.inr (e, i)) with
  | Sum.inl (v, j) => Sum.inl (Sum.inl v, j)
  | Sum.inr _ => c

/-- The edges of a graph with vertices `V` and edges `E` glued by `glue`, with `n e` legs
attached along each edge `e`, as a pairing of half-edges. The new trivalent vertices are the
pairs `⟨e, i⟩` with `i < n e`, numbered along `e` from its end `0` to its end `1`, and `⟨e, i⟩`
is also the name of the leg attached there. At the new vertex `⟨e, i⟩` slot `0` carries the leg,
slot `1` the piece of `e` towards its end `1` and slot `2` the piece of `e` towards its end `0`.
The piece of `e` beyond the last new vertex ends where the end `1` of `e` was glued, or at the
first new vertex when `e` is a circle, and likewise at the end `0`; an edge without legs is
kept. -/
def attachFun {V E : Type} (glue : (V × Fin 3) ⊕ (E × Fin 2) → (V × Fin 3) ⊕ (E × Fin 2))
    (n : E → ℕ) : HalfEdge (V ⊕ Σ e : E, Fin (n e)) (Σ e : E, Fin (n e)) →
      HalfEdge (V ⊕ Σ e : E, Fin (n e)) (Σ e : E, Fin (n e))
  | Sum.inr l => Sum.inl (Sum.inr l, 0)
  | Sum.inl (Sum.inr ⟨e, i⟩, j) =>
    if j = 0 then Sum.inr ⟨e, i⟩
    else if j = 1 then
      if h : i.1 + 1 < n e then Sum.inl (Sum.inr ⟨e, ⟨i.1 + 1, h⟩⟩, 2)
      else across glue n e 1 (Sum.inl (Sum.inr ⟨e, ⟨0, i.pos⟩⟩, 2))
    else
      if h : 0 < i.1 then Sum.inl (Sum.inr ⟨e, ⟨i.1 - 1, by omega⟩⟩, 1)
      else across glue n e 0 (Sum.inl (Sum.inr ⟨e, ⟨n e - 1, Nat.sub_lt i.pos Nat.one_pos⟩⟩, 1))
  | Sum.inl (Sum.inl v, j) =>
    match glue (Sum.inl (v, j)) with
    | Sum.inr (e, i) =>
      if h : 0 < n e then
        if i = 0 then Sum.inl (Sum.inr ⟨e, ⟨0, h⟩⟩, 2)
        else Sum.inl (Sum.inr ⟨e, ⟨n e - 1, Nat.sub_lt h Nat.one_pos⟩⟩, 1)
      else across glue n e (1 - i) (Sum.inl (Sum.inl v, j))
    | Sum.inl _ => Sum.inl (Sum.inl v, j)

theorem fin_two_eq_one_sub : ∀ {i j : Fin 2}, j ≠ i → j = 1 - i := by decide

theorem fin_two_one_sub_one_sub : ∀ i : Fin 2, 1 - (1 - i) = i := by decide

theorem fin_two_eq_one : ∀ {i : Fin 2}, i ≠ 0 → i = 1 := by decide

theorem fin_two_one_sub_ne : ∀ i : Fin 2, 1 - i ≠ i := by decide

variable {M}

theorem across_of_slot {n : M.E → ℕ} {e : M.E} {i : Fin 2} {v : M.V} {j : Fin 3}
    (hg : M.glue (Sum.inr (e, i)) = Sum.inl (v, j))
    (c : HalfEdge (M.V ⊕ Σ e : M.E, Fin (n e)) (Σ e : M.E, Fin (n e))) :
    across M.glue n e i c = Sum.inl (Sum.inl v, j) := by
  rw [across, hg]

theorem across_of_end {n : M.E → ℕ} {e : M.E} {i : Fin 2} {y : M.E × Fin 2}
    (hg : M.glue (Sum.inr (e, i)) = Sum.inr y)
    (c : HalfEdge (M.V ⊕ Σ e : M.E, Fin (n e)) (Σ e : M.E, Fin (n e))) :
    across M.glue n e i c = c := by
  rw [across, hg]

/-- The two ends of an edge are glued to each other as soon as one of them is glued to an end. -/
theorem glue_end_eq {e : M.E} {i : Fin 2} {y : M.E × Fin 2}
    (hg : M.glue (Sum.inr (e, i)) = Sum.inr y) :
    M.glue (Sum.inr (e, i)) = Sum.inr (e, 1 - i) ∧ M.glue (Sum.inr (e, 1 - i)) = Sum.inr (e, i) := by
  obtain ⟨f, j⟩ := y
  obtain ⟨rfl, hj⟩ := M.glue_end e i f j hg
  obtain rfl : j = 1 - i := fin_two_eq_one_sub hj
  exact ⟨hg, by rw [← hg, M.glue_glue]⟩

theorem attachFun_slot {n : M.E → ℕ} {v : M.V} {j : Fin 3} {e : M.E} {i : Fin 2}
    (hg : M.glue (Sum.inl (v, j)) = Sum.inr (e, i)) :
    attachFun M.glue n (Sum.inl (Sum.inl v, j)) =
      if h : 0 < n e then
        if i = 0 then Sum.inl (Sum.inr ⟨e, ⟨0, h⟩⟩, 2)
        else Sum.inl (Sum.inr ⟨e, ⟨n e - 1, Nat.sub_lt h Nat.one_pos⟩⟩, 1)
      else across M.glue n e (1 - i) (Sum.inl (Sum.inl v, j)) := by
  rw [attachFun, hg]

theorem attachFun_first {n : M.E → ℕ} (e : M.E) (h : 0 < n e) :
    attachFun M.glue n (Sum.inl (Sum.inr ⟨e, ⟨0, h⟩⟩, 2)) =
      across M.glue n e 0 (Sum.inl (Sum.inr ⟨e, ⟨n e - 1, Nat.sub_lt h Nat.one_pos⟩⟩, 1)) := by
  simp [attachFun]

theorem attachFun_last {n : M.E → ℕ} (e : M.E) (h : 0 < n e) :
    attachFun M.glue n (Sum.inl (Sum.inr ⟨e, ⟨n e - 1, Nat.sub_lt h Nat.one_pos⟩⟩, 1)) =
      across M.glue n e 1 (Sum.inl (Sum.inr ⟨e, ⟨0, h⟩⟩, 2)) := by
  have h1 : ¬(n e - 1 + 1 < n e) := by omega
  simp [attachFun, h1]

/-- Attaching legs gives a pairing: the other half of the other half of an edge is the first
half. -/
theorem attachFun_attachFun (n : M.E → ℕ)
    (x : HalfEdge (M.V ⊕ Σ e : M.E, Fin (n e)) (Σ e : M.E, Fin (n e))) :
    attachFun M.glue n (attachFun M.glue n x) = x := by
  rcases x with ⟨v | ⟨e, i⟩, j⟩ | ⟨e, i⟩
  · cases hg : M.glue (Sum.inl (v, j)) with
    | inl y => exact absurd hg (M.glue_slot _ _)
    | inr y =>
      obtain ⟨e, i⟩ := y
      have hg' : M.glue (Sum.inr (e, i)) = Sum.inl (v, j) := by rw [← hg, M.glue_glue]
      rw [attachFun_slot hg]
      by_cases h : 0 < n e
      · rw [dif_pos h]
        by_cases hi : i = 0
        · subst hi
          rw [if_pos rfl, attachFun_first e h, across_of_slot hg']
        · obtain rfl : i = 1 := fin_two_eq_one hi
          rw [if_neg (by decide), attachFun_last e h, across_of_slot hg']
      · rw [dif_neg h]
        cases hg2 : M.glue (Sum.inr (e, 1 - i)) with
        | inl y =>
          obtain ⟨v', j'⟩ := y
          have hg3 : M.glue (Sum.inl (v', j')) = Sum.inr (e, 1 - i) := by
            rw [← hg2, M.glue_glue]
          rw [across_of_slot hg2, attachFun_slot hg3, dif_neg h, fin_two_one_sub_one_sub,
            across_of_slot hg']
        | inr y =>
          have h3 := (glue_end_eq hg2).2
          rw [fin_two_one_sub_one_sub, hg'] at h3
          exact absurd h3 (by simp)
  · by_cases hj0 : j = 0
    · subst hj0
      rfl
    by_cases hj1 : j = 1
    · subst hj1
      by_cases h : i.1 + 1 < n e
      · have e1 : attachFun M.glue n (Sum.inl (Sum.inr ⟨e, i⟩, 1)) =
            Sum.inl (Sum.inr ⟨e, ⟨i.1 + 1, h⟩⟩, 2) := by
          simp [attachFun, h]
        rw [e1]
        simp [attachFun]
      · have hi : i = ⟨n e - 1, Nat.sub_lt i.pos Nat.one_pos⟩ := Fin.ext (by
          have := i.2
          change i.1 = n e - 1
          omega)
        rw [hi, attachFun_last e i.pos]
        cases hg : M.glue (Sum.inr (e, 1)) with
        | inl y =>
          obtain ⟨v, j⟩ := y
          have hg' : M.glue (Sum.inl (v, j)) = Sum.inr (e, 1) := by rw [← hg, M.glue_glue]
          rw [across_of_slot hg, attachFun_slot hg', dif_pos i.pos, if_neg (by decide)]
        | inr y =>
          have h0 : M.glue (Sum.inr (e, 0)) = Sum.inr (e, 1) := (glue_end_eq hg).2
          rw [across_of_end hg, attachFun_first e i.pos, across_of_end h0]
    · obtain rfl : j = 2 := by
        revert hj0 hj1
        revert j
        decide
      by_cases h : 0 < i.1
      · have e1 : attachFun M.glue n (Sum.inl (Sum.inr ⟨e, i⟩, 2)) =
            Sum.inl (Sum.inr ⟨e, ⟨i.1 - 1, by omega⟩⟩, 1) := by
          simp [attachFun, h]
        rw [e1]
        have h2 : i.1 - 1 + 1 < n e := by
          have := i.2
          omega
        have e2 : attachFun M.glue n (Sum.inl (Sum.inr ⟨e, ⟨i.1 - 1, by omega⟩⟩, 1)) =
            Sum.inl (Sum.inr ⟨e, ⟨i.1 - 1 + 1, h2⟩⟩, 2) := by
          simp [attachFun, h2]
        rw [e2]
        have e3 : (⟨i.1 - 1 + 1, h2⟩ : Fin (n e)) = i := Fin.ext (by
          change i.1 - 1 + 1 = i.1
          omega)
        rw [e3]
      · have hi : i = ⟨0, i.pos⟩ := Fin.ext (by
          change i.1 = 0
          omega)
        rw [hi, attachFun_first e i.pos]
        cases hg : M.glue (Sum.inr (e, 0)) with
        | inl y =>
          obtain ⟨v, j⟩ := y
          have hg' : M.glue (Sum.inl (v, j)) = Sum.inr (e, 0) := by rw [← hg, M.glue_glue]
          rw [across_of_slot hg, attachFun_slot hg', dif_pos i.pos, if_pos rfl]
        | inr y =>
          have h1 : M.glue (Sum.inr (e, 1)) = Sum.inr (e, 0) := (glue_end_eq hg).2
          rw [across_of_end hg, attachFun_last e i.pos, across_of_end h1]
  · rfl

/-- Attaching legs gives a pairing: no half-edge is glued to itself. -/
theorem attachFun_ne (n : M.E → ℕ)
    (x : HalfEdge (M.V ⊕ Σ e : M.E, Fin (n e)) (Σ e : M.E, Fin (n e))) :
    attachFun M.glue n x ≠ x := by
  rcases x with ⟨v | ⟨e, i⟩, j⟩ | ⟨e, i⟩
  · cases hg : M.glue (Sum.inl (v, j)) with
    | inl y => exact absurd hg (M.glue_slot _ _)
    | inr y =>
      obtain ⟨e, i⟩ := y
      have hg' : M.glue (Sum.inr (e, i)) = Sum.inl (v, j) := by rw [← hg, M.glue_glue]
      rw [attachFun_slot hg]
      by_cases h : 0 < n e
      · rw [dif_pos h]
        split_ifs <;> simp
      · rw [dif_neg h]
        cases hg2 : M.glue (Sum.inr (e, 1 - i)) with
        | inl y =>
          obtain ⟨v', j'⟩ := y
          rw [across_of_slot hg2]
          intro h3
          have h4 : (v', j') = (v, j) := by
            simpa [Prod.ext_iff] using h3
          rw [h4, ← hg'] at hg2
          have h5 := congrArg M.glue hg2
          rw [M.glue_glue, M.glue_glue] at h5
          exact fin_two_one_sub_ne i (congrArg Prod.snd (Sum.inr_injective h5))
        | inr y =>
          have h3 := (glue_end_eq hg2).2
          rw [fin_two_one_sub_one_sub, hg'] at h3
          exact absurd h3 (by simp)
  · by_cases hj0 : j = 0
    · subst hj0
      simp [attachFun]
    by_cases hj1 : j = 1
    · subst hj1
      by_cases h : i.1 + 1 < n e
      · simp [attachFun, h]
      · have hi : i = ⟨n e - 1, Nat.sub_lt i.pos Nat.one_pos⟩ := Fin.ext (by
          have := i.2
          change i.1 = n e - 1
          omega)
        rw [hi, attachFun_last e i.pos]
        cases hg : M.glue (Sum.inr (e, 1)) with
        | inl y =>
          obtain ⟨v, j⟩ := y
          rw [across_of_slot hg]
          simp
        | inr y =>
          rw [across_of_end hg]
          simp
    · obtain rfl : j = 2 := by
        revert hj0 hj1
        revert j
        decide
      by_cases h : 0 < i.1
      · simp [attachFun, h]
      · have hi : i = ⟨0, i.pos⟩ := Fin.ext (by
          change i.1 = 0
          omega)
        rw [hi, attachFun_first e i.pos]
        cases hg : M.glue (Sum.inr (e, 0)) with
        | inl y =>
          obtain ⟨v, j⟩ := y
          rw [across_of_slot hg]
          simp
        | inr y =>
          rw [across_of_end hg]
          simp
  · simp [attachFun]

variable (M)

/-- The graph of `M` with `n e` legs attached along each edge `e`, all on the side of the mark:
a uni-trivalent graph whose trivalent vertices are the vertices of `M` and the new vertices
`⟨e, i⟩`, `i < n e`, at which the legs `⟨e, i⟩` are attached. -/
def attachGraph (n : M.E → ℕ) : Diagram (M.V ⊕ Σ e : M.E, Fin (n e)) (Σ e : M.E, Fin (n e)) where
  pair := Function.Involutive.toPerm (attachFun M.glue n) (attachFun_attachFun n)
  pair_pair := attachFun_attachFun n
  pair_ne := attachFun_ne n

/-- The leg numbers `n` leave no component of the graph of `M` without a leg: every circle of
`M` receives a leg, and every vertex of `M` is joined to a leg by a chain of edges once the legs
are attached. -/
def HasLegs (n : M.E → ℕ) : Prop :=
  (∀ e, M.glue (Sum.inr (e, 0)) = Sum.inr (e, 1) → 0 < n e) ∧
    ∀ w : M.V ⊕ Σ e : M.E, Fin (n e), ∃ l, (M.attachGraph n).Linked (Sum.inl w) (Sum.inr l)

/-- The open Jacobi diagram obtained from `M` by attaching `n e` legs along each edge `e`, all on
the side of the mark, when this leaves no component without a leg. The legs are listed in some
order. -/
def attach (n : M.E → ℕ) (h : M.HasLegs n) : TangleDiagram Unit where
  V := M.V ⊕ Σ e : M.E, Fin (n e)
  L := Σ e : M.E, Fin (n e)
  graph := M.attachGraph n
  legs := fun _ => Finset.univ.toList
  legs_nodup := fun _ => Finset.nodup_toList _
  legs_disjoint := fun s t hst => absurd (Subsingleton.elim s t) hst
  legs_cover := fun l => ⟨(), Finset.mem_toList.mpr (Finset.mem_univ l)⟩
  linked_leg := h.2

open Classical in
/-- The class in the space `B` of open diagrams of the graph of `M` with `n e` legs attached
along each edge `e`, all on the side of the mark. It is zero when a component of the graph is
left without a leg: such a graph is not an open diagram. -/
def term (n : M.E → ℕ) : OpenSpace k :=
  if h : M.HasLegs n then TangleSpace.of k _ (M.attach n h) else 0

/-- The graph with `n e` legs along each edge `e` has degree half the number of vertices of `M`
plus the number of legs. -/
theorem degree_attach (n : M.E → ℕ) (h : M.HasLegs n) :
    (M.attach n h).degree = Fintype.card M.V / 2 + ∑ e, n e := by
  change (Fintype.card (M.V ⊕ Σ e : M.E, Fin (n e)) + Fintype.card (Σ e : M.E, Fin (n e))) / 2
    = _
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  omega

/-- The element of the completed space `B` of open diagrams that a marked open diagram stands
for. Every edge `e`, marked by the series `f_e = ∑ c_{e,m} x ^ m`, is replaced by the sum over
`m` of `c_{e,m}` times the edge with `m` legs attached on the side of the mark, on all edges at
once and multilinearly: the sum, over all numbers of legs `n e` on the edges `e`, of the product
of the coefficients `c_{e, n e}` times the graph with these legs attached. The term of degree `d`
collects the graphs of degree `d`, those with `d` minus half the number of vertices of `M` legs.
Graphs with a component without legs, which are no open diagrams, are left out.

See more: cdm-vassiliev-book p.342
See more: cdm-vassiliev-book p.342
Convention: the open diagrams of `B` have a leg in each component, as in the book, so the terms in which a component of the graph receives no leg are left out; an element of the completed space is the sequence of its terms of degree `0, 1, 2, …`, the degree being half the number of vertices. -/
def expand : GradedCompletion.space
    (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)) :=
  ⟨fun d => ∑ n ∈ (Fintype.piFinset fun _ : M.E => Finset.range (d + 1)) with
      Fintype.card M.V / 2 + ∑ e, n e = d, (∏ e, PowerSeries.coeff (n e) (M.series e)) • M.term n,
    fun d => Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (by
      rw [term]
      split_ifs with h
      · exact Submodule.subset_span
          ⟨M.attach n h, (M.degree_attach n h).trans (Finset.mem_filter.mp hn).2, rfl⟩
      · exact Submodule.zero_mem _)⟩

end MarkedOpenDiagram

end Jacobi

end
