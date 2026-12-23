import Canon.Jacobi.MixedDiagram
import Canon.Jacobi.MixedSpace
import Canon.Jacobi.OpenDiagram.Sanity
import Canon.Lemmas.Jacobi.MixedExamples
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.SetLegs

/-!
# Tests of `Jacobi.MixedDiagram`

* Examples: the strut with one end on an interval and one labelled end, the tripod with one
  foot on an interval and two labelled feet, a chord on an interval and on a circle, open
  diagrams with labelled legs, a strut whose ends carry different labels.
* The vertices on a component are given once each, those of different components apart, and
  every end of the part off the skeleton is on a component or carries a label.
* Finiteness: a mixed diagram has finitely many trivalent vertices and ends, hence finitely many
  vertices on each component and with each label; the infinite comb is not a mixed diagram.
* Intervals and circles: on an interval the order of the vertices is part of the diagram, on a
  circle only their cyclic order, so a chord on a circle has no further datum, while three
  vertices on a circle have two cyclic orders.
* The condition on the connected components: every trivalent vertex is joined to the skeleton
  or to a labelled univalent vertex; graphs without ends, such as the theta graph, are not mixed
  diagrams, nor is a tripod beside a theta graph; without skeleton and labels only the empty
  diagram is left.
* The comparison with `Jacobi.TangleDiagram` on the sites formed by the components and the
  labels: a mixed diagram whose circles are cut at some point and whose labelled vertices are
  listed in some order is such a diagram, every such diagram arises, and the class in the space
  of mixed diagrams `Jacobi.MixedSpace` depends neither on the cuts nor on the orders chosen.
-/

namespace Jacobi

namespace MixedDiagram

open Diagram

section General

variable {I C Y V L : Type*}

/-! ### The vertices on the skeleton and the labelled vertices -/

/-- The list of an interval of the skeleton has one entry for each end that lies on the
interval. -/
theorem length_alongInterval (D : MixedDiagram I C Y V L) (i : I) :
    (D.alongInterval i).length = Nat.card {l : L // D.place l = Sum.inl (Sum.inl i)} := by
  classical
  have : Finite L := D.finite_legs
  have := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← List.toFinset_card_of_nodup (D.nodup_alongInterval i)]
  congr 1
  ext l
  simp [D.mem_alongInterval_iff]

/-- A cycle without repetition has as many entries as there are elements that occur in it. -/
theorem cycle_length_eq_natCard [Finite L] (s : Cycle L) (p : L → Prop) (hs : s.Nodup)
    (h : ∀ l, l ∈ s ↔ p l) : s.length = Nat.card {l : L // p l} := by
  classical
  have := Fintype.ofFinite L
  induction s using Quotient.inductionOn with
  | _ s =>
    change Cycle.Nodup (s : Cycle L) at hs
    change ∀ l, l ∈ (s : Cycle L) ↔ p l at h
    change Cycle.length (s : Cycle L) = _
    rw [Cycle.nodup_coe_iff] at hs
    rw [Cycle.length_coe, Nat.card_eq_fintype_card, Fintype.card_subtype,
      ← List.toFinset_card_of_nodup hs]
    congr 1
    ext l
    simp [← h, Cycle.mem_coe_iff]

/-- On the way round a circle of the skeleton, each end that lies on the circle is met once. -/
theorem length_alongCircle (D : MixedDiagram I C Y V L) (c : C) :
    (D.alongCircle c).length = Nat.card {l : L // D.place l = Sum.inl (Sum.inr c)} :=
  have : Finite L := D.finite_legs
  cycle_length_eq_natCard _ _ (D.nodup_alongCircle c) (D.mem_alongCircle_iff c)

/-- The lists of different intervals of the skeleton have no vertex in common. -/
theorem disjoint_alongInterval (D : MixedDiagram I C Y V L) {i i' : I} (h : i ≠ i') :
    (D.alongInterval i).Disjoint (D.alongInterval i') := by
  intro l hl hl'
  rw [D.mem_alongInterval_iff] at hl hl'
  exact h (Sum.inl_injective (Sum.inl_injective (hl.symm.trans hl')))

/-- A vertex on an interval of the skeleton does not lie on a circle. -/
theorem not_mem_alongCircle_of_mem_alongInterval (D : MixedDiagram I C Y V L) {i : I} {l : L}
    (h : l ∈ D.alongInterval i) (c : C) : l ∉ D.alongCircle c := by
  rw [D.mem_alongCircle_iff, (D.mem_alongInterval_iff i l).mp h]
  exact fun e => Sum.inl_ne_inr (Sum.inl_injective e)

/-- An end of the part off the skeleton is a vertex on an interval or on a circle of the
skeleton, or a univalent vertex with a label. -/
theorem mem_along_or_label (D : MixedDiagram I C Y V L) (l : L) :
    (∃ i, l ∈ D.alongInterval i) ∨ (∃ c, l ∈ D.alongCircle c) ∨ ∃ y, D.place l = Sum.inr y := by
  rcases h : D.place l with (i | c) | y
  · exact Or.inl ⟨i, (D.mem_alongInterval_iff i l).mpr h⟩
  · exact Or.inr (Or.inl ⟨c, (D.mem_alongCircle_iff c l).mpr h⟩)
  · exact Or.inr (Or.inr ⟨y, rfl⟩)

/-- A vertex on an interval of the skeleton carries no label. -/
theorem place_ne_inr_of_mem_alongInterval (D : MixedDiagram I C Y V L) {i : I} {l : L}
    (h : l ∈ D.alongInterval i) (y : Y) : D.place l ≠ Sum.inr y := by
  rw [(D.mem_alongInterval_iff i l).mp h]
  exact Sum.inl_ne_inr

/-- A vertex on a circle of the skeleton carries no label. -/
theorem place_ne_inr_of_mem_alongCircle (D : MixedDiagram I C Y V L) {c : C} {l : L}
    (h : l ∈ D.alongCircle c) (y : Y) : D.place l ≠ Sum.inr y := by
  rw [(D.mem_alongCircle_iff c l).mp h]
  exact Sum.inl_ne_inr

/-- An interval of the skeleton that no edge of the diagram meets has an empty list. -/
theorem alongInterval_eq_nil (D : MixedDiagram I C Y V L) (i : I)
    (h : ∀ l, D.place l ≠ Sum.inl (Sum.inl i)) : D.alongInterval i = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun l hl => h l ((D.mem_alongInterval_iff i l).mp hl)

/-- The vertices of a mixed diagram off the boundary of the skeleton, trivalent vertices and
ends, are even in number. -/
theorem even_natCard_vertices (D : MixedDiagram I C Y V L) : Even (Nat.card V + Nat.card L) :=
  OpenDiagram.even_natCard_vertices D.toOpenDiagram

/-! ### Finiteness -/

/-- A mixed diagram is a finite graph: the trivalent vertices off the skeleton and the ends of
the part off the skeleton are finite in number. -/
theorem finite_vertices_and_ends (D : MixedDiagram I C Y V L) : Finite V ∧ Finite L :=
  ⟨D.finite_vertices, D.finite_legs⟩

/-- A mixed diagram has finitely many vertices on each interval and on each circle of the
skeleton, and finitely many labelled vertices. -/
theorem finite_place_eq (D : MixedDiagram I C Y V L) (s : (I ⊕ C) ⊕ Y) :
    {l : L | D.place l = s}.Finite :=
  haveI : Finite L := D.finite_legs
  Set.toFinite _

/-- A graph with infinitely many trivalent vertices off the skeleton is not a mixed diagram. -/
theorem isEmpty_of_infinite_vertices [Infinite V] : IsEmpty (MixedDiagram I C Y V L) :=
  ⟨fun D => not_finite_iff_infinite.mpr ‹Infinite V› D.finite_vertices⟩

/-- A graph with infinitely many ends off the skeleton is not a mixed diagram. -/
theorem isEmpty_of_infinite_ends [Infinite L] : IsEmpty (MixedDiagram I C Y V L) :=
  ⟨fun D => not_finite_iff_infinite.mpr ‹Infinite L› D.finite_legs⟩

/-- The infinite comb is not a mixed diagram: no mixed diagram on an interval has a tooth, a
trivalent vertex with an end, for each natural number. -/
theorem isEmpty_infinite_comb : IsEmpty (MixedDiagram Unit Empty Empty ℕ ℕ) :=
  isEmpty_of_infinite_vertices

/-! ### The condition on the connected components -/

/-- Every connected component of a mixed diagram contains a component of the skeleton or a
univalent vertex: each trivalent vertex off the skeleton is joined by a chain of edges to a
vertex on the skeleton or to a labelled vertex. -/
theorem exists_linked (D : MixedDiagram I C Y V L) (v : V) :
    ∃ l : L, D.toDiagram.Linked (Sum.inl v) (Sum.inr l) ∧
      ((∃ i, l ∈ D.alongInterval i) ∨ (∃ c, l ∈ D.alongCircle c) ∨
        ∃ y, D.place l = Sum.inr y) := by
  obtain ⟨l, hl⟩ := D.linked_leg v
  exact ⟨l, hl, mem_along_or_label D l⟩

/-- A graph with a trivalent vertex and no end is not a mixed diagram: it neither meets the
skeleton nor has a univalent vertex. -/
theorem isEmpty_of_isEmpty_ends [Nonempty V] [IsEmpty L] : IsEmpty (MixedDiagram I C Y V L) :=
  ⟨fun D => (OpenDiagram.isEmpty_of_isEmpty_legs D.toOpenDiagram).false (Classical.arbitrary V)⟩

/-- Without skeleton and without labels the only mixed diagram is the empty one. -/
theorem isEmpty_of_isEmpty [IsEmpty I] [IsEmpty C] [IsEmpty Y] (D : MixedDiagram I C Y V L) :
    IsEmpty V ∧ IsEmpty L := by
  have hL : IsEmpty L := ⟨fun l => isEmptyElim (D.place l)⟩
  exact ⟨OpenDiagram.isEmpty_of_isEmpty_legs D.toOpenDiagram, hL⟩

/-- Two mixed diagrams with the same part off the skeleton, the same places of the ends and the
same orders of the vertices along the components are equal. -/
theorem ext_of_eq {D D' : MixedDiagram I C Y V L} (h : D.toOpenDiagram = D'.toOpenDiagram)
    (hp : D.place = D'.place) (hi : D.alongInterval = D'.alongInterval)
    (hc : D.alongCircle = D'.alongCircle) : D = D' := by
  obtain ⟨Γ, place, ai, ac, h1, h2, h3, h4⟩ := D
  obtain ⟨Γ', place', ai', ac', h1', h2', h3', h4'⟩ := D'
  simp only at h hp hi hc
  subst h hp hi hc
  rfl

end General

/-- Two cycles without repetition that have the same elements, at most two of them, are
equal: two points on a circle have one cyclic order. -/
theorem cycle_eq_of_length_le_two {α : Type*} (s s' : Cycle α) (hs : s.Nodup) (hs' : s'.Nodup)
    (h : ∀ a, a ∈ s ↔ a ∈ s') (hn : s'.length ≤ 2) : s = s' := by
  induction s using Quotient.inductionOn with
  | _ s =>
    induction s' using Quotient.inductionOn with
    | _ s' =>
      change Cycle.Nodup (s : Cycle α) at hs
      change Cycle.Nodup (s' : Cycle α) at hs'
      change ∀ a, a ∈ (s : Cycle α) ↔ a ∈ (s' : Cycle α) at h
      change Cycle.length (s' : Cycle α) ≤ 2 at hn
      change (s : Cycle α) = (s' : Cycle α)
      rw [Cycle.nodup_coe_iff] at hs hs'
      rw [Cycle.length_coe] at hn
      simp only [Cycle.mem_coe_iff] at h
      exact Cycle.coe_eq_coe.mpr (TangleDiagram.isRotated_of_perm_of_length_le_two
        ((List.perm_ext_iff_of_nodup hs hs').mpr h) hn)

/-! ### Examples -/

/-- In the strut with one end on an interval and one labelled end, the edge joins the vertex on
the interval to the labelled vertex. -/
theorem chord_values :
    chord.alongInterval () = [0] ∧ chord.place 0 = Sum.inl (Sum.inl ()) ∧
      chord.place 1 = Sum.inr () ∧ chord.pair (Sum.inr 0) = Sum.inr 1 :=
  ⟨rfl, rfl, rfl, by decide⟩

/-- The tripod with one foot on an interval and two labelled feet: one label may be carried by
several univalent vertices. -/
theorem tripod_values :
    tripod.alongInterval () = [0] ∧ tripod.place 0 = Sum.inl (Sum.inl ()) ∧
      tripod.place 1 = Sum.inr () ∧ tripod.place 2 = Sum.inr () :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A chord on an interval is a mixed diagram without labels: both ends of the strut lie on the
interval, one after the other. -/
theorem intervalChord_values :
    intervalChord.alongInterval () = [0, 1] ∧
      ∀ l, intervalChord.place l = Sum.inl (Sum.inl ()) :=
  ⟨rfl, fun _ => rfl⟩

/-- The order of the vertices along an interval is part of a mixed diagram: the chord on an
interval and the same strut with its ends listed in the other order are different. -/
theorem exists_ne_intervalChord :
    ∃ D : MixedDiagram Unit Empty Empty Empty (Fin 2),
      D.toOpenDiagram = intervalChord.toOpenDiagram ∧ D.place = intervalChord.place ∧
        D ≠ intervalChord := by
  refine ⟨⟨strutGraph, fun _ => Sum.inl (Sum.inl ()), fun _ => [1, 0], fun c => c.elim,
    fun _ => by decide, fun c => c.elim, fun i l => by fin_cases l <;> simp, fun c => c.elim⟩,
    rfl, rfl, fun h => ?_⟩
  have h1 := congrArg
    (fun D : MixedDiagram Unit Empty Empty Empty (Fin 2) => D.alongInterval ()) h
  exact absurd h1 (by decide)

/-- On a circle only the cyclic order of the vertices counts: a mixed diagram with two ends,
both on the circle, is determined by its part off the skeleton. There is no first vertex on a
circle. -/
theorem eq_of_circle_two (D D' : MixedDiagram Empty Unit Empty Empty (Fin 2))
    (h : D.toOpenDiagram = D'.toOpenDiagram) (hp : D.place = D'.place) : D = D' := by
  refine ext_of_eq h hp (funext fun i => i.elim) (funext fun c => ?_)
  refine cycle_eq_of_length_le_two _ _ (D.nodup_alongCircle c) (D'.nodup_alongCircle c)
    (fun l => ?_) ?_
  · rw [D.mem_alongCircle_iff, D'.mem_alongCircle_iff, hp]
  · rw [length_alongCircle]
    exact (Finite.card_subtype_le _).trans (by simp)

/-- The chord on a circle does not depend on the point from which its two ends are listed. -/
theorem circleChord_alongCircle :
    circleChord.alongCircle () = (([0, 1] : List (Fin 2)) : Cycle (Fin 2)) ∧
      circleChord.alongCircle () = (([1, 0] : List (Fin 2)) : Cycle (Fin 2)) :=
  ⟨rfl, Cycle.coe_eq_coe.mpr ⟨1, rfl⟩⟩

/-- Three vertices on a circle have two cyclic orders: the tripod with its feet on a circle in
the order `0, 1, 2` is the same mixed diagram as with the order `1, 2, 0`, and differs from the
one with the order `0, 2, 1`. -/
theorem circleTripod_eq_ne :
    circleTripod [0, 1, 2] (by decide) (by decide) =
        circleTripod [1, 2, 0] (by decide) (by decide) ∧
      circleTripod [0, 1, 2] (by decide) (by decide) ≠
        circleTripod [0, 2, 1] (by decide) (by decide) := by
  refine ⟨ext_of_eq rfl rfl rfl (funext fun _ => Cycle.coe_eq_coe.mpr ⟨1, rfl⟩), fun h => ?_⟩
  have h1 := congrArg
    (fun D : MixedDiagram Empty Unit Empty (Fin 1) (Fin 3) => D.alongCircle ()) h
  have h2 : ([0, 1, 2] : List (Fin 3)) ~r [0, 2, 1] := Cycle.coe_eq_coe.mp h1
  have h3 : ∀ n, n < 3 → ([0, 1, 2] : List (Fin 3)).rotate n ≠ [0, 2, 1] := by decide
  obtain ⟨n, hn⟩ := h2
  rw [← List.rotate_mod] at hn
  exact h3 _ (Nat.mod_lt n (by decide)) hn

/-- Without skeleton the mixed diagrams are the open diagrams with labelled legs: every end of
an open diagram may carry a label, and then no vertex lies on the skeleton. -/
theorem ofLabels_values {I C Y V L : Type*} (Γ : OpenDiagram V L) (f : L → Y) (i : I) (c : C)
    (l : L) :
    (ofLabels (C := C) Γ f).alongInterval i = [] ∧
      (ofLabels (I := I) Γ f).alongCircle c = Cycle.nil ∧
        (ofLabels (I := I) (C := C) Γ f).place l = Sum.inr (f l) :=
  ⟨rfl, rfl, rfl⟩

/-- The labels are part of a mixed diagram: there is a strut whose two ends carry different
labels, and one whose ends carry the same label. -/
theorem exists_labels :
    (∃ D : MixedDiagram Empty Empty Bool Empty (Fin 2), D.place 0 ≠ D.place 1) ∧
      ∃ D : MixedDiagram Empty Empty Bool Empty (Fin 2), D.place 0 = D.place 1 :=
  ⟨⟨ofLabels strutGraph ![true, false], by decide⟩, ⟨ofLabels strutGraph fun _ => true, rfl⟩⟩

/-- The theta graph, which has no univalent vertex and meets no skeleton, is not a mixed
diagram. -/
theorem isEmpty_theta : IsEmpty (MixedDiagram Unit Unit Unit (Fin 2) Empty) :=
  isEmpty_of_isEmpty_ends

/-- A tripod beside a theta graph is not a mixed diagram, wherever the feet of the tripod are
placed: the component of the theta graph contains no component of the skeleton and no univalent
vertex. -/
theorem not_exists_toDiagram_eq_tripod_sum_theta :
    ¬ ∃ D : MixedDiagram Unit Unit Unit (Fin 1 ⊕ Fin 2) (Fin 3 ⊕ Empty),
      D.toDiagram = Diagram.tripod.sum Diagram.theta :=
  fun ⟨D, hD⟩ => OpenDiagram.not_exists_toDiagram_eq_tripod_sum_theta ⟨D.toOpenDiagram, hD⟩

/-! ### Diagrams on the sites formed by the components and the labels -/

section Sites

variable {I C Y V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- A mixed diagram whose circles are cut at some point, the vertices on a circle being listed
from the cut, and whose labelled vertices are listed label by label, in some order, is a Jacobi
diagram on the sites `(I ⊕ C) ⊕ Y`: the components of the skeleton, with the vertices on them,
and the labels, with the vertices that carry them. -/
def toTangleDiagram (D : MixedDiagram I C Y V L) (cut : C → List L)
    (hcut : ∀ c, (cut c : Cycle L) = D.alongCircle c) (lab : Y → List L)
    (hnd : ∀ y, (lab y).Nodup) (hmem : ∀ y l, l ∈ lab y ↔ D.place l = Sum.inr y) :
    TangleDiagram ((I ⊕ C) ⊕ Y) where
  V := V
  L := L
  graph := D.toDiagram
  legs := Sum.elim (Sum.elim D.alongInterval cut) lab
  legs_nodup := by
    rintro ((i | c) | y)
    · exact D.nodup_alongInterval i
    · exact Cycle.nodup_coe_iff.mp (hcut c ▸ D.nodup_alongCircle c)
    · exact hnd y
  legs_disjoint := by
    have key : ∀ (s : (I ⊕ C) ⊕ Y) (l : L),
        l ∈ Sum.elim (Sum.elim D.alongInterval cut) lab s → D.place l = s := by
      rintro ((i | c) | y) l hl
      · exact (D.mem_alongInterval_iff i l).mp hl
      · exact (D.mem_alongCircle_iff c l).mp (hcut c ▸ Cycle.mem_coe_iff.mpr hl)
      · exact (hmem y l).mp hl
    intro s t h l hl hl'
    exact h ((key s l hl).symm.trans (key t l hl'))
  legs_cover := fun l => by
    rcases h : D.place l with (i | c) | y
    · exact ⟨Sum.inl (Sum.inl i), (D.mem_alongInterval_iff i l).mpr h⟩
    · have hl : l ∈ D.alongCircle c := (D.mem_alongCircle_iff c l).mpr h
      rw [← hcut c] at hl
      exact ⟨Sum.inl (Sum.inr c), Cycle.mem_coe_iff.mp hl⟩
    · exact ⟨Sum.inr y, (hmem y l).mpr h⟩
  linked_leg := D.linked_leg

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
/-- A leg of a diagram on the sites `(I ⊕ C) ⊕ Y` is listed at some site. -/
theorem exists_site (D : TangleDiagram ((I ⊕ C) ⊕ Y)) (l : D.L) : ∃ s, l ∈ D.legs s :=
  D.legs_cover l

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
/-- A leg of a diagram is listed at one site only. -/
theorem site_unique (D : TangleDiagram ((I ⊕ C) ⊕ Y)) {l : D.L} {s t : (I ⊕ C) ⊕ Y}
    (hs : l ∈ D.legs s) (ht : l ∈ D.legs t) : s = t := by
  by_contra h
  exact D.legs_disjoint s t h hs ht

/-- A Jacobi diagram on the sites `(I ⊕ C) ⊕ Y` is a mixed diagram: an end is placed on the
component or at the label where it is listed, and the list of a circle is read up to
rotation. -/
noncomputable def ofTangleDiagram (D : TangleDiagram ((I ⊕ C) ⊕ Y)) :
    MixedDiagram I C Y D.V D.L where
  toDiagram := D.graph
  linked_leg := D.linked_leg
  place := fun l => (exists_site D l).choose
  alongInterval := fun i => D.legs (Sum.inl (Sum.inl i))
  alongCircle := fun c => (D.legs (Sum.inl (Sum.inr c)) : Cycle D.L)
  nodup_alongInterval := fun _ => D.legs_nodup _
  nodup_alongCircle := fun _ => Cycle.nodup_coe_iff.mpr (D.legs_nodup _)
  mem_alongInterval_iff := fun _ l =>
    ⟨fun h => site_unique D (exists_site D l).choose_spec h,
      fun h => h ▸ (exists_site D l).choose_spec⟩
  mem_alongCircle_iff := fun _ l =>
    ⟨fun h => site_unique D (exists_site D l).choose_spec (Cycle.mem_coe_iff.mp h),
      fun h => Cycle.mem_coe_iff.mpr (h ▸ (exists_site D l).choose_spec)⟩

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
/-- In the mixed diagram of a diagram on the sites `(I ⊕ C) ⊕ Y`, an end is placed at the site
where it is listed. -/
theorem ofTangleDiagram_place_eq_iff (D : TangleDiagram ((I ⊕ C) ⊕ Y)) (l : D.L)
    (s : (I ⊕ C) ⊕ Y) : (ofTangleDiagram D).place l = s ↔ l ∈ D.legs s :=
  ⟨fun h => h ▸ (exists_site D l).choose_spec,
    fun h => site_unique D (exists_site D l).choose_spec h⟩

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
/-- Every Jacobi diagram on the sites `(I ⊕ C) ⊕ Y` is the diagram of a mixed diagram, with the
circles cut and the labelled vertices listed as in the given diagram. -/
theorem toTangleDiagram_ofTangleDiagram (D : TangleDiagram ((I ⊕ C) ⊕ Y)) :
    (ofTangleDiagram D).toTangleDiagram (fun c => D.legs (Sum.inl (Sum.inr c))) (fun _ => rfl)
      (fun y => D.legs (Sum.inr y)) (fun y => D.legs_nodup (Sum.inr y))
      (fun y l => (ofTangleDiagram_place_eq_iff D l (Sum.inr y)).symm) = D := by
  obtain ⟨V, L, graph, legs, h1, h2, h3, h4⟩ := D
  have hlegs : Sum.elim (Sum.elim (fun i => legs (Sum.inl (Sum.inl i)))
      fun c => legs (Sum.inl (Sum.inr c))) (fun y => legs (Sum.inr y)) = legs := by
    funext s
    rcases s with (_ | _) | _ <;> rfl
  simp only [toTangleDiagram, ofTangleDiagram]
  congr 1

/-- The mixed diagram of the Jacobi diagram of a mixed diagram is the mixed diagram, whatever
the cuts of its circles and the order in which its labelled vertices were listed. -/
theorem ofTangleDiagram_toTangleDiagram (D : MixedDiagram I C Y V L) (cut : C → List L)
    (hcut : ∀ c, (cut c : Cycle L) = D.alongCircle c) (lab : Y → List L)
    (hnd : ∀ y, (lab y).Nodup) (hmem : ∀ y l, l ∈ lab y ↔ D.place l = Sum.inr y) :
    ofTangleDiagram (D.toTangleDiagram cut hcut lab hnd hmem) = D := by
  refine ext_of_eq rfl (funext fun l => ?_) rfl (funext fun c => hcut c)
  rw [ofTangleDiagram_place_eq_iff]
  rcases h : D.place l with (i | c) | y
  · exact (D.mem_alongInterval_iff i l).mpr h
  · have hl : l ∈ D.alongCircle c := (D.mem_alongCircle_iff c l).mpr h
    rw [← hcut c] at hl
    exact Cycle.mem_coe_iff.mp hl
  · exact (hmem y l).mpr h

/-- The class of a mixed diagram in the space of mixed diagrams depends neither on the points
at which its circles are cut nor on the order in which the vertices of each label are
listed. -/
theorem of_toTangleDiagram_eq (k : Type*) [CommRing k] (D : MixedDiagram I C Y V L)
    (cut cut' : C → List L) (hcut : ∀ c, (cut c : Cycle L) = D.alongCircle c)
    (hcut' : ∀ c, (cut' c : Cycle L) = D.alongCircle c) (lab lab' : Y → List L)
    (hnd : ∀ y, (lab y).Nodup) (hmem : ∀ y l, l ∈ lab y ↔ D.place l = Sum.inr y)
    (hnd' : ∀ y, (lab' y).Nodup) (hmem' : ∀ y l, l ∈ lab' y ↔ D.place l = Sum.inr y) :
    @Eq (MixedSpace k (fun x : I ⊕ C => x.isRight) Y)
      (TangleSpace.of k _ (D.toTangleDiagram cut hcut lab hnd hmem))
      (TangleSpace.of k _ (D.toTangleDiagram cut' hcut' lab' hnd' hmem')) := by
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair
    (D := D.toTangleDiagram cut' hcut' lab' hnd' hmem')
    (E := D.toTangleDiagram cut hcut lab hnd hmem)
    (Equiv.refl _) (Equiv.refl _) (fun x => ?_) fun s => ?_)
  · have hx : ∀ z : HalfEdge V L,
        TangleDiagram.halfEdgeEquiv (Equiv.refl V) (Equiv.refl L) z = z := fun z => by
      rcases z with ⟨v, i⟩ | l <;> rfl
    exact (congrArg D.toDiagram.pair (hx x)).trans (hx (D.toDiagram.pair x)).symm
  · rcases s with (i | c) | y
    · exact SiteKind.SameLegs.of_eq _ (List.map_id _).symm
    · change (cut c).IsRotated ((cut' c).map (Equiv.refl L))
      rw [show (cut' c).map (Equiv.refl L) = cut' c from List.map_id _]
      exact Cycle.coe_eq_coe.mp ((hcut c).trans (hcut' c).symm)
    · change (lab y).Perm ((lab' y).map (Equiv.refl L))
      rw [show (lab' y).map (Equiv.refl L) = lab' y from List.map_id _]
      exact (List.perm_ext_iff_of_nodup (hnd y) (hnd' y)).mpr fun l => by
        rw [hmem, hmem']

end Sites

end MixedDiagram

end Jacobi
