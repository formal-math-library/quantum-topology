import Canon.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.SupportSO3Weight
import Canon.Jacobi.Truncation
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.Rat
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for the relations AS, IHX, STU and for the completed space of chord diagrams

A chord diagram is presented with choices: names for the vertices, a slot for each of the three
half-edges at a trivalent vertex, a starting point on each circle. In a presentation every
univalent vertex lies on exactly one component, once, finitely many components are met, and the
number of vertices is even; the presentations in which every trivalent vertex is joined to a
univalent one are exactly the Jacobi diagrams on a skeleton. Presentations that differ by the
names, by the starting points or by the slots in a cyclic order have one class in the space.

Every instance of the relations involves diagrams of one degree, and the space `A(X)` is the
direct sum of its parts of given degree; a function on chord diagrams that respects the
identification and the three relations extends to exactly one linear map. On the chord with both
ends on one component the STU relation gives the vanishing of the diagram with one trivalent
vertex, while the chord itself is not zero; on two crossing chords it is the difference of two
chord diagrams. Labels of the components are kept: the chords on two different components differ.
On a circle a chord diagram may be rotated, on an interval it may not. A dashed graph without
univalent vertices is allowed and is not zero: the theta graph. The Jacobi diagrams on the
skeleton, with a univalent vertex in every component, map to the chord diagrams.
The completed space holds the sum of the diagrams with `n` parallel chords over all `n`, none of
whose terms vanishes, and does not hold a sequence that repeats the chord.
Between two components, two crossing chords and two parallel chords are identified exactly when
one of the components is a circle. The completed space is the inverse limit of the quotients of
`A(X)` by the diagrams of degree greater than `N`: a family of elements that agree modulo these
comes from exactly one formal sum. `A(X)` lies in it as the sums with finitely many terms.
Between two intervals, two crossing chords and two parallel chords have different classes: the
weight system of the cross product separates them.
-/

namespace Jacobi

namespace SupportSpaceTest

open SupportSpace ListedDiagram SmallDiagram

/-! ### Presentations of chord diagrams -/

/-- The pairing of a chord beside a theta graph. -/
def chordThetaPair : HalfEdge (Fin 2) (Fin 2) → HalfEdge (Fin 2) (Fin 2)
  | Sum.inl (v, i) => Sum.inl (v + 1, -i)
  | Sum.inr l => Sum.inr (l + 1)

/-- A chord on the support beside a theta graph, a component without univalent vertices. -/
def chordTheta : ListedDiagram Unit :=
  .mk (V := Fin 2) (L := Fin 2)
    (graph :=
      { pair := ⟨chordThetaPair, chordThetaPair, by decide, by decide⟩
        pair_pair := by decide
        pair_ne := by decide })
    (legs := fun _ => [0, 1]) (legs_nodup := fun _ => by decide)
    (legs_disjoint := fun x y h => absurd (Subsingleton.elim x y) h)
    (legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩)

theorem strut_legs : strut.toSupport.legs () = [(0 : Fin 2), 1] := rfl

theorem chordOn_legs (b : Bool) :
    (chordOn b).legs b = [(0 : Fin 2), 1] ∧ (chordOn b).legs (!b) = [] := by
  cases b <;> exact ⟨rfl, rfl⟩

theorem chordBetween_legs :
    (chordBetween 0).legs false = [(0 : Fin 2)] ∧ (chordBetween 0).legs true = [(1 : Fin 2)] :=
  ⟨rfl, rfl⟩

/-- The theta graph is a chord diagram, on any support: it has two trivalent vertices and no
univalent vertex. -/
theorem card_theta (X : Type) :
    Fintype.card (ofClosed X Diagram.theta).V = 2 ∧
      Fintype.card (ofClosed X Diagram.theta).L = 0 :=
  ⟨rfl, rfl⟩

/-- Every univalent vertex lies on exactly one component of the support. -/
theorem existsUnique_component {X : Type} (D : ListedDiagram X) (l : D.L) :
    ∃! x, l ∈ D.legs x := by
  obtain ⟨x, hx⟩ := D.legs_cover l
  refine ⟨x, hx, fun y hy => ?_⟩
  by_contra hne
  exact D.legs_disjoint y x hne hy hx

/-- A univalent vertex occurs once in the list of its component. -/
theorem count_legs_le_one {X : Type} (D : ListedDiagram X) (x : X) (l : D.L) :
    (D.legs x).count l ≤ 1 :=
  List.nodup_iff_count_le_one.mp (D.legs_nodup x) l

/-- The numbers of univalent vertices on the components add up to the number of univalent
vertices. -/
theorem sum_length_legs {X : Type} [Fintype X] (D : ListedDiagram X) :
    ∑ x, (D.legs x).length = Fintype.card D.L := by
  classical
  have h1 : ∀ x, (D.legs x).length = (D.legs x).toFinset.card := fun x =>
    (List.toFinset_card_of_nodup (D.legs_nodup x)).symm
  have h2 : (Finset.univ : Finset D.L) = Finset.univ.biUnion fun x => (D.legs x).toFinset := by
    ext l
    obtain ⟨x, hx⟩ := D.legs_cover l
    simp only [Finset.mem_univ, Finset.mem_biUnion, List.mem_toFinset, true_and, true_iff]
    exact ⟨x, hx⟩
  rw [← Finset.card_univ, h2, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun x _ => h1 x
  · intro x _ y _ hxy
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl hl'
    exact D.legs_disjoint x y hxy (List.mem_toFinset.mp hl) (List.mem_toFinset.mp hl')

/-- A diagram meets finitely many components, whatever the set of labels: it is a diagram on the
compact 1-manifold formed by the components that carry a univalent vertex. -/
theorem finite_setOf_legs_ne_nil {X : Type} (D : ListedDiagram X) :
    {x | D.legs x ≠ []}.Finite := by
  classical
  refine (Set.finite_range fun l : D.L => (D.legs_cover l).choose).subset ?_
  intro x hx
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hx
  exact ⟨l, ((existsUnique_component D l).unique (D.legs_cover l).choose_spec hl)⟩

/-- The degree is half the number of vertices, which is even. -/
theorem two_mul_degree {X : Type} (D : ListedDiagram X) :
    2 * D.degree = Fintype.card D.V + Fintype.card D.L := by
  have h := Equiv.Perm.two_dvd_card_support (σ := D.graph.pair) (by ext a; simp [sq])
  have hs : D.graph.pair.support = Finset.univ := by
    ext a
    simp [Equiv.Perm.mem_support, D.graph.pair_ne]
  rw [hs, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  unfold ListedDiagram.degree
  omega

theorem degree_strut : strut.toSupport.degree = 1 := by decide

theorem degree_tripod : tripod.toSupport.degree = 2 := by decide

theorem degree_crossedChords : crossedChords.toSupport.degree = 2 := by decide

theorem degree_theta (X : Type) : (ofClosed X Diagram.theta).degree = 1 := by
  change (Fintype.card (Fin 2) + Fintype.card Empty) / 2 = 1
  decide

theorem degree_empty (X : Type) : (ListedDiagram.empty X).degree = 0 := by
  change (Fintype.card Empty + Fintype.card Empty) / 2 = 0
  decide

theorem degree_chordTheta : chordTheta.degree = 2 := by decide

/-- Unlike a Jacobi diagram on a skeleton, a chord diagram may have trivalent vertices and no
univalent vertex. -/
theorem exists_card_L_eq_zero_of_card_V_eq_two (X : Type) :
    ∃ D : ListedDiagram X, Fintype.card D.V = 2 ∧ Fintype.card D.L = 0 :=
  ⟨ofClosed X Diagram.theta, card_theta X⟩

/-- The chord diagrams in which every trivalent vertex is joined to a univalent vertex by a chain
of edges are exactly the Jacobi diagrams on the skeleton. -/
theorem exists_toSupport_eq_iff {X : Type} (D : ListedDiagram X) :
    (∃ T : TangleDiagram X, T.toSupport = D) ↔
      ∀ v : D.V, ∃ l : D.L, D.graph.Linked (Sum.inl v) (Sum.inr l) := by
  constructor
  · rintro ⟨T, rfl⟩
    exact T.linked_leg
  · intro h
    exact ⟨{ V := D.V, L := D.L, graph := D.graph, legs := D.legs, legs_nodup := D.legs_nodup
             legs_disjoint := D.legs_disjoint, legs_cover := D.legs_cover, linked_leg := h }, rfl⟩

/-- The theta graph is not a Jacobi diagram on a skeleton. -/
theorem not_exists_toSupport_eq_theta (X : Type) :
    ¬ ∃ T : TangleDiagram X, T.toSupport = ofClosed X Diagram.theta := by
  rw [exists_toSupport_eq_iff]
  intro h
  obtain ⟨l, -⟩ := h (0 : Fin 2)
  exact l.elim

/-- In the chord beside the theta graph, no chain of edges leads from a trivalent vertex to a
univalent one: it is not a Jacobi diagram on a skeleton either. -/
theorem not_exists_toSupport_eq_chordTheta :
    ¬ ∃ T : TangleDiagram Unit, T.toSupport = chordTheta := by
  rw [exists_toSupport_eq_iff]
  intro h
  obtain ⟨l, hl⟩ := h (0 : Fin 2)
  have key : ∀ b : Fin 2 ⊕ Fin 2, chordTheta.graph.Linked (Sum.inl (0 : Fin 2)) b →
      ∃ w : Fin 2, b = Sum.inl w := by
    intro b hb
    induction hb with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨w, rfl⟩ := ih
      obtain ⟨a, ha, rfl⟩ := hbc
      rcases a with ⟨u, i⟩ | m
      · exact ⟨(show Fin 2 from u) + 1, rfl⟩
      · simp [Diagram.vertexOf] at ha
  obtain ⟨w, hw⟩ := key _ hl
  simp at hw

/-! ### Presentations of one diagram -/

/-- The identification of diagrams is an equivalence relation. -/
theorem iso_equivalence {X : Type} (closed : X → Bool) :
    Equivalence (ListedDiagram.Iso closed) :=
  ⟨Iso.refl closed, Iso.symm, Iso.trans⟩

/-- Identified diagrams have the same class in the space of chord diagrams. -/
theorem of_eq_of_iso (k : Type*) [CommRing k] {X : Type} {closed : X → Bool}
    {D E : ListedDiagram X} (h : ListedDiagram.Iso closed D E) :
    SupportSpace.of k closed E = SupportSpace.of k closed D :=
  SupportSpace.of_iso h

/-- The starting point on a circle is not part of a diagram: the diagram whose lists on the
circles are rotated has the same class. -/
theorem of_withLegs_of_isRotated (k : Type*) [CommRing k] {X : Type} {closed : X → Bool}
    (D : ListedDiagram X) (legs : X → List D.L) (h : ∀ x, (legs x).Perm (D.legs x))
    (h' : ∀ x, if closed x then (legs x).IsRotated (D.legs x) else legs x = D.legs x) :
    SupportSpace.of k closed (D.withLegs legs h) = SupportSpace.of k closed D :=
  SupportSpace.of_iso (iso_withLegs D legs h h')

/-- The names of the univalent vertices are not part of a diagram: the chord between two
components with its ends named one way or the other has one class. -/
theorem of_chordBetween (k : Type*) [CommRing k] (closed : Bool → Bool) :
    SupportSpace.of k closed (chordBetween 1) = SupportSpace.of k closed (chordBetween 0) := by
  refine SupportSpace.of_iso ⟨Equiv.refl _, Equiv.swap (0 : Fin 2) (1 : Fin 2), ?_, fun x => ?_⟩
  · refine Diagram.ext fun a => ?_
    rcases a with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · have h : (chordBetween 1).legs x = ((chordBetween 0).legs x).map
        (Equiv.swap (0 : Fin 2) (1 : Fin 2)) := by
      cases x <;> rfl
    split_ifs
    · rw [h]
      exact List.IsRotated.refl _
    · exact h

variable {k : Type*} [CommRing k] {X : Type} {closed : X → Bool}

/-! ### The relations -/

/-- Every instance of the relations AS, IHX and STU, and of the identification of diagrams,
involves diagrams of one degree only. -/
theorem degree_eq_of_mem_relators {r : ListedDiagram X →₀ k}
    (hr : r ∈ SupportSpace.relators k closed) : ∃ n, ∀ D ∈ r.support, D.degree = n := by
  classical
  have single : ∀ {A B : ListedDiagram X}, B ∈ (Finsupp.single A (1 : k)).support → B = A :=
    fun h => Finset.mem_singleton.mp (Finsupp.support_single_subset h)
  rcases hr with (((⟨D, E, h, rfl⟩ | ⟨D, v, i, j, hij, rfl⟩) | ⟨D, v, w, hvw, hD, rfl⟩) |
    ⟨D, x, l₁, l₂, p, q, hpq, hl, rfl⟩)
  · refine ⟨D.degree, fun F hF => ?_⟩
    rcases Finset.mem_union.mp (Finsupp.support_sub hF) with h' | h'
    · rw [single h', degree_eq_of_iso h]
    · rw [single h']
  · refine ⟨D.degree, fun F hF => ?_⟩
    rcases Finset.mem_union.mp (Finsupp.support_add hF) with h' | h'
    · rw [single h']; rfl
    · rw [single h']
  · refine ⟨D.degree, fun F hF => ?_⟩
    rcases Finset.mem_union.mp (Finsupp.support_add hF) with h' | h'
    · rcases Finset.mem_union.mp (Finsupp.support_sub h') with h'' | h''
      · rw [single h'']
      · rw [single h'']; rfl
    · rw [single h']; rfl
  · refine ⟨D.degree, fun F hF => ?_⟩
    rcases Finset.mem_union.mp (Finsupp.support_add hF) with h' | h'
    · rcases Finset.mem_union.mp (Finsupp.support_sub h') with h'' | h''
      · rw [single h'', degree_fuse]
      · rw [single h'']
    · rw [single h']; rfl

/-- The universal property of `A(X)`: a function on chord diagrams that takes equal values on
identified diagrams and respects AS, IHX and STU extends to exactly one linear map. -/
theorem existsUnique_linearMap {M : Type*} [AddCommGroup M] [Module k M]
    (f : ListedDiagram X → M)
    (hiso : ∀ D E, ListedDiagram.Iso closed D E → f E = f D)
    (has : ∀ (D : ListedDiagram X) (v : D.V) (i j : Fin 3), i ≠ j →
      f (D.swapSlots v i j) = - f D)
    (hihx : ∀ (D : ListedDiagram X) (v w : D.V), v ≠ w →
      D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) → f D = f (D.ihxH v w) - f (D.ihxX v w))
    (hstu : ∀ (D : ListedDiagram X) (x : X) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q),
      D.legs x = l₁ ++ p :: q :: l₂ →
      f (D.fuse p q hpq) = f D - f (D.permLegs (Equiv.swap p q))) :
    ∃! φ : SupportSpace k closed →ₗ[k] M, ∀ D, φ (of k closed D) = f D :=
  ⟨lift f hiso has hihx hstu, fun D => lift_of f hiso has hihx hstu D,
    fun φ hφ => hom_ext fun D => by rw [hφ, lift_of]⟩

/-- The classes of the chord diagrams span `A(X)`. -/
theorem span_range_of_eq_top : Submodule.span k (Set.range (of k closed)) = ⊤ :=
  span_range_of

/-- AS: reversing the cyclic order at a trivalent vertex changes the sign. -/
theorem of_swapSlots_eq_neg (D : ListedDiagram X) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    of k closed (D.swapSlots v i j) = - of k closed D :=
  of_swapSlots D v hij

/-- Moving the three edges at a trivalent vertex round, which keeps the cyclic order, does not
change the class. -/
theorem of_swapSlots_swapSlots (D : ListedDiagram X) (v : D.V) :
    of k closed ((D.swapSlots v 0 1).swapSlots v 1 2) = of k closed D := by
  have h := of_swapSlots (k := k) (closed := closed) (D.swapSlots v 0 1) v
    (i := 1) (j := 2) (by decide)
  rw [h, of_swapSlots D v (by decide), neg_neg]

/-- IHX, in the form `I = H - X`. -/
theorem of_eq_ihxH_sub_ihxX (D : ListedDiagram X) {v w : D.V} (hvw : v ≠ w)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    of k closed D = of k closed (D.ihxH v w) - of k closed (D.ihxX v w) :=
  of_ihx D hvw hD

/-- IHX as a sum: with AS, the diagram is the sum of the two diagrams in which slot `2` of the
first vertex has exchanged partners with slot `1`, respectively `2`, of the second. -/
theorem of_eq_add_of_conj (D : ListedDiagram X) {v w : D.V} (hvw : v ≠ w)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    of k closed D = of k closed (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1))))
      + of k closed (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) :=
  of_ihx_add D hvw hD

/-- STU, in the form `S = T - U`. -/
theorem of_fuse_eq_sub (D : ListedDiagram X) {x : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    of k closed (D.fuse p q hpq) = of k closed D - of k closed (D.permLegs (Equiv.swap p q)) :=
  of_stu D hpq hl

/-- In the diagram `S` of an STU relation the new vertex is joined, in this cyclic order, to the
univalent vertex on the support, to the former partner of the second univalent vertex and to that
of the first: for the first two ends `0`, `1` of two crossing chords `0 — 2`, `1 — 3`, to the
new end, to `3` and to `2`. -/
theorem fuse_crossedChords_pair :
    (crossedChords.toSupport.fuse (0 : Fin 4) (1 : Fin 4) (by decide : (0 : Fin 4) ≠ 1)).graph.pair
        (Sum.inl (none, 0)) = Sum.inr ⟨(0 : Fin 4), (by decide : (0 : Fin 4) ≠ 1)⟩ ∧
      (crossedChords.toSupport.fuse (0 : Fin 4) (1 : Fin 4)
        (by decide : (0 : Fin 4) ≠ 1)).graph.pair
        (Sum.inl (none, 1)) = Sum.inr ⟨(3 : Fin 4), (by decide : (3 : Fin 4) ≠ 1)⟩ ∧
      (crossedChords.toSupport.fuse (0 : Fin 4) (1 : Fin 4)
        (by decide : (0 : Fin 4) ≠ 1)).graph.pair
        (Sum.inl (none, 2)) = Sum.inr ⟨(2 : Fin 4), (by decide : (2 : Fin 4) ≠ 1)⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-! ### Values -/

/-- The chord with its two ends exchanged is identified with the chord. -/
theorem strut_iso_permLegs (closed : Unit → Bool) :
    ListedDiagram.Iso closed strut.toSupport
      (strut.toSupport.permLegs (Equiv.swap (0 : Fin 2) (1 : Fin 2))) := by
  refine ⟨Equiv.refl _, Equiv.swap (0 : Fin 2) (1 : Fin 2), ?_, fun x => ?_⟩
  · refine Diagram.ext fun a => ?_
    rcases a with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · split_ifs
    · exact List.IsRotated.refl _
    · rfl

/-- The diagram with one trivalent vertex joined to a point of the support and to itself vanishes
by STU: it is the difference of the chord and the chord. -/
theorem of_fuse_strut_eq_zero (closed : Unit → Bool) :
    of ℚ closed (strut.toSupport.fuse (0 : Fin 2) (1 : Fin 2) (by decide : (0 : Fin 2) ≠ 1))
      = 0 := by
  rw [of_stu (k := ℚ) (closed := closed) strut.toSupport (x := ()) (l₁ := []) (l₂ := [])
    (p := (0 : Fin 2)) (q := (1 : Fin 2)) (by decide : (0 : Fin 2) ≠ 1) rfl, sub_eq_zero]
  exact (of_iso (strut_iso_permLegs closed)).symm

/-- The chord is not zero. -/
theorem of_strut_ne_zero (closed : Unit → Bool) : of ℚ closed strut.toSupport ≠ 0 := by
  intro h
  have h1 := congrArg (chordIndicator (k := ℚ) (closed := closed) (fun _ => True)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ => Iff.rfl)) h
  rw [chordIndicator_of, map_zero, if_pos ⟨inferInstanceAs (IsEmpty Empty), trivial⟩] at h1
  exact one_ne_zero h1

/-- STU on two crossing chords on an interval: merging the first two univalent vertices gives the
difference of the two crossing chords and the diagram in which these two vertices have exchanged
places. -/
theorem of_fuse_crossedChords :
    of ℚ (fun _ : Unit => false)
        (crossedChords.toSupport.fuse (0 : Fin 4) (1 : Fin 4) (by decide : (0 : Fin 4) ≠ 1))
      = of ℚ (fun _ : Unit => false) crossedChords.toSupport
        - of ℚ (fun _ : Unit => false)
          (crossedChords.toSupport.permLegs (Equiv.swap (0 : Fin 4) (1 : Fin 4))) :=
  of_stu (k := ℚ) (closed := fun _ : Unit => false) crossedChords.toSupport (x := ()) (l₁ := [])
    (l₂ := [(2 : Fin 4), (3 : Fin 4)]) (p := (0 : Fin 4)) (q := (1 : Fin 4))
    (by decide : (0 : Fin 4) ≠ 1) rfl

/-- STU on two crossing chords `0 — 2`, `1 — 3` on an interval, with the diagram `S` read off:
its new vertex is joined, in this cyclic order, to the univalent vertex left on the support, to
`3` and to `2`, the former partners of the second and of the first of the merged vertices, and the
class of `S` is the difference of the two crossing chords and of the diagram in which the first
two univalent vertices have exchanged their places. -/
theorem of_fuse_crossedChords_cyclicOrder :
    ((crossedChords.toSupport.fuse (0 : Fin 4) (1 : Fin 4)
          (by decide : (0 : Fin 4) ≠ 1)).graph.pair
        (Sum.inl (none, 0)) = Sum.inr ⟨(0 : Fin 4), (by decide : (0 : Fin 4) ≠ 1)⟩ ∧
      (crossedChords.toSupport.fuse (0 : Fin 4) (1 : Fin 4)
          (by decide : (0 : Fin 4) ≠ 1)).graph.pair
        (Sum.inl (none, 1)) = Sum.inr ⟨(3 : Fin 4), (by decide : (3 : Fin 4) ≠ 1)⟩ ∧
      (crossedChords.toSupport.fuse (0 : Fin 4) (1 : Fin 4)
          (by decide : (0 : Fin 4) ≠ 1)).graph.pair
        (Sum.inl (none, 2)) = Sum.inr ⟨(2 : Fin 4), (by decide : (2 : Fin 4) ≠ 1)⟩) ∧
    of ℚ (fun _ : Unit => false)
        (crossedChords.toSupport.fuse (0 : Fin 4) (1 : Fin 4) (by decide : (0 : Fin 4) ≠ 1))
      = of ℚ (fun _ : Unit => false) crossedChords.toSupport
        - of ℚ (fun _ : Unit => false)
          (crossedChords.toSupport.permLegs (Equiv.swap (0 : Fin 4) (1 : Fin 4))) :=
  ⟨fuse_crossedChords_pair, of_fuse_crossedChords⟩

/-- The diagram `S` of the STU relation on two crossing chords, a tripod with its three ends on
the component, is not zero: the weight system of the cross product, with the trace of the product
of the matrices of the colours along the component, takes the values `6` and `12` on the two
other diagrams of the relation. -/
theorem of_fuse_crossedChords_ne_zero (closed : Unit → Bool) :
    of ℚ closed
      (crossedChords.toSupport.fuse (0 : Fin 4) (1 : Fin 4) (by decide : (0 : Fin 4) ≠ 1)) ≠ 0 :=
  SupportSpace.of_fuse_crossedChords_ne_zero ℚ closed

/-- On one component, an interval or a circle, two crossing chords and two chords side by side
have different classes: the order of the univalent vertices along a component matters. -/
theorem of_crossedChords_ne_of_parallelChords (closed : Unit → Bool) :
    of ℚ closed crossedChords.toSupport ≠ of ℚ closed parallelChords.toSupport :=
  SupportSpace.of_crossedChords_ne_of_parallelChords ℚ closed

/-- The labels of the components are kept: the chord on one component and the chord on the other
component have different classes. -/
theorem of_chordOn_ne (closed : Bool → Bool) :
    of ℚ closed (chordOn false) ≠ of ℚ closed (chordOn true) := by
  intro h
  have h1 := congrArg (chordIndicator (k := ℚ) (closed := closed)
    (fun D => (D.legs false).length = 2)
    (fun D E hDE => by
      obtain ⟨f, g, -, hl⟩ := hDE
      have hx := hl false
      have : (E.legs false).length = (D.legs false).length := by
        split_ifs at hx
        · rw [hx.perm.length_eq, List.length_map]
        · rw [hx, List.length_map]
      rw [this])
    (fun D x l₁ l₂ p q _ => by
      rw [show ((D.permLegs (Equiv.swap p q)).legs false).length = (D.legs false).length from
        List.length_map _])) h
  rw [chordIndicator_of, chordIndicator_of,
    if_pos ⟨inferInstanceAs (IsEmpty Empty), rfl⟩, if_neg (fun h => absurd h.2 (by decide))]
    at h1
  exact one_ne_zero h1

/-- Rotating a chord diagram along a circle: two chords side by side and two nested chords are
identified. -/
theorem parallelChords_iso_nestedChords :
    ListedDiagram.Iso (fun _ : Unit => true) parallelChords.toSupport nestedChords.toSupport := by
  refine ⟨Equiv.refl _, finRotate 4, ?_, fun x => ?_⟩
  · refine Diagram.ext fun a => ?_
    rcases a with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · rw [if_pos rfl]
    change List.IsRotated [(0 : Fin 4), 1, 2, 3] ([(0 : Fin 4), 1, 2, 3].map (finRotate 4))
    exact ⟨1, by decide⟩

/-- On a circle, two nested chords and two chords side by side have the same class. -/
theorem of_nestedChords_eq (k : Type*) [CommRing k] :
    of k (fun _ : Unit => true) nestedChords.toSupport
      = of k (fun _ : Unit => true) parallelChords.toSupport :=
  of_iso parallelChords_iso_nestedChords

/-- On an interval the order of the univalent vertices is kept: two chords side by side and two
nested chords are not identified. -/
theorem not_iso_interval_parallel_nested :
    ¬ ListedDiagram.Iso (fun _ : Unit => false) parallelChords.toSupport
      nestedChords.toSupport := by
  rintro ⟨f, (g : Fin 4 ≃ Fin 4), hG, hl⟩
  have h1 : [(0 : Fin 4), 1, 2, 3] = [(0 : Fin 4), 1, 2, 3].map g := by
    have := hl ()
    rwa [if_neg (by simp)] at this
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
  have h2 : nestedChords.graph.pair (Sum.inr (g (0 : Fin 4))) = Sum.inr (g (1 : Fin 4)) := by
    have h3 : nestedChords.graph = _ := hG
    rw [h3]
    exact Diagram.map_pair_apply _ parallelChords.graph (Sum.inr (0 : Fin 4))
  rw [← h1.1, ← h1.2.1] at h2
  have h4 : (Sum.inr (3 : Fin 4) : HalfEdge Empty (Fin 4)) = Sum.inr (1 : Fin 4) := h2
  exact absurd (Sum.inr.inj h4) (by decide)

/-- Two parallel chords between two components and two crossing chords between them are
identified when one of the components is a circle: the diagram is rotated along it. -/
theorem iso_twoChordsBetween {closed : Bool → Bool}
    (h : closed false = true ∨ closed true = true) :
    ListedDiagram.Iso closed (twoChordsBetween false) (twoChordsBetween true) := by
  by_cases ht : closed true = true
  · refine ⟨Equiv.refl _, Equiv.refl _, ?_, fun x => ?_⟩
    · refine Diagram.ext fun a => ?_
      rcases a with ⟨v, i⟩ | l
      · exact v.elim
      · rfl
    · cases x
      · have h1 : (twoChordsBetween true).legs false
            = ((twoChordsBetween false).legs false).map (Equiv.refl _) := rfl
        split_ifs
        · rw [h1]
          exact List.IsRotated.refl _
        · exact h1
      · rw [if_pos ht]
        exact ⟨1, rfl⟩
  · have hf : closed false = true := h.resolve_right ht
    refine ⟨Equiv.refl _, Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl Bool), ?_,
      fun x => ?_⟩
    · refine Diagram.ext fun a => ?_
      rcases a with ⟨v, i⟩ | ⟨i, b⟩
      · exact v.elim
      · fin_cases i <;> cases b <;> rfl
    · cases x
      · rw [if_pos hf]
        exact ⟨1, rfl⟩
      · rw [if_neg ht]
        rfl

/-- Between two intervals, two parallel chords and two crossing chords are not identified. -/
theorem not_iso_twoChordsBetween {closed : Bool → Bool} (hf : closed false = false)
    (ht : closed true = false) :
    ¬ ListedDiagram.Iso closed (twoChordsBetween false) (twoChordsBetween true) := by
  rintro ⟨f, (g : Fin 2 × Bool ≃ Fin 2 × Bool), hG, hl⟩
  have h1 : [((0 : Fin 2), false), ((1 : Fin 2), false)]
      = [((0 : Fin 2), false), ((1 : Fin 2), false)].map g := by
    have := hl false
    rwa [if_neg (by simp [hf])] at this
  have h2 : [((1 : Fin 2), true), ((0 : Fin 2), true)]
      = [((0 : Fin 2), true), ((1 : Fin 2), true)].map g := by
    have := hl true
    rwa [if_neg (by simp [ht])] at this
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1 h2
  have h3 : (twoChordsBetween true).graph.pair (Sum.inr (g ((0 : Fin 2), false)))
      = Sum.inr (g ((0 : Fin 2), true)) := by
    have h4 : (twoChordsBetween true).graph = _ := hG
    rw [h4]
    exact Diagram.map_pair_apply _ (twoChordsBetween false).graph (Sum.inr ((0 : Fin 2), false))
  rw [← h1.1, ← h2.1] at h3
  have h5 : (Sum.inr ((0 : Fin 2), true) : HalfEdge Empty (Fin 2 × Bool))
      = Sum.inr ((1 : Fin 2), true) := h3
  exact absurd (congrArg Prod.fst (Sum.inr.inj h5)) (by decide)

/-- Rotation is allowed on circles only: the difference of two crossing chords between two
components and of two parallel chords between them is an instance of the relations, of the
identification of diagrams, exactly when one of the two components is a circle. -/
theorem sub_mem_relators_twoChordsBetween_iff (closed : Bool → Bool) :
    Finsupp.single (twoChordsBetween true) (1 : ℚ) - Finsupp.single (twoChordsBetween false) 1
      ∈ SupportSpace.relators ℚ closed ↔ closed false = true ∨ closed true = true := by
  classical
  refine ⟨fun hr => ?_,
    fun h => Or.inl (Or.inl (Or.inl ⟨_, _, iso_twoChordsBetween h, rfl⟩))⟩
  by_contra hc
  rw [not_or] at hc
  have hf : closed false = false := by simpa using hc.1
  have ht : closed true = false := by simpa using hc.2
  have hne : twoChordsBetween false ≠ twoChordsBetween true := fun h =>
    not_iso_twoChordsBetween hf ht (h ▸ Iso.refl closed (twoChordsBetween false))
  -- the sum of the coefficients of the difference is zero
  have h0 : Finsupp.lift ℚ ℚ (ListedDiagram Bool) (fun _ => (1 : ℚ))
      (Finsupp.single (twoChordsBetween true) (1 : ℚ)
        - Finsupp.single (twoChordsBetween false) 1) = 0 := by
    simp only [map_sub, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul,
      sub_self]
  rcases hr with ((⟨D, E, hiso, hr⟩ | ⟨D, v, i, j, -, hr⟩) | ⟨D, v, w, -, -, hr⟩) |
    ⟨D, x, l₁, l₂, p, q, hpq, -, hr⟩
  · have e1 := DFunLike.congr_fun hr (twoChordsBetween true)
    have e0 := DFunLike.congr_fun hr (twoChordsBetween false)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, if_pos, if_neg hne,
      if_neg hne.symm] at e1 e0
    by_cases hE : E = twoChordsBetween true
    · by_cases hD : D = twoChordsBetween false
      · subst hE hD
        exact not_iso_twoChordsBetween hf ht hiso
      · rw [if_neg (hE ▸ hne.symm), if_neg hD] at e0
        norm_num at e0
    · rw [if_neg hE] at e1
      split_ifs at e1 <;> norm_num at e1
  · rw [hr] at h0
    simp only [map_add, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul] at h0
    norm_num at h0
  · rw [hr] at h0
    simp only [map_add, map_sub, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
      one_smul] at h0
    norm_num at h0
  · rw [hr] at h0
    simp only [map_add, map_sub, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
      one_smul] at h0
    norm_num at h0

/-- Two crossing chords between two components and two parallel chords between them have one
class when one of the components is a circle: the diagram is rotated along it. -/
theorem of_twoChordsBetween_eq (k : Type*) [CommRing k] {closed : Bool → Bool}
    (h : closed false = true ∨ closed true = true) :
    of k closed (twoChordsBetween true) = of k closed (twoChordsBetween false) :=
  of_iso (iso_twoChordsBetween h)

/-- Between two intervals, two crossing chords and two parallel chords have different classes,
over any ring other than zero: the weight system of the cross product, with an entry of the
product of the matrices of the colours along each interval, takes the values `0` and `1` on
them. -/
theorem of_twoChordsBetween_ne (k : Type*) [CommRing k] [Nontrivial k] :
    of k (fun _ : Bool => false) (twoChordsBetween true)
      ≠ of k (fun _ : Bool => false) (twoChordsBetween false) :=
  SupportSpace.of_twoChordsBetween_ne k

/-- Rotation is allowed on circles only, in the space itself: two crossing chords between two
components and two parallel chords between them have the same class exactly when one of the two
components is a circle. -/
theorem of_twoChordsBetween_eq_iff (closed : Bool → Bool) :
    of ℚ closed (twoChordsBetween true) = of ℚ closed (twoChordsBetween false)
      ↔ closed false = true ∨ closed true = true := by
  refine ⟨fun h => ?_, of_twoChordsBetween_eq ℚ⟩
  by_contra hc
  rw [not_or] at hc
  have hcl : closed = fun _ => false := funext fun x => by
    cases x
    · simpa using hc.1
    · simpa using hc.2
  subst hcl
  exact SupportSpace.of_twoChordsBetween_ne ℚ h

/-- A dashed graph without univalent vertices is a chord diagram, and the theta graph is not
zero in `A(X)`, whatever the support. -/
theorem of_theta_ne_zero {X : Type} (closed : X → Bool) :
    of ℚ closed (ofClosed X Diagram.theta) ≠ 0 := by
  intro h
  have h1 := congrArg (toClosed (k := ℚ) (closed := closed)) h
  rw [toClosed_of_ofClosed, map_zero] at h1
  exact cls_theta_ne_zero ℚ h1

/-- IHX at an edge of the theta graph, with its diagrams read off: `X` is the theta graph with the
cyclic order reversed at one vertex, so its class is minus that of the theta graph, and `H` is the
graph with a loop at each vertex, whose class vanishes by AS; the relation `I = H - X` then reads
`θ = 0 + θ`. -/
theorem of_ihx_theta {X : Type} (closed : X → Bool) :
    of ℚ closed ((ofClosed X Diagram.theta).ihxX (0 : Fin 2) (1 : Fin 2))
        = - of ℚ closed (ofClosed X Diagram.theta) ∧
      of ℚ closed ((ofClosed X Diagram.theta).ihxH (0 : Fin 2) (1 : Fin 2)) = 0 := by
  have key : ∀ (D : ListedDiagram X) (G G' : Diagram D.V D.L), G = G' →
      ListedDiagram.ofNames D.names G D.legs D.legs_nodup D.legs_disjoint D.legs_cover
        = ListedDiagram.ofNames D.names G' D.legs D.legs_nodup D.legs_disjoint D.legs_cover := by
    intro D G G' hG
    rw [hG]
  have hX : (ofClosed X Diagram.theta).ihxX (0 : Fin 2) (1 : Fin 2)
      = (ofClosed X Diagram.theta).swapSlots (1 : Fin 2) 1 2 := by
    refine key (ofClosed X Diagram.theta) _ _ (Diagram.ext fun a => ?_)
    rcases a with ⟨v, i⟩ | l
    · fin_cases v <;> fin_cases i <;> rfl
    · exact l.elim
  have hH : ((ofClosed X Diagram.theta).ihxH (0 : Fin 2) (1 : Fin 2)).swapSlots (0 : Fin 2) 1 2
      = (ofClosed X Diagram.theta).ihxH (0 : Fin 2) (1 : Fin 2) := by
    refine key (ofClosed X Diagram.theta) _ _ (Diagram.ext fun a => ?_)
    rcases a with ⟨v, i⟩ | l
    · fin_cases v <;> fin_cases i <;> rfl
    · exact l.elim
  refine ⟨?_, ?_⟩
  · rw [hX]
    exact of_swapSlots (k := ℚ) (closed := closed) (ofClosed X Diagram.theta) (1 : Fin 2)
      (i := 1) (j := 2) (by decide)
  · have h := of_swapSlots (k := ℚ) (closed := closed)
      ((ofClosed X Diagram.theta).ihxH (0 : Fin 2) (1 : Fin 2)) (0 : Fin 2) (i := 1) (j := 2)
      (by decide)
    rw [hH] at h
    have h2 : (2 : ℚ) • of ℚ closed ((ofClosed X Diagram.theta).ihxH (0 : Fin 2) (1 : Fin 2))
        = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The empty diagram is not zero, and differs from the theta graph. -/
theorem of_empty_ne_of_theta {X : Type} (closed : X → Bool) :
    of ℚ closed (ListedDiagram.empty X) ≠ of ℚ closed (ofClosed X Diagram.theta) := by
  intro h
  have h1 := congrArg (chordIndicator (k := ℚ) (closed := closed) (fun _ => True)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ => Iff.rfl)) h
  rw [chordIndicator_of, chordIndicator_of, if_pos ⟨inferInstanceAs (IsEmpty Empty), trivial⟩,
    if_neg (fun h => (h.1 : IsEmpty (Fin 2)).false 0)] at h1
  exact one_ne_zero h1

/-- The Jacobi diagrams on the skeleton, in which every component of a diagram has a univalent
vertex, satisfy in `A(X)` the relations of the space that they span: a diagram is sent to
itself. -/
theorem exists_linearMap_tangleSpace (k : Type*) [CommRing k] {X : Type} (closed : X → Bool) :
    ∃ φ : TangleSpace k (skeletonKinds closed) →ₗ[k] SupportSpace k closed,
      ∀ D : TangleDiagram X,
        φ (TangleSpace.of k (skeletonKinds closed) D) = of k closed D.toSupport :=
  ⟨ofTangle, ofTangle_of⟩

/-! ### The grading and the completion -/

/-- The class of a chord diagram lies in the part of its degree. -/
theorem of_mem_degreePart_degree (D : ListedDiagram X) :
    of k closed D ∈ degreePart k closed D.degree :=
  of_mem_degreePart D

/-- The chord has degree one, the theta graph has degree one, the tripod degree two and the
diagram with `n` chords degree `n`. -/
theorem degree_values (X : Type) (n : ℕ) :
    strut.toSupport.degree = 1 ∧ (ofClosed X Diagram.theta).degree = 1 ∧
      tripod.toSupport.degree = 2 ∧ (manyChords n).degree = n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (Fintype.card Empty + Fintype.card (Fin 2)) / 2 = 1
    simp
  · change (Fintype.card (Fin 2) + Fintype.card Empty) / 2 = 1
    simp
  · change (Fintype.card Unit + Fintype.card (Fin 3)) / 2 = 2
    simp
  · change (Fintype.card Empty + Fintype.card (Fin n × Bool)) / 2 = n
    simp

/-- `A(X)` is the direct sum of its parts of degree `n`. -/
theorem isInternal_degreePart : DirectSum.IsInternal (degreePart k closed) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_degreePart
    iSup_degreePart

/-- The chord, of degree one, does not lie in the part of degree two. -/
theorem of_strut_notMem_degreePart_two (closed : Unit → Bool) :
    of ℚ closed strut.toSupport ∉ degreePart ℚ closed 2 := by
  intro h
  have h1 := eq_zero_of_mem_degreePart (degreeProj ℚ closed 1) (fun D hD => by
    rw [degreeProj_of, if_neg (by omega)]) h
  rw [degreeProj_of, if_pos (degree_values Unit 0).1] at h1
  exact of_strut_ne_zero closed h1

/-- The theta graph, of degree one, does not lie in the part of degree zero. -/
theorem of_theta_notMem_degreePart_zero {X : Type} (closed : X → Bool) :
    of ℚ closed (ofClosed X Diagram.theta) ∉ degreePart ℚ closed 0 := by
  intro h
  have h1 := eq_zero_of_mem_degreePart (degreeProj ℚ closed 1) (fun D hD => by
    rw [degreeProj_of, if_neg (by omega)]) h
  rw [degreeProj_of, if_pos (degree_values X 0).2.1] at h1
  exact of_theta_ne_zero closed h1

/-- The diagram with `n` chords is not zero. -/
theorem of_manyChords_ne_zero (k : Type*) [CommRing k] [Nontrivial k] (closed : Unit → Bool)
    (n : ℕ) : of k closed (manyChords n) ≠ 0 := by
  intro h
  have h1 := congrArg (chordIndicator (k := k) (closed := closed) (fun _ => True)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ => Iff.rfl)) h
  rw [chordIndicator_of, map_zero, if_pos ⟨inferInstanceAs (IsEmpty Empty), trivial⟩] at h1
  exact one_ne_zero h1

/-- The completed space holds the infinite sum of the diagrams with `n` chords, `n = 0, 1, 2, …`,
none of whose terms is zero. -/
theorem manyChords_mem_completed (k : Type*) [CommRing k] (closed : Unit → Bool) :
    (fun n => of k closed (manyChords n)) ∈ Completed k closed := by
  intro n
  have h := of_mem_degreePart (k := k) (closed := closed) (manyChords n)
  rwa [(degree_values Unit n).2.2.2] at h

/-- The completed space holds infinite sums: an element none of whose terms is zero. -/
theorem exists_mem_completed_forall_ne_zero (closed : Unit → Bool) :
    ∃ a ∈ Completed ℚ closed, ∀ n, a n ≠ 0 :=
  ⟨_, manyChords_mem_completed ℚ closed, of_manyChords_ne_zero ℚ closed⟩

/-- The term of index zero of an element has degree zero: the sequence with the chord, of degree
one, at index zero and zero elsewhere is not in the completed space. -/
theorem strut_at_zero_notMem_completed (closed : Unit → Bool) :
    (fun n : ℕ => if n = 0 then of ℚ closed strut.toSupport else 0) ∉ Completed ℚ closed := by
  intro h
  have h0 : of ℚ closed strut.toSupport ∈ degreePart ℚ closed 0 := h 0
  have h1 := eq_zero_of_mem_degreePart (degreeProj ℚ closed 1) (fun D hD => by
    rw [degreeProj_of, if_neg (by omega)]) h0
  rw [degreeProj_of, if_pos (degree_values Unit 0).1] at h1
  exact of_strut_ne_zero closed h1

/-- A sequence that repeats the chord in every degree is not in the completed space: its terms
must be homogeneous of the degree of their place. -/
theorem const_strut_notMem_completed (closed : Unit → Bool) :
    (fun _ : ℕ => of ℚ closed strut.toSupport) ∉ Completed ℚ closed :=
  fun h => of_strut_notMem_degreePart_two closed (h 2)

/-- An element of the completed space is the sequence of its homogeneous terms, not of its partial
sums: the partial sums `0, c, c, c, …` of the chord `c`, of degree one, are not in it. -/
theorem partialSums_strut_notMem_completed (closed : Unit → Bool) :
    (fun n : ℕ => if n = 0 then 0 else of ℚ closed strut.toSupport) ∉ Completed ℚ closed :=
  fun h => of_strut_notMem_degreePart_two closed (h 2)

/-- The completed space is the inverse limit of the quotients of `A(X)` by the spans of the
diagrams of degree greater than `N`: a family `c₀, c₁, c₂, …` of elements of `A(X)` in which
`c_{N+1}` agrees with `c_N` modulo the diagrams of degree greater than `N` comes from exactly one
element `a` of the completed space, in the sense that the sum `a₀ + ⋯ + a_N` of its terms agrees
with `c_N` modulo the diagrams of degree greater than `N`, for every `N`. -/
theorem existsUnique_mem_completed_of_compatible (c : ℕ → SupportSpace k closed)
    (hc : ∀ N, c (N + 1) - c N ∈ ⨆ n > N, degreePart k closed n) :
    ∃! a : ℕ → SupportSpace k closed, a ∈ Completed k closed ∧
      ∀ N, ∑ n ∈ Finset.range (N + 1), a n - c N ∈ ⨆ n > N, degreePart k closed n := by
  classical
  -- the projection to degree `n` on the part of degree `m`
  have h1 : ∀ (m n : ℕ) (x : SupportSpace k closed), x ∈ degreePart k closed m →
      degreeProj k closed n x = if m = n then x else 0 := by
    intro m n x hx
    split_ifs with h
    · subst h
      have := eq_zero_of_mem_degreePart (degreeProj k closed m - LinearMap.id)
        (fun D hD => by
          rw [LinearMap.sub_apply, degreeProj_of, if_pos hD, LinearMap.id_apply, sub_self]) hx
      rwa [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
    · exact eq_zero_of_mem_degreePart (degreeProj k closed n)
        (fun D hD => by rw [degreeProj_of, if_neg (hD ▸ h)]) hx
  -- it vanishes on the diagrams of degree greater than `N ≥ m`
  have h2 : ∀ (N m : ℕ), m ≤ N → ∀ x ∈ ⨆ n > N, degreePart k closed n,
      degreeProj k closed m x = 0 := by
    intro N m hm x hx
    have hle : ⨆ n > N, degreePart k closed n ≤ LinearMap.ker (degreeProj k closed m) :=
      iSup_le fun n => iSup_le fun hn y hy => by
        rw [LinearMap.mem_ker, h1 n m y hy, if_neg (by omega)]
    exact hle hx
  -- its values are homogeneous
  have h5 : ∀ (n : ℕ) (x : SupportSpace k closed),
      degreeProj k closed n x ∈ degreePart k closed n := by
    intro n x
    induction x using induction_on with
    | h0 => rw [map_zero]; exact Submodule.zero_mem _
    | hof D =>
      rw [degreeProj_of]
      split_ifs with h
      · exact h ▸ of_mem_degreePart D
      · exact Submodule.zero_mem _
    | hadd a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | hsmul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  -- an element agrees with the sum of its parts of degree at most `N` modulo the higher degrees
  have h3 : ∀ (N : ℕ) (x : SupportSpace k closed),
      ∑ n ∈ Finset.range (N + 1), degreeProj k closed n x - x
        ∈ ⨆ n > N, degreePart k closed n := by
    intro N x
    induction x using induction_on with
    | h0 => simp
    | hof D =>
      simp only [degreeProj_of]
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rw [sub_self]; exact Submodule.zero_mem _
      · rw [zero_sub]
        refine Submodule.neg_mem _ (Submodule.mem_iSup_of_mem D.degree
          (Submodule.mem_iSup_of_mem ?_ (of_mem_degreePart D)))
        rw [Finset.mem_range] at h
        omega
    | hadd a b ha hb =>
      have : ∑ n ∈ Finset.range (N + 1), degreeProj k closed n (a + b) - (a + b)
          = (∑ n ∈ Finset.range (N + 1), degreeProj k closed n a - a)
            + (∑ n ∈ Finset.range (N + 1), degreeProj k closed n b - b) := by
        simp only [map_add, Finset.sum_add_distrib]; abel
      rw [this]; exact Submodule.add_mem _ ha hb
    | hsmul r a ha =>
      have : ∑ n ∈ Finset.range (N + 1), degreeProj k closed n (r • a) - r • a
          = r • (∑ n ∈ Finset.range (N + 1), degreeProj k closed n a - a) := by
        simp only [map_smul, ← Finset.smul_sum, smul_sub]
      rw [this]; exact Submodule.smul_mem _ r ha
  have hmono : ∀ {n N : ℕ}, n ≤ N →
      ⨆ j > N, degreePart k closed j ≤ ⨆ j > n, degreePart k closed j := fun {n N} h =>
    iSup_le fun j => iSup_le fun hj => le_iSup₂_of_le j (lt_of_le_of_lt h hj) le_rfl
  -- later members of the family agree with `c n` modulo the degrees greater than `n`
  have h4 : ∀ (n d : ℕ), c (n + d) - c n ∈ ⨆ j > n, degreePart k closed j := by
    intro n d
    induction d with
    | zero => rw [add_zero, sub_self]; exact Submodule.zero_mem _
    | succ d ih =>
      have : c (n + (d + 1)) - c n = (c (n + d + 1) - c (n + d)) + (c (n + d) - c n) := by
        rw [← add_assoc]; abel
      rw [this]
      exact Submodule.add_mem _ (hmono (Nat.le_add_right n d) (hc (n + d))) ih
  refine ⟨fun n => degreeProj k closed n (c n), ⟨fun n => h5 n (c n), fun N => ?_⟩, ?_⟩
  · have : ∑ n ∈ Finset.range (N + 1), degreeProj k closed n (c n)
        = ∑ n ∈ Finset.range (N + 1), degreeProj k closed n (c N) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      have := h2 n n le_rfl _ (h4 n d)
      rw [map_sub, sub_eq_zero] at this
      exact this.symm
    rw [this]
    exact h3 N (c N)
  · rintro a' ⟨ha', hs'⟩
    funext m
    have := h2 m m le_rfl _ (hs' m)
    rw [map_sub, map_sum, sub_eq_zero] at this
    rw [← this, Finset.sum_congr rfl fun n _ => h1 n m (a' n) (ha' n),
      Finset.sum_ite_eq' (Finset.range (m + 1)) m a', if_pos (Finset.self_mem_range_succ m)]

/-- Conversely the sums `a₀ + ⋯ + a_N` of the terms of an element of the completed space form
such a family. -/
theorem sum_range_sub_mem_of_mem_completed {a : ℕ → SupportSpace k closed}
    (ha : a ∈ Completed k closed) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 2), a n - ∑ n ∈ Finset.range (N + 1), a n
      ∈ ⨆ n > N, degreePart k closed n := by
  rw [Finset.sum_range_succ, add_sub_cancel_left]
  exact Submodule.mem_iSup_of_mem (N + 1) (Submodule.mem_iSup_of_mem (Nat.lt_succ_self N) (ha _))

/-- `A(X)` lies in its completion as the finite sums: the linear map that sends a chord diagram
of degree `d` to the sequence with this diagram at the index `d` and zero elsewhere is injective,
and its values are the elements of the completed space with finitely many terms other than
zero. -/
theorem exists_linearMap_completed_injective :
    ∃ ι : SupportSpace k closed →ₗ[k] (ℕ → SupportSpace k closed),
      (∀ (D : ListedDiagram X) (n : ℕ),
        ι (of k closed D) n = if D.degree = n then of k closed D else 0) ∧
      Function.Injective ι ∧
      ∀ a, a ∈ LinearMap.range ι ↔ a ∈ Completed k closed ∧ {n | a n ≠ 0}.Finite := by
  classical
  have h1 : ∀ (m n : ℕ) (x : SupportSpace k closed), x ∈ degreePart k closed m →
      degreeProj k closed n x = if m = n then x else 0 := by
    intro m n x hx
    split_ifs with h
    · subst h
      have := eq_zero_of_mem_degreePart (degreeProj k closed m - LinearMap.id)
        (fun D hD => by
          rw [LinearMap.sub_apply, degreeProj_of, if_pos hD, LinearMap.id_apply, sub_self]) hx
      rwa [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
    · exact eq_zero_of_mem_degreePart (degreeProj k closed n)
        (fun D hD => by rw [degreeProj_of, if_neg (hD ▸ h)]) hx
  have h5 : ∀ (n : ℕ) (x : SupportSpace k closed),
      degreeProj k closed n x ∈ degreePart k closed n := by
    intro n x
    induction x using induction_on with
    | h0 => rw [map_zero]; exact Submodule.zero_mem _
    | hof D =>
      rw [degreeProj_of]
      split_ifs with h
      · exact h ▸ of_mem_degreePart D
      · exact Submodule.zero_mem _
    | hadd a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | hsmul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  -- an element is the sum of its parts of degree at most `N`, for `N` large
  have h6 : ∀ x : SupportSpace k closed, ∃ N, ∀ M, N ≤ M →
      ∑ n ∈ Finset.range (M + 1), degreeProj k closed n x = x := by
    intro x
    induction x using induction_on with
    | h0 => exact ⟨0, fun M _ => by simp⟩
    | hof D =>
      refine ⟨D.degree, fun M hM => ?_⟩
      simp only [degreeProj_of]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
    | hadd a b ha hb =>
      obtain ⟨Na, ha⟩ := ha
      obtain ⟨Nb, hb⟩ := hb
      refine ⟨max Na Nb, fun M hM => ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      rw [ha M (le_trans (le_max_left _ _) hM), hb M (le_trans (le_max_right _ _) hM)]
    | hsmul r a ha =>
      obtain ⟨N, ha⟩ := ha
      refine ⟨N, fun M hM => ?_⟩
      simp only [map_smul, ← Finset.smul_sum]
      rw [ha M hM]
  refine ⟨LinearMap.pi fun n => degreeProj k closed n, fun D n => degreeProj_of n D, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨Nx, hx⟩ := h6 x
    obtain ⟨Ny, hy⟩ := h6 y
    rw [← hx (max Nx Ny) (le_max_left _ _), ← hy (max Nx Ny) (le_max_right _ _)]
    exact Finset.sum_congr rfl fun n _ => congrFun hxy n
  · intro a
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨fun n => h5 n x, ?_⟩
      obtain ⟨N, hN⟩ := h6 x
      refine (Finset.range (N + 1)).finite_toSet.subset fun n hn => ?_
      by_contra hn'
      refine hn ?_
      change degreeProj k closed n x = 0
      rw [← hN N le_rfl, map_sum]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [h1 m n _ (h5 m x), if_neg]
      rintro rfl
      exact hn' hm
    · rintro ⟨ha, hfin⟩
      refine ⟨∑ n ∈ hfin.toFinset, a n, funext fun n => ?_⟩
      change degreeProj k closed n (∑ m ∈ hfin.toFinset, a m) = a n
      rw [map_sum, Finset.sum_congr rfl fun m _ => h1 m n (a m) (ha m),
        Finset.sum_ite_eq' hfin.toFinset n a]
      split_ifs with h
      · rfl
      · by_contra h'
        exact h (hfin.mem_toFinset.mpr (Ne.symm h'))

end SupportSpaceTest

end Jacobi
