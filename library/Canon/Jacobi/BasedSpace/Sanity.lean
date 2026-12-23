import Canon.Jacobi.BasedSpace
import Canon.Lemmas.Jacobi.BasedClosure
import Canon.Lemmas.Jacobi.BasedSpace
import Canon.Lemmas.Jacobi.BasedTripod
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.SupportSO3Weight
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.Rat

/-!
# Tests for the space of Jacobi diagrams based on a skeleton and a set of asterisks

A function on the diagrams based on `X ∪ Y` that respects the identification of diagrams and the
relations AS, IHX and STU extends to exactly one linear map, and the space is the direct sum of
its parts of given degree. The labels are kept: diagrams without trivalent vertices that have
different numbers of univalent vertices at a label differ. The univalent vertices with one label
are not ordered, and no STU relation holds at them: the tripod whose legs carry three different
labels is not zero and is the opposite of its mirror image, while a tripod with two legs of one
label vanishes. A graph without univalent vertices is allowed: the theta graph is not zero, and
at its edges IHX does not hold with the other sign. With
no labels the space is the space of chord diagrams with support the skeleton, which embeds for
any set of labels, and the diagrams with a univalent vertex in every component map to it.
Closing intervals of the skeleton to circles gives a linear map that sends a diagram to itself and
is onto. With no labels it is an isomorphism when the rest of the skeleton is closed; it is not
one to one from two intervals to an interval and a circle, since the order of the univalent
vertices along an interval matters and only their cyclic order along a circle does; two
crossing chords on one circle still differ from two chords side by side. The
completed space holds a sum with a non-zero term in every degree, and the term of index `n` of
its elements has degree `n`.
-/

namespace Jacobi

namespace BasedSpaceTest

open BasedSpace ListedDiagram SmallDiagram

variable {k : Type*} [CommRing k] {X : Type} {closed : X → Bool} {Y : Type}

/-! ### The relations -/

/-- The universal property of `A^f(X ∪ Y)`: a function on the diagrams based on `X ∪ Y` that
takes equal values on identified diagrams and respects AS, IHX and STU on the skeleton extends
to exactly one linear map. -/
theorem existsUnique_linearMap {M : Type*} [AddCommGroup M] [Module k M]
    (f : ListedDiagram (X ⊕ Y) → M)
    (hiso : ∀ D E, ListedDiagram.BasedIso closed D E → f E = f D)
    (has : ∀ (D : ListedDiagram (X ⊕ Y)) (v : D.V) (i j : Fin 3), i ≠ j →
      f (D.swapSlots v i j) = - f D)
    (hihx : ∀ (D : ListedDiagram (X ⊕ Y)) (v w : D.V), v ≠ w →
      D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) → f D = f (D.ihxH v w) - f (D.ihxX v w))
    (hstu : ∀ (D : ListedDiagram (X ⊕ Y)) (x : X) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q),
      D.legs (Sum.inl x) = l₁ ++ p :: q :: l₂ →
      f (D.fuse p q hpq) = f D - f (D.permLegs (Equiv.swap p q))) :
    ∃! φ : BasedSpace k closed Y →ₗ[k] M, ∀ D, φ (of k closed Y D) = f D :=
  ⟨lift k closed Y f hiso has hihx hstu, fun D => lift_of f hiso has hihx hstu D,
    fun φ hφ => hom_ext fun D => by rw [hφ, lift_of]⟩

/-- The classes of the diagrams span `A^f(X ∪ Y)`. -/
theorem span_range_of_eq_top : Submodule.span k (Set.range (of k closed Y)) = ⊤ :=
  span_range_of

/-- AS: reversing the cyclic order at a trivalent vertex changes the sign. -/
theorem of_swapSlots_eq_neg (D : ListedDiagram (X ⊕ Y)) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    of k closed Y (D.swapSlots v i j) = - of k closed Y D :=
  of_swapSlots D v hij

/-- IHX, in the form `I = H - X`. -/
theorem of_eq_ihxH_sub_ihxX (D : ListedDiagram (X ⊕ Y)) {v w : D.V} (hvw : v ≠ w)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    of k closed Y D = of k closed Y (D.ihxH v w) - of k closed Y (D.ihxX v w) :=
  of_ihx D hvw hD

/-- STU, in the form `S = T - U`, at two univalent vertices that follow each other on a
component of the skeleton. -/
theorem of_fuse_eq_sub (D : ListedDiagram (X ⊕ Y)) {x : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs (Sum.inl x) = l₁ ++ p :: q :: l₂) :
    of k closed Y (D.fuse p q hpq)
      = of k closed Y D - of k closed Y (D.permLegs (Equiv.swap p q)) :=
  of_stu D hpq hl

/-- Identified diagrams have the same class; in particular the univalent vertices with one label
may be listed in any order, and those on a circle starting from any point. -/
theorem of_withLegs_eq (D : ListedDiagram (X ⊕ Y)) (legs : X ⊕ Y → List D.L)
    (h : ∀ s, (legs s).Perm (D.legs s))
    (h' : ∀ x, if closed x then (legs (Sum.inl x)).IsRotated (D.legs (Sum.inl x))
      else legs (Sum.inl x) = D.legs (Sum.inl x)) :
    of k closed Y (D.withLegs legs h) = of k closed Y D :=
  of_iso (basedIso_withLegs D legs h h')

/-! ### Values -/

/-- A diagram without trivalent vertices is not zero. -/
theorem of_ne_zero_of_vertexFree (closed : X → Bool) (Y : Type) (D : ListedDiagram (X ⊕ Y))
    (h : IsEmpty D.V) : of ℚ closed Y D ≠ 0 :=
  of_ne_zero_of_isEmpty D h

/-- The places of the univalent vertices are kept, labels as well as components of the
skeleton: two diagrams, the first without trivalent vertices, with different numbers of
univalent vertices at one place have different classes. -/
theorem of_ne_of_length_ne :
    ∀ {X : Type} (closed : X → Bool) (Y : Type) (D E : ListedDiagram (X ⊕ Y)), IsEmpty D.V →
      ∀ s, (D.legs s).length ≠ (E.legs s).length → of ℚ closed Y D ≠ of ℚ closed Y E := by
  intro X closed Y D E hD s hs h
  have h1 := congrArg (lengthIndicator ℚ closed Y s (D.legs s).length) h
  rw [lengthIndicator_of, lengthIndicator_of, if_pos ⟨hD, rfl⟩,
    if_neg fun hE => hs hE.2.symm] at h1
  exact one_ne_zero h1

/-- The strut whose two ends carry one label differs from the strut whose ends carry the other
label, and from the strut with one end of each label. -/
theorem of_strutAt_ne :
    of ℚ Empty.elim Bool (strutAt (Sum.inr true) (Sum.inr true))
        ≠ of ℚ Empty.elim Bool (strutAt (Sum.inr false) (Sum.inr false)) ∧
      of ℚ Empty.elim Bool (strutAt (Sum.inr true) (Sum.inr true))
        ≠ of ℚ Empty.elim Bool (strutAt (Sum.inr true) (Sum.inr false)) :=
  ⟨of_ne_of_length_ne Empty.elim Bool _ _ (inferInstanceAs (IsEmpty Empty)) (Sum.inr true)
      (by decide),
    of_ne_of_length_ne Empty.elim Bool _ _ (inferInstanceAs (IsEmpty Empty)) (Sum.inr true)
      (by decide)⟩

/-- A graph without univalent vertices is a diagram based on `X ∪ Y`, and the theta graph is not
zero, whatever the skeleton and the labels. -/
theorem of_theta_ne_zero (closed : X → Bool) (Y : Type) :
    of ℚ closed Y ((ofClosed X Diagram.theta).based Y) ≠ 0 := by
  intro h
  have h1 := congrArg (toSupport ℚ closed Y) h
  rw [toSupport_of _ fun _ => rfl, map_zero] at h1
  have h2 := congrArg (SupportSpace.toClosed (k := ℚ) (closed := closed)) h1
  rw [map_zero] at h2
  exact cls_theta_ne_zero ℚ ((SupportSpace.toClosed_of_ofClosed Diagram.theta).symm.trans h2)

/-- The sign of IHX. At the edge of the theta graph in the slots `0` of its two vertices, the
diagram `H` has a loop at each vertex and the diagram `X` is the theta graph with the cyclic order
reversed at one vertex, so that IHX reads `θ = 0 + θ`; the relation with the other sign,
`I = H + X`, fails there. -/
theorem of_theta_ne_ihxH_add_ihxX (closed : X → Bool) (Y : Type) :
    of ℚ closed Y ((ofClosed X Diagram.theta).based Y)
      ≠ of ℚ closed Y (((ofClosed X Diagram.theta).based Y).ihxH (0 : Fin 2) (1 : Fin 2))
        + of ℚ closed Y (((ofClosed X Diagram.theta).based Y).ihxX (0 : Fin 2) (1 : Fin 2)) := by
  intro h
  have key : ∀ (D : ListedDiagram (X ⊕ Y)) (g : Equiv.Perm (HalfEdge D.V D.L)),
      D.graph.conj g = D.graph → D.conj g = D := by
    intro D g hD
    cases D
    change Diagram.conj g _ = _ at hD
    unfold ListedDiagram.conj
    congr 1
  have hg : ((ofClosed X Diagram.theta).based Y).conj
      (Equiv.swap (Sum.inl ((0 : Fin 2), 2)) (Sum.inl ((1 : Fin 2), 1)))
      = (ofClosed X Diagram.theta).based Y :=
    key _ _ (Diagram.ext fun a => by
      rcases a with ⟨v, i⟩ | l
      · fin_cases v <;> fin_cases i <;> rfl
      · exact l.elim)
  have hX := of_ihxX (k := ℚ) (closed := closed) ((ofClosed X Diagram.theta).based Y)
    (0 : Fin 2) (1 : Fin 2)
  rw [hg] at hX
  have hI := of_ihx (k := ℚ) (closed := closed) ((ofClosed X Diagram.theta).based Y)
    (show (0 : Fin 2) ≠ 1 by decide) rfl
  have h1 := add_left_cancel ((h.symm.trans hI).trans (sub_eq_add_neg _ _))
  have h2 : (2 : ℚ) • of ℚ closed Y
      (((ofClosed X Diagram.theta).based Y).ihxX (0 : Fin 2) (1 : Fin 2)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel _
  have h3 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [hX, neg_eq_zero] at h3
  exact of_theta_ne_zero closed Y h3

/-- Some diagram with trivalent vertices and without univalent vertices is not zero. -/
theorem exists_closed_ne_zero :
    ∀ {X : Type} (closed : X → Bool) (Y : Type), ∃ D : ListedDiagram (X ⊕ Y),
      IsEmpty D.L ∧ Nonempty D.V ∧ of ℚ closed Y D ≠ 0 :=
  fun closed Y => ⟨(ofClosed _ Diagram.theta).based Y, inferInstanceAs (IsEmpty Empty),
    ⟨(0 : Fin 2)⟩, of_theta_ne_zero closed Y⟩

/-- The tripod whose legs carry the three labels `0, 1, 2`, in this cyclic order at the vertex,
is not zero: AS and IHX do not kill it, and no STU relation holds at the labels. -/
theorem of_tripod_ne_zero :
    ∀ {X : Type} (closed : X → Bool) (D : ListedDiagram (X ⊕ Fin 3)) (v : D.V)
      (l : Fin 3 → D.L), (∀ u : D.V, u = v) →
      (∀ i, D.graph.pair (Sum.inl (v, i)) = Sum.inr (l i)) →
      (∀ i, l i ∈ D.legs (Sum.inr i)) → of ℚ closed (Fin 3) D ≠ 0 := by
  intro X closed D v l hv hp hl h
  have h1 := congrArg (tripodForm ℚ closed) h
  rw [tripodForm_of, D.tripodSign_of_pair v l id hv hp hl, map_zero] at h1
  norm_num [cyclicSign] at h1

/-- The tripod with the labels `0, 1, 2` in this cyclic order at its vertex and the tripod with
the opposite cyclic order have different classes. -/
theorem of_tripod_ne_mirror :
    ∀ {X : Type} (closed : X → Bool) (D E : ListedDiagram (X ⊕ Fin 3)) (v : D.V) (w : E.V)
      (l : Fin 3 → D.L) (m : Fin 3 → E.L), (∀ u : D.V, u = v) → (∀ u : E.V, u = w) →
      (∀ i, D.graph.pair (Sum.inl (v, i)) = Sum.inr (l i)) →
      (∀ i, E.graph.pair (Sum.inl (w, i)) = Sum.inr (m i)) →
      (∀ i, l i ∈ D.legs (Sum.inr i)) → (∀ i, m i ∈ E.legs (Sum.inr (![0, 2, 1] i))) →
      of ℚ closed (Fin 3) D ≠ of ℚ closed (Fin 3) E := by
  intro X closed D E v w l m hv hw hp hq hl hm h
  have h1 := congrArg (tripodForm ℚ closed) h
  rw [tripodForm_of, tripodForm_of, D.tripodSign_of_pair v l id hv hp hl,
    E.tripodSign_of_pair w m ![0, 2, 1] hw hq hm] at h1
  have h2 : cyclicSign (some (![0, 2, 1] 0)) (some (![0, 2, 1] 1)) (some (![0, 2, 1] 2)) = -1 :=
    rfl
  rw [h2] at h1
  norm_num [cyclicSign] at h1

/-- The tripod with the three labels exists and is not zero, and its mirror image, with the
labels `0, 2, 1` at the slots `0, 1, 2`, is its opposite. -/
theorem of_tripodAt :
    of ℚ Empty.elim (Fin 3) (tripodAt fun i => Sum.inr i) ≠ 0 ∧
      of ℚ Empty.elim (Fin 3) (tripodAt fun i => Sum.inr (![0, 2, 1] i))
        = - of ℚ Empty.elim (Fin 3) (tripodAt fun i => Sum.inr i) := by
  refine ⟨of_tripod_ne_zero Empty.elim _ () id (fun _ => rfl) (fun _ => rfl)
    fun i => (mem_ofSites_legs _ _ i _).2 rfl, ?_⟩
  rw [← of_swapSlots (k := ℚ) (closed := Empty.elim)
    (tripodAt fun i : Fin 3 => (Sum.inr i : Empty ⊕ Fin 3)) () (i := 1) (j := 2) (by decide)]
  refine of_iso ⟨Equiv.refl _, Equiv.swap (1 : Fin 3) (2 : Fin 3), ?_, fun x => x.elim,
    fun y => ?_⟩
  · refine Diagram.ext fun a => ?_
    rcases a with ⟨v, i⟩ | l
    · fin_cases i <;> rfl
    · fin_cases l <;> rfl
  · fin_cases y <;> decide

/-- Two struts with ends of three labels: the strut `0 — 2` joins the labels `0` and `2`, the
strut `1 — 3` joins the labels `0` and `1`; the two ends with the label `0` are listed in the
order `0`, `1`. -/
def labelledStruts : ListedDiagram (Empty ⊕ Fin 3) :=
  ofSites crossedChords.graph ![Sum.inr 0, Sum.inr 0, Sum.inr 2, Sum.inr 1]

/-- The two ends with the label `0` of the two struts merged: a tripod whose edges in the slots
`0, 1, 2` end at univalent vertices with the labels `0, 1, 2`. -/
def labelledTripod : ListedDiagram (Empty ⊕ Fin 3) :=
  labelledStruts.fuse (0 : Fin 4) (1 : Fin 4) (show (0 : Fin 4) ≠ 1 by decide)

theorem labelledTripod_tripodSign : labelledTripod.tripodSign = 1 :=
  ListedDiagram.tripodSign_of_pair labelledTripod none
    (![⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩] : Fin 3 → {l : Fin 4 // l ≠ 1}) id
    (fun u => by rcases u with _ | u; rfl; exact u.elim)
    (fun i => by fin_cases i <;> rfl)
    (fun i => by
      fin_cases i
      · exact List.mem_filterMap.2 ⟨(0 : Fin 4), (mem_ofSites_legs _ _ _ _).2 rfl, rfl⟩
      · exact List.mem_filterMap.2 ⟨(3 : Fin 4), (mem_ofSites_legs _ _ _ _).2 rfl, rfl⟩
      · exact List.mem_filterMap.2 ⟨(2 : Fin 4), (mem_ofSites_legs _ _ _ _).2 rfl, rfl⟩)

/-- STU is not imposed at the labels: for two univalent vertices that follow each other in the
list of a label, the diagram in which they are merged need not be the difference of the diagram
and the diagram in which they are exchanged. Here the merged diagram is the tripod with three
different labels, and the other two diagrams are identified. -/
theorem exists_label_stu_fails :
    ∃ (D : ListedDiagram (Empty ⊕ Fin 3)) (y : Fin 3) (l₁ l₂ : List D.L) (p q : D.L)
      (hpq : p ≠ q), D.legs (Sum.inr y) = l₁ ++ p :: q :: l₂ ∧
      of ℚ Empty.elim (Fin 3) (D.fuse p q hpq) ≠ of ℚ Empty.elim (Fin 3) D
        - of ℚ Empty.elim (Fin 3) (D.permLegs (Equiv.swap p q)) := by
  have hT : labelledStruts.tripodSign = 0 :=
    labelledStruts.tripodSign_eq_zero (by show Fintype.card Empty ≠ 1; simp)
  have hU : (labelledStruts.permLegs (Equiv.swap (0 : Fin 4) (1 : Fin 4))).tripodSign = 0 :=
    ListedDiagram.tripodSign_eq_zero _ (by show Fintype.card Empty ≠ 1; simp)
  refine ⟨labelledStruts, 0, ([] : List (Fin 4)), ([] : List (Fin 4)), (0 : Fin 4), (1 : Fin 4),
    show (0 : Fin 4) ≠ 1 by decide,
    show labelledStruts.legs (Sum.inr 0)
      = ([] : List (Fin 4)) ++ (0 : Fin 4) :: (1 : Fin 4) :: ([] : List (Fin 4)) from rfl,
    fun h => ?_⟩
  have h1 := congrArg (tripodForm ℚ Empty.elim) h
  rw [map_sub, tripodForm_of, tripodForm_of, tripodForm_of, hT, hU] at h1
  have h2 := labelledTripod_tripodSign
  rw [labelledTripod] at h2
  rw [h2] at h1
  norm_num at h1

/-! ### The comparison with the chord diagrams with support the skeleton -/

/-- The chord diagrams with support the skeleton are the diagrams based on `X ∪ Y` without
labelled univalent vertices: their space embeds in `A^f(X ∪ Y)`. -/
theorem exists_injective_linearMap_supportSpace (k : Type*) [CommRing k] {X : Type}
    (closed : X → Bool) (Y : Type) :
    ∃ φ : SupportSpace k closed →ₗ[k] BasedSpace k closed Y, Function.Injective φ ∧
      ∀ D : ListedDiagram X, φ (SupportSpace.of k closed D) = of k closed Y (D.based Y) :=
  ⟨ofSupport k closed Y, ofSupport_injective, ofSupport_of⟩

/-- With no labels, `A^f(X ∪ ∅)` is the space of chord diagrams with support `X`. -/
theorem exists_linearEquiv_supportSpace (k : Type*) [CommRing k] {X : Type} (closed : X → Bool) :
    ∃ e : SupportSpace k closed ≃ₗ[k] BasedSpace k closed Empty,
      ∀ D : ListedDiagram X, e (SupportSpace.of k closed D) = of k closed Empty (D.based Empty) :=
  ⟨equivSupport k closed Empty, ofSupport_of⟩

/-- The Jacobi diagrams in which every component has a univalent vertex, with univalent vertices
on the skeleton and at plain labels, satisfy in `A^f(X ∪ Y)` the relations of the space that
they span: a diagram is sent to itself. -/
theorem exists_linearMap_tangleSpace (k : Type*) [CommRing k] {X : Type} (closed : X → Bool)
    (Y : Type) :
    ∃ φ : TangleSpace k (Sum.elim (skeletonKinds closed) fun _ : Y => SiteKind.asterisk) →ₗ[k]
        BasedSpace k closed Y,
      ∀ D : TangleDiagram (X ⊕ Y),
        φ (TangleSpace.of k (Sum.elim (skeletonKinds closed) fun _ : Y => SiteKind.asterisk) D)
          = of k closed Y D.toSupport :=
  ⟨ofTangle k closed Y, ofTangle_of⟩

/-! ### Closing intervals of the skeleton -/

/-- The natural map given by attaching the two endpoints of intervals of the skeleton: when some
intervals are closed to circles, a diagram based on the old skeleton is a diagram based on the
new one, and this gives a linear map between the spaces, which is onto. -/
theorem exists_surjective_linearMap_closing (k : Type*) [CommRing k] {X : Type}
    (closed closed' : X → Bool) (Y : Type) (h : ∀ x, closed x = true → closed' x = true) :
    ∃ φ : BasedSpace k closed Y →ₗ[k] BasedSpace k closed' Y, Function.Surjective φ ∧
      ∀ D : ListedDiagram (X ⊕ Y), φ (of k closed Y D) = of k closed' Y D :=
  ⟨closing k closed closed' Y h, closing_surjective h, closing_of h⟩

/-- If the rest of the skeleton is closed and there are no labels, the natural map is an
isomorphism: where `2` is invertible, closing an interval whose complement in the skeleton
consists of circles is a linear equivalence that sends a diagram to itself. With an empty
complement this is the isomorphism between the spaces of the interval and of the circle. -/
theorem exists_linearEquiv_closing (k : Type*) [CommRing k] [Invertible (2 : k)] {X : Type}
    [DecidableEq X] (closed : X → Bool) (s : X) (hs : ∀ t, t ≠ s → closed t = true) :
    ∃ e : BasedSpace k closed Empty ≃ₗ[k] BasedSpace k (fun _ : X => true) Empty,
      ∀ D : ListedDiagram (X ⊕ Empty), e (of k closed Empty D) = of k (fun _ => true) Empty D :=
  ⟨closingEquiv k closed Empty s hs, closingEquiv_of s hs⟩

/-- On an interval the order of the univalent vertices matters: between two intervals, two
crossing chords and two parallel chords are different elements. -/
theorem of_twoChordsBetween_ne (Y : Type) :
    of ℚ (fun _ : Bool => false) Y ((twoChordsBetween true).based Y)
      ≠ of ℚ (fun _ : Bool => false) Y ((twoChordsBetween false).based Y) := by
  intro h
  have h1 := congrArg (toSupport ℚ (fun _ : Bool => false) Y) h
  rw [toSupport_of _ fun _ => rfl, toSupport_of _ fun _ => rfl] at h1
  exact SupportSpace.of_twoChordsBetween_ne ℚ h1

/-- On a circle only the cyclic order of the univalent vertices matters: once the second of the
two intervals is closed, the two crossing chords and the two parallel chords are identified. -/
theorem of_twoChordsBetween_eq (Y : Type) :
    of ℚ (fun b : Bool => b) Y ((twoChordsBetween true).based Y)
      = of ℚ (fun b : Bool => b) Y ((twoChordsBetween false).based Y) := by
  have hiso : ListedDiagram.BasedIso (fun b : Bool => b) ((twoChordsBetween false).based Y)
      ((twoChordsBetween true).based Y) := by
    refine ⟨Equiv.refl _, Equiv.refl _, ?_, fun x => ?_, fun y => List.Perm.refl _⟩
    · refine Diagram.ext fun a => ?_
      rcases a with ⟨v, i⟩ | l
      · exact v.elim
      · rfl
    · cases x
      · exact (if_neg (show ¬ false = true by decide)).mpr rfl
      · exact (if_pos (show true = true from rfl)).mpr ⟨1, rfl⟩
  exact of_iso hiso

/-- On a circle the cyclic order of the univalent vertices still matters: on one component, an
interval or a circle, two crossing chords and two chords side by side are different elements. -/
theorem of_crossedChords_ne_parallelChords (closed : Unit → Bool) (Y : Type) :
    of ℚ closed Y (crossedChords.toSupport.based Y)
      ≠ of ℚ closed Y (parallelChords.toSupport.based Y) := by
  intro h
  have h1 := congrArg (toSupport ℚ closed Y) h
  rw [toSupport_of _ fun _ => rfl, toSupport_of _ fun _ => rfl] at h1
  exact SupportSpace.of_crossedChords_ne_of_parallelChords ℚ closed h1

/-- The space of two intervals is not the space of an interval and a circle: a linear map from
the first to the second that sends every diagram to itself, as the map that closes the second
interval does, identifies two different elements. -/
theorem not_injective_of_closing (Y : Type)
    (φ : BasedSpace ℚ (fun _ : Bool => false) Y →ₗ[ℚ] BasedSpace ℚ (fun b : Bool => b) Y)
    (hφ : ∀ D, φ (of ℚ _ Y D) = of ℚ _ Y D) : ¬ Function.Injective φ := fun h =>
  of_twoChordsBetween_ne Y (h (by rw [hφ, hφ, of_twoChordsBetween_eq]))

/-! ### The grading -/

/-- The class of a diagram lies in the part of its degree. -/
theorem of_mem_degreePart_degree (D : ListedDiagram (X ⊕ Y)) :
    of k closed Y D ∈ degreePart k closed Y D.degree :=
  of_mem_degreePart D

/-- `A^f(X ∪ Y)` is the direct sum of its parts of degree `n`. -/
theorem isInternal_degreePart : DirectSum.IsInternal (degreePart k closed Y) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_degreePart
    iSup_degreePart

/-- A strut has degree one and a tripod degree two, wherever their univalent vertices are. -/
theorem degree_values (s t : X ⊕ Bool) (c : Fin 3 → X ⊕ Fin 3) [DecidableEq X] :
    (strutAt s t).degree = 1 ∧ (tripodAt c).degree = 2 :=
  ⟨strutAt_degree s t, tripodAt_degree c⟩

/-- A diagram without trivalent vertices lies in the part of its degree only. -/
theorem of_notMem_degreePart_of_vertexFree :
    ∀ {X : Type} (closed : X → Bool) (Y : Type) (D : ListedDiagram (X ⊕ Y)), IsEmpty D.V →
      ∀ n, n ≠ D.degree → of ℚ closed Y D ∉ degreePart ℚ closed Y n := by
  intro X closed Y D hD n hn h
  have h1 := degreeProj_of_mem_ne (k := ℚ) (closed := closed) (Y := Y) (n := D.degree) hn h
  rw [degreeProj_of, if_pos rfl] at h1
  exact of_ne_zero_of_isEmpty D hD h1

/-! ### The completed space -/

/-- The term of index `n` of an element of the completed space has degree `n`: it is never a
diagram without trivalent vertices of another degree. -/
theorem completed_apply_ne_of_vertexFree :
    ∀ {X : Type} (closed : X → Bool) (Y : Type) (D : ListedDiagram (X ⊕ Y)), IsEmpty D.V →
      ∀ a ∈ Completed ℚ closed Y, ∀ n, n ≠ D.degree → a n ≠ of ℚ closed Y D := by
  intro X closed Y D hD a ha n hn h
  exact of_notMem_degreePart_of_vertexFree closed Y D hD n hn (h ▸ ha n)

/-- A finite sum is an element of the completed space: the class of a diagram, put at the index
of its degree. -/
theorem single_mem_completed (D : ListedDiagram (X ⊕ Y)) :
    Pi.single D.degree (of k closed Y D) ∈ Completed k closed Y := by
  intro n
  by_cases h : n = D.degree
  · subst h
    rw [Pi.single_eq_same]
    exact of_mem_degreePart D
  · rw [Pi.single_eq_of_ne h]
    exact zero_mem _

/-- The sequence that repeats a strut is not an element of the completed space. -/
theorem const_strut_notMem_completed (closed : X → Bool) (Y : Type) [DecidableEq X]
    [DecidableEq Y] (s t : X ⊕ Y) :
    (fun _ : ℕ => of ℚ closed Y (strutAt s t)) ∉ Completed ℚ closed Y := fun h =>
  completed_apply_ne_of_vertexFree closed Y (strutAt s t) (inferInstanceAs (IsEmpty Empty)) _ h 0
    (by rw [strutAt_degree]; decide) rfl

/-- The completed space holds infinite sums: the sum of the diagrams with `n` chords on one
component, `n = 0, 1, 2, …`, none of whose terms is zero. -/
theorem exists_mem_completed_forall_ne_zero (closed : Unit → Bool) (Y : Type) :
    ∃ a ∈ Completed ℚ closed Y, ∀ n, a n ≠ 0 := by
  refine ⟨fun n => of ℚ closed Y ((manyChords n).based Y), fun n => ?_, fun n => ?_⟩
  · have h := of_mem_degreePart (k := ℚ) (closed := closed) ((manyChords n).based Y)
    have hd : ((manyChords n).based Y).degree = n := by
      change (Fintype.card Empty + Fintype.card (Fin n × Bool)) / 2 = n
      simp
    rwa [hd] at h
  · exact of_ne_zero_of_isEmpty _ (inferInstanceAs (IsEmpty Empty))

/-- The completed space of chord diagrams with support the skeleton maps into the completed
space of diagrams based on `X ∪ Y`, term by term and injectively. -/
theorem exists_injective_linearMap_completed (k : Type*) [CommRing k] {X : Type}
    (closed : X → Bool) (Y : Type) :
    ∃ φ : SupportSpace k closed →ₗ[k] BasedSpace k closed Y, Function.Injective φ ∧
      ∀ a ∈ SupportSpace.Completed k closed, (fun n => φ (a n)) ∈ Completed k closed Y :=
  ⟨ofSupport k closed Y, ofSupport_injective, fun _ ha n => ofSupport_mem_degreePart (ha n)⟩

end BasedSpaceTest

end Jacobi
