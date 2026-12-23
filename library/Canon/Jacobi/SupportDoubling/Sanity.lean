import Canon.Jacobi.SupportDoubling
import Canon.Lemmas.Jacobi.SupportDoubling
import Canon.Lemmas.Jacobi.SupportChords
import Canon.Lemmas.Jacobi.OrderForm
import Canon.Lemmas.Jacobi.SupportReindex
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.Rat

/-!
# Tests for the doubling map of chord diagrams

The map `Δ_C` sends a chord diagram with `m` univalent vertices on `C` to a sum of `2 ^ m`
diagrams with the same dashed graph, one for each set of these vertices: the vertices of the set
lie on the first copy, the others on the second, in their order along `C`. Its values are
written with diagrams whose univalent vertices lie on named components: a chord with one end on
`C` is sent to the sum of two different diagrams, a chord with both ends on `C` to the chord on
the first copy, the chord on the second copy and twice the chord that joins the two copies, two
chords that start on `C` to four diagrams, in which the two starts keep their order wherever
they lie on the same copy, and a tripod with one univalent vertex on `C` to two tripods. The
order matters: with the two starts exchanged on either copy the sum is a different element of
the space, which a linear form that sees the order of chords along an interval tells apart.
The part of the image without univalent vertices on one copy is the inclusion of the support as
the other copy, the image is fixed by the exchange of the two copies, and the map is not the sum
of the two inclusions. A diagram without univalent vertices on `C` is sent to itself. The map
keeps the degree, and on the completed space it acts term by term, also on an infinite sum.
-/

namespace Jacobi

namespace SupportDoublingTest

open SupportSpace ListedDiagram

/-! ### The doubled diagrams -/

/-- Every univalent vertex on the doubled component lies on exactly one of the two copies. -/
theorem perm_legs_split {X : Type} [DecidableEq X] (D : ListedDiagram X) (c : X)
    (A : Finset D.L) :
    ((D.split c A).legs (some c) ++ (D.split c A).legs none).Perm (D.legs c) := by
  rw [D.legs_split_some_self c A, D.legs_split_none c A]
  have h := List.filter_append_perm (fun l => decide (l ∈ A)) (D.legs c)
  have e : (D.legs c).filter (fun l => decide (l ∉ A))
      = (D.legs c).filter (fun l => !decide (l ∈ A)) :=
    List.filter_congr fun l _ => by simp
  rw [e]
  exact h

/-- A component with `m` univalent vertices has `2 ^ m` sets of them. -/
theorem card_powerset_legs {X : Type} (D : ListedDiagram X) (c : X) :
    (D.legs c).toFinset.powerset.card = 2 ^ (D.legs c).length := by
  rw [Finset.card_powerset, List.toFinset_card_of_nodup (D.legs_nodup c)]

/-- Different sets of univalent vertices on the doubled component give different placements. -/
theorem eq_of_legs_split_eq {X : Type} [DecidableEq X] (D : ListedDiagram X) (c : X)
    {A B : Finset D.L} (hA : A ⊆ (D.legs c).toFinset) (hB : B ⊆ (D.legs c).toFinset)
    (h : (D.split c A).legs (some c) = (D.split c B).legs (some c)) : A = B := by
  rw [D.legs_split_some_self c A, D.legs_split_some_self c B] at h
  have key : ∀ {A B : Finset D.L}, A ⊆ (D.legs c).toFinset →
      (D.legs c).filter (· ∈ A) = (D.legs c).filter (· ∈ B) → A ⊆ B := by
    intro A B hA h a ha
    have h1 : a ∈ (D.legs c).filter (· ∈ A) :=
      List.mem_filter.mpr ⟨List.mem_toFinset.mp (hA ha), by simpa using ha⟩
    rw [h] at h1
    simpa using (List.mem_filter.mp h1).2
  exact Finset.Subset.antisymm (key hA h) (key hB h.symm)

/-! ### Diagrams with their univalent vertices on named components -/

/-- The chord diagram with one chord: its end `0` lies on the component `y`, its end `1` on the
component `z`; on a common component the end `0` comes first. -/
def chordAt {Y : Type} [DecidableEq Y] (y z : Y) : ListedDiagram Y :=
  ofOrder (L := Fin 2) SmallDiagram.strut.graph [0, 1] (by decide) (by decide) ![y, z]

/-- The chord diagram with two chords: the chord `0` goes from the component `u` to the
component `y`, the chord `1` from the component `v` to the component `z`. Along every component
the ends are met in the order: start of the chord `0`, start of the chord `1`, end of the chord
`0`, end of the chord `1`. -/
def twoChordsAt {Y : Type} [DecidableEq Y] (u y v z : Y) : ListedDiagram Y :=
  ofOrder (L := Fin 2 × Bool) (manyChords 2).graph [(0, false), (1, false), (0, true), (1, true)]
    (by decide) (by decide)
    fun l => if l.2 then (if l.1 = 0 then y else z) else (if l.1 = 0 then u else v)

/-- The chord diagram with one trivalent vertex whose three edges, in the cyclic order of the
vertex, end at univalent vertices on the components `x`, `y`, `z`. -/
def tripodOn {Y : Type} [DecidableEq Y] (x y z : Y) : ListedDiagram Y :=
  ofOrder (V := Unit) (L := Fin 3) SmallDiagram.tripod.graph [0, 1, 2] (by decide) (by decide)
    ![x, y, z]

/-- The ends of the chord `chordAt y z` on each component. -/
theorem legs_chordAt {Y : Type} [DecidableEq Y] (y z x : Y) :
    (chordAt y z).legs x
      = ((if y = x then [0] else []) ++ (if z = x then [1] else []) : List (Fin 2)) := by
  change ([0, 1] : List (Fin 2)).filter (fun l => decide ((![y, z] : Fin 2 → Y) l = x)) = _
  by_cases hy : y = x <;> by_cases hz : z = x <;> simp [hy, hz]

/-- The ends of two chords that start on the component `u` and end on two other components:
both starts on `u`, that of the chord `0` first, and one end on each of the other two. -/
theorem legs_twoChordsAt :
    (twoChordsAt (none : Option (Fin 3)) (some 1) none (some 2)).legs none
        = [((0 : Fin 2), false), (1, false)] ∧
      (twoChordsAt (none : Option (Fin 3)) (some 1) none (some 2)).legs (some 1)
        = [((0 : Fin 2), true)] ∧
      (twoChordsAt (none : Option (Fin 3)) (some 1) none (some 2)).legs (some 2)
        = [((1 : Fin 2), true)] ∧
      (twoChordsAt (none : Option (Fin 3)) (some 1) none (some 2)).graph.pair
        (Sum.inr ((0 : Fin 2), false)) = Sum.inr ((0 : Fin 2), true) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A chord between two different components is the same diagram with its ends named in either
order. -/
theorem iso_chordAt_comm {Y : Type} [DecidableEq Y] (closed : Y → Bool) {y z : Y} (h : y ≠ z) :
    ListedDiagram.Iso closed (chordAt y z) (chordAt z y) := by
  refine ⟨Equiv.refl _, (Equiv.swap (0 : Fin 2) 1 : Fin 2 ≃ Fin 2), ?_, fun x => ?_⟩
  · refine Diagram.ext fun a => ?_
    rcases a with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · have e : (chordAt z y).legs x = ((chordAt y z).legs x).map (Equiv.swap (0 : Fin 2) 1) := by
      rw [legs_chordAt, legs_chordAt]
      by_cases hy : y = x <;> by_cases hz : z = x
      · exact (h (hy.trans hz.symm)).elim
      · rw [if_pos hy, if_neg hz, if_neg hz, if_pos hy]
        rfl
      · rw [if_neg hy, if_pos hz, if_pos hz, if_neg hy]
        rfl
      · rw [if_neg hy, if_neg hz, if_neg hz, if_neg hy]
        rfl
    rw [e]
    split_ifs
    · exact List.IsRotated.refl _
    · rfl

/-! ### Values of the map -/

/-- The map `Δ_C` on a chord diagram with `m` univalent vertices on `C`: the sum of `2 ^ m`
diagrams, one for each set `A` of univalent vertices on `C`. The diagram of `A` has the dashed
graph of the given diagram; the vertices of `A` lie on the first copy and the other vertices of
`C` on the second copy, on each copy in their order along `C`; the other components are
unchanged. -/
theorem doubling_of_eq {k : Type*} [CommRing k] {X : Type} [DecidableEq X] (closed : X → Bool)
    (c : X) (D : ListedDiagram X) :
    doubling k closed c (of k closed D)
        = ∑ A ∈ (D.legs c).toFinset.powerset, of k (doubledClosed closed c) (D.split c A) ∧
      (D.legs c).toFinset.powerset.card = 2 ^ (D.legs c).length ∧
      ∀ A : Finset D.L, (D.split c A).graph = D.graph ∧
        (D.split c A).legs (some c) = (D.legs c).filter (· ∈ A) ∧
        (D.split c A).legs none = (D.legs c).filter (· ∉ A) ∧
        ∀ x, x ≠ c → (D.split c A).legs (some x) = D.legs x :=
  ⟨doubling_of c D, card_powerset_legs D c, fun A => ⟨rfl, D.legs_split_some_self c A,
    D.legs_split_none c A, fun _ h => D.legs_split_some_of_ne A h⟩⟩

/-- A chord from the component `false` to the component `true`, when `false` is doubled, is
sent to the sum of two diagrams: the chord from the first copy to `true`, and the chord from the
second copy to `true`. -/
theorem doubling_of_chordAt (closed : Bool → Bool) :
    doubling ℚ closed false (of ℚ closed (chordAt false true))
      = of ℚ (doubledClosed closed false) (chordAt (some false) (some true))
        + of ℚ (doubledClosed closed false) (chordAt none (some true)) := by
  have h1 : (chordAt false true).split false ({(0 : Fin 2)} : Finset (chordAt false true).L)
      = chordAt (some false) (some true) :=
    split_ofOrder _ _ _ _ _ _ _ (by decide)
  have h2 : (chordAt false true).split false (∅ : Finset (chordAt false true).L)
      = chordAt none (some true) :=
    split_ofOrder _ _ _ _ _ _ _ (by decide)
  rw [← h1, ← h2]
  exact doubling_of_of_legs_eq_singleton false (chordAt false true) (0 : Fin 2) rfl

/-- The two diagrams in the image of the chord with one end on the doubled component are
different: one has a univalent vertex on the second copy, the other has none. -/
theorem of_chordAt_some_ne_of_chordAt_none (closed : Bool → Bool) :
    of ℚ (doubledClosed closed false) (chordAt (some false) (some true))
      ≠ of ℚ (doubledClosed closed false) (chordAt none (some true)) := by
  intro h
  have h1 := congrArg (lengthIndicator ℚ (doubledClosed closed false) none 1) h
  rw [lengthIndicator_of, lengthIndicator_of,
    if_neg (fun h => absurd h.2 (by decide)),
    if_pos ⟨inferInstanceAs (IsEmpty Empty), by decide⟩] at h1
  exact zero_ne_one h1

/-- A chord with both ends on the doubled component is sent to the chord on the first copy, the
chord on the second copy, and twice the chord that joins the two copies. -/
theorem doubling_of_chordAt_self (closed : Bool → Bool) (b : Bool) :
    doubling ℚ closed b (of ℚ closed (chordAt b b))
      = of ℚ (doubledClosed closed b) (chordAt (some b) (some b))
        + of ℚ (doubledClosed closed b) (chordAt none none)
        + (2 : ℚ) • of ℚ (doubledClosed closed b) (chordAt (some b) none) := by
  have h1 : (chordAt b b).split b ({(0 : Fin 2), (1 : Fin 2)} : Finset (chordAt b b).L)
      = chordAt (some b) (some b) := by
    cases b <;> exact split_ofOrder _ _ _ _ _ _ _ (by decide)
  have h2 : (chordAt b b).split b (∅ : Finset (chordAt b b).L) = chordAt none none := by
    cases b <;> exact split_ofOrder _ _ _ _ _ _ _ (by decide)
  have h3 : (chordAt b b).split b ({(0 : Fin 2)} : Finset (chordAt b b).L)
      = chordAt (some b) none := by
    cases b <;> exact split_ofOrder _ _ _ _ _ _ _ (by decide)
  have h4 : (chordAt b b).split b ({(1 : Fin 2)} : Finset (chordAt b b).L)
      = chordAt none (some b) := by
    cases b <;> exact split_ofOrder _ _ _ _ _ _ _ (by decide)
  have hb : (chordAt b b).legs b = [(0 : Fin 2), 1] := by cases b <;> rfl
  have e : of ℚ (doubledClosed closed b)
        ((chordAt b b).split b ({(1 : Fin 2)} : Finset (chordAt b b).L))
      = of ℚ (doubledClosed closed b)
        ((chordAt b b).split b ({(0 : Fin 2)} : Finset (chordAt b b).L)) := by
    rw [h3, h4]
    exact of_iso (iso_chordAt_comm (doubledClosed closed b) (y := some b) (z := none) (by simp))
  rw [← h1, ← h2, ← h3, doubling_of_of_legs_eq_pair b (chordAt b b) (0 : Fin 2) (1 : Fin 2) hb]
  exact congrArg (HAdd.hAdd _) ((congrArg (HAdd.hAdd _) e).trans (two_smul ℚ _).symm)

/-- The chords that join the two copies are counted twice in the image of the chord with both
ends on the doubled component. -/
theorem lengthIndicator_doubling_chordAt_self (closed : Bool → Bool) (b : Bool) :
    lengthIndicator ℚ (doubledClosed closed b) none 1
      (doubling ℚ closed b (of ℚ closed (chordAt b b))) = 2 := by
  have h0 : ((chordAt (some b) (some b)).legs none).length = 0 := by cases b <;> decide
  have h1 : ((chordAt (none : Option Bool) none).legs none).length = 2 := by decide
  have h2 : ((chordAt (some b) none).legs none).length = 1 := by cases b <;> decide
  rw [doubling_of_chordAt_self, map_add, map_add, map_smul, lengthIndicator_of,
    lengthIndicator_of, lengthIndicator_of, h0, h1, h2, if_neg (fun h => absurd h.2 (by decide)),
    if_neg (fun h => absurd h.2 (by decide)),
    if_pos ⟨inferInstanceAs (IsEmpty Empty), rfl⟩]
  norm_num

/-- Two chords that start on the doubled component `0`, the first one ending on the component
`1` and the second one on the component `2`, are sent to the sum of four diagrams: each start
lies on the first or on the second copy, and where both lie on the same copy the chord to the
component `1` still comes first. -/
theorem doubling_of_twoChordsAt (closed : Fin 3 → Bool) :
    doubling ℚ closed 0 (of ℚ closed (twoChordsAt 0 1 0 2))
      = of ℚ (doubledClosed closed 0) (twoChordsAt (some 0) (some 1) (some 0) (some 2))
        + of ℚ (doubledClosed closed 0) (twoChordsAt none (some 1) none (some 2))
        + (of ℚ (doubledClosed closed 0) (twoChordsAt (some 0) (some 1) none (some 2))
          + of ℚ (doubledClosed closed 0) (twoChordsAt none (some 1) (some 0) (some 2))) := by
  have h1 : (twoChordsAt (0 : Fin 3) 1 0 2).split 0
      ({((0 : Fin 2), false), ((1 : Fin 2), false)} : Finset (twoChordsAt (0 : Fin 3) 1 0 2).L)
      = twoChordsAt (some 0) (some 1) (some 0) (some 2) :=
    split_ofOrder _ _ _ _ _ _ _ (by decide)
  have h2 : (twoChordsAt (0 : Fin 3) 1 0 2).split 0
      (∅ : Finset (twoChordsAt (0 : Fin 3) 1 0 2).L)
      = twoChordsAt none (some 1) none (some 2) :=
    split_ofOrder _ _ _ _ _ _ _ (by decide)
  have h3 : (twoChordsAt (0 : Fin 3) 1 0 2).split 0
      ({((0 : Fin 2), false)} : Finset (twoChordsAt (0 : Fin 3) 1 0 2).L)
      = twoChordsAt (some 0) (some 1) none (some 2) :=
    split_ofOrder _ _ _ _ _ _ _ (by decide)
  have h4 : (twoChordsAt (0 : Fin 3) 1 0 2).split 0
      ({((1 : Fin 2), false)} : Finset (twoChordsAt (0 : Fin 3) 1 0 2).L)
      = twoChordsAt none (some 1) (some 0) (some 2) :=
    split_ofOrder _ _ _ _ _ _ _ (by decide)
  rw [← h1, ← h2, ← h3, ← h4]
  exact doubling_of_of_legs_eq_pair 0 (twoChordsAt 0 1 0 2) ((0 : Fin 2), false) (1, false) rfl

/-- The components of the support of three intervals with the interval `0` doubled, as one
further component and three labelled intervals: the first copy `some 0` is the further
component, and the second copy `none` and the intervals `some 1`, `some 2` carry the labels
`0`, `1`, `2`. -/
def labelSecondCopy : Unit ⊕ Fin 3 ≃ Option (Fin 3) where
  toFun := Sum.elim (fun _ => some 0) ![none, some 1, some 2]
  invFun o := o.elim (Sum.inr 0) ![Sum.inl (), Sum.inr 1, Sum.inr 2]
  left_inv := by decide
  right_inv := by decide

/-- The same components with the two copies exchanged: the second copy `none` is the further
component, and the first copy `some 0` and the intervals `some 1`, `some 2` carry the labels
`0`, `1`, `2`. -/
def labelFirstCopy : Unit ⊕ Fin 3 ≃ Option (Fin 3) where
  toFun := Sum.elim (fun _ => none) ![some 0, some 1, some 2]
  invFun o := o.elim (Sum.inl ()) ![Sum.inr 0, Sum.inr 1, Sum.inr 2]
  left_inv := by decide
  right_inv := by decide

/-- On an interval the order of the univalent vertices matters in the space of chord diagrams:
two chords that start on the same copy and end on the intervals `1` and `2` give different
elements according to which of them starts first. The linear form `orderForm` tells them
apart. -/
theorem of_twoChordsAt_ne :
    of ℚ (doubledClosed (fun _ : Fin 3 => false) 0) (twoChordsAt none (some 1) none (some 2))
        ≠ of ℚ (doubledClosed (fun _ : Fin 3 => false) 0)
          (twoChordsAt none (some 2) none (some 1)) ∧
      of ℚ (doubledClosed (fun _ : Fin 3 => false) 0)
          (twoChordsAt (some 0) (some 1) (some 0) (some 2))
        ≠ of ℚ (doubledClosed (fun _ : Fin 3 => false) 0)
          (twoChordsAt (some 0) (some 2) (some 0) (some 1)) := by
  have key : ∀ (e : Unit ⊕ Fin 3 ≃ Option (Fin 3)) (D E : ListedDiagram (Option (Fin 3))),
      (∀ i, (doubledClosed (fun _ : Fin 3 => false) 0 ∘ e) (Sum.inr i) = false) →
      (D.comap e).orderSign ≠ (E.comap e).orderSign →
      of ℚ (doubledClosed (fun _ : Fin 3 => false) 0) D
        ≠ of ℚ (doubledClosed (fun _ : Fin 3 => false) 0) E := by
    intro e D E hc hne h
    have h1 := congrArg (fun a => orderForm ℚ _ hc (reindex _ e a)) h
    simp only [reindex_of, orderForm_of] at h1
    exact hne (by exact_mod_cast h1)
  exact ⟨key labelSecondCopy _ _ (by decide) (by decide),
    key labelFirstCopy _ _ (by decide) (by decide)⟩

/-- The univalent vertices keep the order of the component along the second copy: on
intervals, the image of the two chords is not the sum in which the two starts are exchanged on
the second copy. -/
theorem doubling_of_twoChordsAt_ne_second (closed : Fin 3 → Bool) (h : ∀ i, closed i = false) :
    doubling ℚ closed 0 (of ℚ closed (twoChordsAt 0 1 0 2))
      ≠ of ℚ (doubledClosed closed 0) (twoChordsAt (some 0) (some 1) (some 0) (some 2))
        + of ℚ (doubledClosed closed 0) (twoChordsAt none (some 2) none (some 1))
        + (of ℚ (doubledClosed closed 0) (twoChordsAt (some 0) (some 1) none (some 2))
          + of ℚ (doubledClosed closed 0) (twoChordsAt none (some 1) (some 0) (some 2))) := by
  obtain rfl : closed = fun _ => false := funext h
  rw [doubling_of_twoChordsAt]
  exact fun h => of_twoChordsAt_ne.1 (add_left_cancel (add_right_cancel h))

/-- The univalent vertices keep the order of the component along the first copy: on intervals,
the image of the two chords is not the sum in which the two starts are exchanged on the first
copy. -/
theorem doubling_of_twoChordsAt_ne_first (closed : Fin 3 → Bool) (h : ∀ i, closed i = false) :
    doubling ℚ closed 0 (of ℚ closed (twoChordsAt 0 1 0 2))
      ≠ of ℚ (doubledClosed closed 0) (twoChordsAt (some 0) (some 2) (some 0) (some 1))
        + of ℚ (doubledClosed closed 0) (twoChordsAt none (some 1) none (some 2))
        + (of ℚ (doubledClosed closed 0) (twoChordsAt (some 0) (some 1) none (some 2))
          + of ℚ (doubledClosed closed 0) (twoChordsAt none (some 1) (some 0) (some 2))) := by
  obtain rfl : closed = fun _ => false := funext h
  rw [doubling_of_twoChordsAt]
  exact fun h => of_twoChordsAt_ne.2 (add_right_cancel (add_right_cancel h))

/-- A diagram with a trivalent vertex: the tripod with one univalent vertex on the doubled
component `0` and the other two on the components `1` and `2` is sent to the sum of the tripod
on the first copy and the tripod on the second copy. -/
theorem doubling_of_tripodOn (closed : Fin 3 → Bool) :
    doubling ℚ closed 0 (of ℚ closed (tripodOn 0 1 2))
      = of ℚ (doubledClosed closed 0) (tripodOn (some 0) (some 1) (some 2))
        + of ℚ (doubledClosed closed 0) (tripodOn none (some 1) (some 2)) := by
  have h1 : (tripodOn (0 : Fin 3) 1 2).split 0
      ({(0 : Fin 3)} : Finset (tripodOn (0 : Fin 3) 1 2).L)
      = tripodOn (some 0) (some 1) (some 2) :=
    split_ofOrder _ _ _ _ _ _ _ (by decide)
  have h2 : (tripodOn (0 : Fin 3) 1 2).split 0 (∅ : Finset (tripodOn (0 : Fin 3) 1 2).L)
      = tripodOn none (some 1) (some 2) :=
    split_ofOrder _ _ _ _ _ _ _ (by decide)
  rw [← h1, ← h2]
  exact doubling_of_of_legs_eq_singleton 0 (tripodOn 0 1 2) (0 : Fin 3) rfl

/-- On intervals the two tripods in the image are different elements of the space: the linear
form `orderForm` is `1` on the tripod on the second copy and `0` on the tripod on the first
copy. -/
theorem of_tripodOn_ne :
    of ℚ (doubledClosed (fun _ : Fin 3 => false) 0) (tripodOn none (some 1) (some 2))
      ≠ of ℚ (doubledClosed (fun _ : Fin 3 => false) 0)
        (tripodOn (some 0) (some 1) (some 2)) := by
  intro h
  have hc : ∀ i, (doubledClosed (fun _ : Fin 3 => false) 0 ∘ labelSecondCopy) (Sum.inr i)
      = false := by
    decide
  have h1 := congrArg (fun a => orderForm ℚ _ hc (reindex _ labelSecondCopy a)) h
  simp only [reindex_of, orderForm_of] at h1
  have h2 : ((tripodOn (none : Option (Fin 3)) (some 1) (some 2)).comap labelSecondCopy).orderSign
      ≠ ((tripodOn (some (0 : Fin 3)) (some 1) (some 2)).comap labelSecondCopy).orderSign := by
    decide
  exact h2 (by exact_mod_cast h1)

/-- The map `Δ_C` is not the sum of the two inclusions of the support, as the first and as the
second copy: it also places the univalent vertices on different copies. -/
theorem doubling_ne_firstCopy_add_secondCopy (closed : Bool → Bool) (b : Bool) :
    doubling ℚ closed b ≠ firstCopy ℚ closed b + secondCopy ℚ closed b := by
  intro h
  have h1 := congrArg (lengthIndicator ℚ (doubledClosed closed b) none 1)
    (LinearMap.congr_fun h (of ℚ closed (chordAt b b)))
  have h2 : (((chordAt b b).split b
      (Finset.univ : Finset (chordAt b b).L)).legs none).length = 0 := by
    cases b <;> decide
  have h3 : (((chordAt b b).split b (∅ : Finset (chordAt b b).L)).legs none).length = 2 := by
    cases b <;> decide
  rw [lengthIndicator_doubling_chordAt_self, LinearMap.add_apply, map_add, firstCopy_of,
    secondCopy_of, lengthIndicator_of, lengthIndicator_of, h2, h3,
    if_neg (fun h => absurd h.2 (by decide)), if_neg (fun h => absurd h.2 (by decide))] at h1
  norm_num at h1

/-- A diagram without univalent vertices on the doubled component is sent to itself on the
doubled support, where the two inclusions of the support agree on it. -/
theorem doubling_of_of_legs_eq_nil {k : Type*} [CommRing k] {X : Type} [DecidableEq X]
    (closed : X → Bool) (c : X) (D : ListedDiagram X) (h : D.legs c = []) :
    doubling k closed c (of k closed D) = of k (doubledClosed closed c) (D.split c ∅) ∧
      doubling k closed c (of k closed D) = firstCopy k closed c (of k closed D) ∧
      doubling k closed c (of k closed D) = secondCopy k closed c (of k closed D) :=
  ⟨SupportSpace.doubling_of_of_legs_eq_nil c D h, (doubling_of_eq_firstCopy c D h).1,
    (doubling_of_eq_firstCopy c D h).2⟩

/-- The chord on one component is sent to itself when the other component is doubled. -/
theorem doubling_of_chordAt_of_ne (closed : Bool → Bool) (b : Bool) :
    doubling ℚ closed (!b) (of ℚ closed (chordAt b b))
      = of ℚ (doubledClosed closed (!b)) (chordAt (some b) (some b)) := by
  have h : (chordAt b b).split (!b) (∅ : Finset (chordAt b b).L) = chordAt (some b) (some b) := by
    cases b <;> exact split_ofOrder _ _ _ _ _ _ _ (by decide)
  rw [← h]
  exact SupportSpace.doubling_of_of_legs_eq_nil (!b) (chordAt b b) (by cases b <;> rfl)

/-! ### Properties of the map -/

/-- Deleting the diagrams with a univalent vertex on one of the two copies: the part of the
image without univalent vertices on the second copy is the inclusion of the support as the first
copy, and the part without univalent vertices on the first copy is the inclusion as the second
copy. -/
theorem zeroPart_doubling {k : Type*} [CommRing k] {X : Type} [DecidableEq X] (closed : X → Bool)
    (c : X) (a : SupportSpace k closed) :
    zeroPart none (doubling k closed c a) = firstCopy k closed c a ∧
      zeroPart (some c) (doubling k closed c a) = secondCopy k closed c a :=
  ⟨zeroPart_none_doubling c a, zeroPart_some_doubling c a⟩

/-- The exchange of the two copies moves the chord from the first copy to the component `true`
to the chord from the second copy. -/
theorem exchangeCopies_of_chordAt (closed : Bool → Bool) :
    exchangeCopies ℚ closed false
        (of ℚ (doubledClosed closed false) (chordAt (some false) (some true)))
      = of ℚ (doubledClosed closed false) (chordAt none (some true)) := by
  have h : (chordAt (some false) (some true)).comap (Equiv.swap (some false) none)
      = chordAt none (some true) :=
    mk_congr_legs _ _ _ (fun x => by rcases x with _ | _ | _ <;> rfl) _ _ _ _ _ _
  rw [exchangeCopies_of, h]

/-- The image of the map `Δ_C` does not change when the two copies are exchanged: which of them
is called the first copy is of no consequence. -/
theorem exchangeCopies_doubling_eq {k : Type*} [CommRing k] {X : Type} [DecidableEq X]
    (closed : X → Bool) (c : X) (a : SupportSpace k closed) :
    exchangeCopies k closed c (doubling k closed c a) = doubling k closed c a :=
  exchangeCopies_doubling c a

/-- The map `Δ_C` keeps the degree. -/
theorem doubling_mem_degreePart_of_mem {k : Type*} [CommRing k] {X : Type} [DecidableEq X]
    (closed : X → Bool) (c : X) (n : ℕ) (a : SupportSpace k closed)
    (ha : a ∈ degreePart k closed n) :
    doubling k closed c a ∈ degreePart k (doubledClosed closed c) n :=
  doubling_mem_degreePart k closed c ha

/-- The second copy of the doubled component is a circle exactly when the component is, and the
other components keep their kind. -/
theorem doubledClosed_apply {X : Type} (closed : X → Bool) (c x : X) :
    doubledClosed closed c none = closed c ∧ doubledClosed closed c (some x) = closed x :=
  ⟨rfl, rfl⟩

/-! ### The completed space -/

/-- On the completed space the map acts on every term. -/
theorem completedDoubling_apply_eq {k : Type*} [CommRing k] {X : Type} [DecidableEq X]
    (closed : X → Bool) (c : X) (a : Completed k closed) (n : ℕ) :
    (completedDoubling k closed c a).1 n = doubling k closed c (a.1 n) :=
  rfl

/-- The element of the completed space whose only term is the chord from the component `false`
to the component `true`, in degree one. -/
noncomputable def chordSeq (closed : Bool → Bool) : Completed ℚ closed :=
  ⟨fun n => if n = 1 then of ℚ closed (chordAt false true) else 0, fun n => by
    change (if n = 1 then of ℚ closed (chordAt false true) else 0) ∈ degreePart ℚ closed n
    split_ifs with hn
    · have h := of_mem_degreePart (k := ℚ) (closed := closed) (chordAt false true)
      have hd : (chordAt false true).degree = 1 := by
        change (Fintype.card Empty + Fintype.card (Fin 2)) / 2 = 1
        simp
      rw [hd] at h
      exact hn ▸ h
    · exact Submodule.zero_mem _⟩

/-- On the completed space, the term of degree one of the image of `chordSeq` is the sum of the
chord from the first copy and the chord from the second copy. -/
theorem completedDoubling_chordSeq (closed : Bool → Bool) :
    (completedDoubling ℚ closed false (chordSeq closed)).1 1
      = of ℚ (doubledClosed closed false) (chordAt (some false) (some true))
        + of ℚ (doubledClosed closed false) (chordAt none (some true)) :=
  doubling_of_chordAt closed

/-- The chord diagram with `n` chords from the component `false` to the component `true`, met
in the same order along both components. -/
def parallelChords (n : ℕ) : ListedDiagram Bool :=
  ofOrder (L := Fin n × Bool) (manyChords n).graph
    ((List.finRange n).map (fun i => (i, false)) ++ (List.finRange n).map (fun i => (i, true)))
    ((manyChords n).legs_nodup ()) (fun l => let ⟨_, h⟩ := (manyChords n).legs_cover l; h)
    Prod.snd

/-- The element of the completed space whose term of degree `n` is the diagram with `n` chords
from the component `false` to the component `true`: an infinite sum. -/
noncomputable def parallelSeq (closed : Bool → Bool) : Completed ℚ closed :=
  ⟨fun n => of ℚ closed (parallelChords n), fun n => by
    have h := of_mem_degreePart (k := ℚ) (closed := closed) (parallelChords n)
    have hd : (parallelChords n).degree = n := by
      change (Fintype.card Empty + Fintype.card (Fin n × Bool)) / 2 = n
      simp
    rw [hd] at h
    exact h⟩

/-- No term of `parallelSeq` is zero: it is not a finite sum. -/
theorem parallelSeq_ne_zero (closed : Bool → Bool) (n : ℕ) : (parallelSeq closed).1 n ≠ 0 :=
  of_ne_zero_of_isEmpty _ (inferInstanceAs (IsEmpty Empty))

/-- On the completed space, the term of degree two of the image of the infinite sum
`parallelSeq` is the sum of the four diagrams in which each of the two chords starts on the first
or on the second copy. -/
theorem completedDoubling_parallelSeq (closed : Bool → Bool) :
    (completedDoubling ℚ closed false (parallelSeq closed)).1 2
      = of ℚ (doubledClosed closed false)
          (twoChordsAt (some false) (some true) (some false) (some true))
        + of ℚ (doubledClosed closed false) (twoChordsAt none (some true) none (some true))
        + (of ℚ (doubledClosed closed false)
            (twoChordsAt (some false) (some true) none (some true))
          + of ℚ (doubledClosed closed false)
            (twoChordsAt none (some true) (some false) (some true))) := by
  have e : parallelChords 2 = twoChordsAt false true false true :=
    mk_congr_legs _ _ _ (fun x => by cases x <;> rfl) _ _ _ _ _ _
  have h1 : (twoChordsAt false true false true).split false
      ({((0 : Fin 2), false), ((1 : Fin 2), false)} :
        Finset (twoChordsAt false true false true).L)
      = twoChordsAt (some false) (some true) (some false) (some true) :=
    split_ofOrder _ _ _ _ _ _ _ (by decide)
  have h2 : (twoChordsAt false true false true).split false
      (∅ : Finset (twoChordsAt false true false true).L)
      = twoChordsAt none (some true) none (some true) :=
    split_ofOrder _ _ _ _ _ _ _ (by decide)
  have h3 : (twoChordsAt false true false true).split false
      ({((0 : Fin 2), false)} : Finset (twoChordsAt false true false true).L)
      = twoChordsAt (some false) (some true) none (some true) :=
    split_ofOrder _ _ _ _ _ _ _ (by decide)
  have h4 : (twoChordsAt false true false true).split false
      ({((1 : Fin 2), false)} : Finset (twoChordsAt false true false true).L)
      = twoChordsAt none (some true) (some false) (some true) :=
    split_ofOrder _ _ _ _ _ _ _ (by decide)
  change doubling ℚ closed false (of ℚ closed (parallelChords 2)) = _
  rw [e, ← h1, ← h2, ← h3, ← h4]
  exact doubling_of_of_legs_eq_pair false (twoChordsAt false true false true)
    ((0 : Fin 2), false) (1, false) rfl

end SupportDoublingTest

end Jacobi
