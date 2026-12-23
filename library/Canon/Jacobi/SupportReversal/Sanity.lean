import Canon.Jacobi.SupportReversal
import Canon.Lemmas.Jacobi.SupportReversal
import Canon.Lemmas.Jacobi.SupportDiagrams
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.Rat

/-!
# Tests for the orientation-reversal map of chord diagrams

The reversed diagram has the same dashed graph and the opposite order on the reversed component
only. The map `S(C)` multiplies a chord with one end on `C` by `-1` and fixes the chords with no
end or both ends on `C`; it fixes the tripod on an interval and every diagram without univalent
vertices on `C`; it turns two parallel chords between two intervals into two crossing chords, a
different diagram. It is an involution, the maps of two components commute, and it keeps the
degree. On the completed space it acts term by term.
-/

namespace Jacobi

namespace SupportReversalTest

open SupportSpace ListedDiagram SmallDiagram

/-! ### The reversed diagram -/

/-- In the reversed diagram the univalent vertices on the reversed component are met in the
opposite order, and those on every other component in the same order. -/
theorem legs_reverseAt {X : Type} [DecidableEq X] (D : ListedDiagram X) (c x : X) :
    (D.reverseAt c).legs c = (D.legs c).reverse ∧
      (x ≠ c → (D.reverseAt c).legs x = D.legs x) :=
  ⟨D.legs_reverseAt_self c, fun h => D.legs_reverseAt_of_ne h⟩

/-- The reversed diagram has the dashed graph and the degree of the diagram. -/
theorem graph_reverseAt {X : Type} [DecidableEq X] (D : ListedDiagram X) (c : X) :
    (D.reverseAt c).graph = D.graph ∧ (D.reverseAt c).degree = D.degree :=
  ⟨rfl, rfl⟩

/-- Two parallel chords between two intervals, with the first interval reversed, are two
crossing chords. -/
theorem iso_reverseAt_twoChordsBetween (closed : Bool → Bool) :
    ListedDiagram.Iso closed ((twoChordsBetween false).reverseAt false)
      (twoChordsBetween true) := by
  refine ⟨Equiv.refl _, Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl Bool), ?_,
    fun x => ?_⟩
  · refine Diagram.ext fun a => ?_
    rcases a with ⟨v, i⟩ | ⟨i, b⟩
    · exact v.elim
    · fin_cases i <;> cases b <;> rfl
  · have h : (twoChordsBetween true).legs x
        = (((twoChordsBetween false).reverseAt false).legs x).map
          (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl Bool)) := by
      cases x <;> rfl
    rw [h]
    split_ifs
    · exact List.IsRotated.refl _
    · rfl

/-- Two parallel chords between two intervals, with the second interval reversed, are two
crossing chords. -/
theorem reverseAt_true_twoChordsBetween :
    (twoChordsBetween false).reverseAt true = twoChordsBetween true :=
  mk_congr_legs Empty (Fin 2 × Bool) (manyChords 2).graph (fun x => by cases x <;> rfl)
    _ _ _ _ _ _

/-- Two parallel chords and two crossing chords between two intervals are different diagrams. -/
theorem not_iso_twoChordsBetween :
    ¬ ListedDiagram.Iso (fun _ : Bool => false) (twoChordsBetween false)
      (twoChordsBetween true) := by
  rintro ⟨f, (g : Fin 2 × Bool ≃ Fin 2 × Bool), hG, hl⟩
  have h1 : [((0 : Fin 2), false), (1, false)] = [((0 : Fin 2), false), (1, false)].map g := by
    have := hl false
    rwa [if_neg (by simp)] at this
  have h2 : [((1 : Fin 2), true), (0, true)] = [((0 : Fin 2), true), (1, true)].map g := by
    have := hl true
    rwa [if_neg (by simp)] at this
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1 h2
  have h3 : (twoChordsBetween true).graph.pair (Sum.inr (g ((0 : Fin 2), false)))
      = Sum.inr (g ((0 : Fin 2), true)) := by
    have h4 : (twoChordsBetween true).graph = _ := hG
    rw [h4]
    exact Diagram.map_pair_apply _ (twoChordsBetween false).graph (Sum.inr ((0 : Fin 2), false))
  rw [← h1.1, ← h2.1] at h3
  have h5 : (Sum.inr ((0 : Fin 2), true) : HalfEdge Empty (Fin 2 × Bool))
      = Sum.inr ((1 : Fin 2), true) := h3
  exact absurd (Prod.mk.inj (Sum.inr.inj h5)).1 (by decide)

/-! ### Values of the map -/

/-- The map `S(C)` on a chord diagram: the sign `(-1) ^ m`, for the `m` univalent vertices on
`C`, times the diagram with `C` reversed. -/
theorem reversal_of_eq {k : Type*} [CommRing k] {X : Type} [DecidableEq X] (closed : X → Bool)
    (c : X) (D : ListedDiagram X) :
    reversal k closed c (of k closed D)
      = (-1 : k) ^ (D.legs c).length • of k closed (D.reverseAt c) :=
  reversal_of c D

/-- A chord with one end on each of two components changes sign when either is reversed. -/
theorem reversal_of_chordBetween (closed : Bool → Bool) (i : Fin 2) (c : Bool) :
    reversal ℚ closed c (of ℚ closed (chordBetween i)) = - of ℚ closed (chordBetween i) := by
  have h : ∃ l, (chordBetween i).legs c = [l] := by
    cases c
    · exact ⟨i, rfl⟩
    · exact ⟨Equiv.swap (0 : Fin 2) 1 i, rfl⟩
  obtain ⟨l, hl⟩ := h
  rw [reversal_of_of_reverse_eq c _ (by rw [hl]; rfl), hl, List.length_singleton, pow_one,
    neg_one_smul]

/-- The chord between two components is not zero, so that the map `S(C)` is not the identity. -/
theorem of_chordBetween_ne_zero (closed : Bool → Bool) (i : Fin 2) :
    of ℚ closed (chordBetween i) ≠ 0 :=
  of_ne_zero_of_isEmpty _ (inferInstanceAs (IsEmpty Empty))

/-- The map `S(C)` is not the identity. -/
theorem reversal_ne_id (closed : Bool → Bool) (c : Bool) :
    reversal ℚ closed c ≠ LinearMap.id := by
  intro h
  have h1 := LinearMap.congr_fun h (of ℚ closed (chordBetween 0))
  rw [reversal_of_chordBetween, LinearMap.id_apply, neg_eq_iff_add_eq_zero, ← two_smul ℚ] at h1
  exact of_chordBetween_ne_zero closed 0 ((smul_eq_zero.mp h1).resolve_left (by norm_num))

/-- A chord with both ends on one component is fixed, whichever component is reversed. -/
theorem reversal_of_chordOn (closed : Bool → Bool) (b c : Bool) :
    reversal ℚ closed c (of ℚ closed (chordOn b)) = of ℚ closed (chordOn b) := by
  by_cases hcb : c = b
  · subst hcb
    have hiso : ListedDiagram.Iso closed (chordOn c) ((chordOn c).reverseAt c) := by
      refine ⟨Equiv.refl _, (Equiv.swap (0 : Fin 2) 1 : Fin 2 ≃ Fin 2), ?_, fun x => ?_⟩
      · refine Diagram.ext fun a => ?_
        rcases a with ⟨v, i⟩ | l
        · exact v.elim
        · fin_cases l <;> rfl
      · have h : ((chordOn c).reverseAt c).legs x
            = ((chordOn c).legs x).map (Equiv.swap (0 : Fin 2) 1) := by
          rw [ListedDiagram.legs_reverseAt]
          change (if x = c then (if x = c then [(0 : Fin 2), 1] else []).reverse
            else if x = c then [(0 : Fin 2), 1] else [])
            = (if x = c then [(0 : Fin 2), 1] else []).map (Equiv.swap (0 : Fin 2) 1)
          split_ifs <;> rfl
        rw [h]
        split_ifs
        · exact List.IsRotated.refl _
        · rfl
    have hlen : ((chordOn c).legs c).length = 2 := by
      change (if c = c then [(0 : Fin 2), 1] else []).length = 2
      rw [if_pos rfl]
      rfl
    rw [reversal_of, hlen, of_iso hiso]
    norm_num
  · refine reversal_of_of_legs_eq_nil c _ ?_
    exact if_neg hcb

/-- A diagram without univalent vertices is fixed: the empty diagram and the theta graph. -/
theorem reversal_of_ofClosed {X : Type} [DecidableEq X] (closed : X → Bool) (c : X) :
    reversal ℚ closed c (of ℚ closed (ListedDiagram.empty X))
        = of ℚ closed (ListedDiagram.empty X)
      ∧ reversal ℚ closed c (of ℚ closed (ofClosed X Diagram.theta))
        = of ℚ closed (ofClosed X Diagram.theta) :=
  ⟨reversal_of_of_legs_eq_nil c _ rfl, reversal_of_of_legs_eq_nil c _ rfl⟩

/-- The tripod on an interval or a circle is fixed: the three univalent vertices give the sign
`-1`, and the reversed tripod is the tripod with the opposite cyclic order at its vertex. -/
theorem reversal_of_tripod (closed : Unit → Bool) :
    reversal ℚ closed () (of ℚ closed tripod.toSupport) = of ℚ closed tripod.toSupport := by
  have hiso : ListedDiagram.Iso closed (tripod.toSupport.swapSlots () 0 2)
      (tripod.toSupport.reverseAt ()) := by
    refine ⟨Equiv.refl _, (Equiv.swap (0 : Fin 3) 2 : Fin 3 ≃ Fin 3), ?_, fun x => ?_⟩
    · refine Diagram.ext fun a => ?_
      rcases a with ⟨v, i⟩ | l
      · fin_cases i <;> rfl
      · fin_cases l <;> rfl
    · have h : (tripod.toSupport.reverseAt ()).legs x
          = ((tripod.toSupport.swapSlots () 0 2).legs x).map (Equiv.swap (0 : Fin 3) 2) := rfl
      rw [h]
      split_ifs
      · exact List.IsRotated.refl _
      · rfl
  have hlen : (tripod.toSupport.legs ()).length = 3 := rfl
  have has := of_swapSlots (k := ℚ) (closed := closed) tripod.toSupport () (i := 0) (j := 2)
    (by decide)
  rw [reversal_of, hlen, of_iso hiso, has]
  norm_num

/-- Two parallel chords between two components become two crossing chords when either component
is reversed. -/
theorem reversal_of_twoChordsBetween (closed : Bool → Bool) (c : Bool) :
    reversal ℚ closed c (of ℚ closed (twoChordsBetween false))
      = of ℚ closed (twoChordsBetween true) := by
  have hlen : ((twoChordsBetween false).legs c).length = 2 := by cases c <;> rfl
  rw [reversal_of, hlen]
  cases c
  · rw [← of_iso (iso_reverseAt_twoChordsBetween closed)]
    norm_num
  · rw [reverseAt_true_twoChordsBetween]
    norm_num

/-! ### Properties of the map -/

/-- Reversing a component twice is the identity. -/
theorem reversal_reversal_eq {k : Type*} [CommRing k] {X : Type} [DecidableEq X]
    (closed : X → Bool) (c : X) (a : SupportSpace k closed) :
    reversal k closed c (reversal k closed c a) = a :=
  reversal_reversal c a

/-- The maps of two components commute. -/
theorem reversal_comm_eq {k : Type*} [CommRing k] {X : Type} [DecidableEq X]
    (closed : X → Bool) (c c' : X) (a : SupportSpace k closed) :
    reversal k closed c (reversal k closed c' a) = reversal k closed c' (reversal k closed c a) :=
  reversal_comm c c' a

/-- The map `S(C)` is a bijection. -/
theorem reversal_bijective_of {k : Type*} [CommRing k] {X : Type} [DecidableEq X]
    (closed : X → Bool) (c : X) : Function.Bijective (reversal k closed c) :=
  reversal_bijective c

/-- The map `S(C)` keeps the degree: an element is homogeneous of degree `n` exactly when its
image is. -/
theorem reversal_mem_degreePart_iff_mem {k : Type*} [CommRing k] {X : Type} [DecidableEq X]
    (closed : X → Bool) (c : X) (n : ℕ) (a : SupportSpace k closed) :
    reversal k closed c a ∈ degreePart k closed n ↔ a ∈ degreePart k closed n :=
  reversal_mem_degreePart_iff c

/-! ### The completed space -/

/-- On the completed space the map acts on every term. -/
theorem completedReversal_apply_eq {k : Type*} [CommRing k] {X : Type} [DecidableEq X]
    (closed : X → Bool) (c : X) (a : Completed k closed) (n : ℕ) :
    (completedReversal k closed c a).1 n = reversal k closed c (a.1 n) :=
  rfl

/-- On the completed space, reversing a component twice is the identity. -/
theorem completedReversal_completedReversal_eq {k : Type*} [CommRing k] {X : Type}
    [DecidableEq X] (closed : X → Bool) (c : X) (a : Completed k closed) :
    completedReversal k closed c (completedReversal k closed c a) = a :=
  completedReversal_completedReversal c a

/-- The element of the completed space whose only term is the chord between two components, in
degree one. -/
noncomputable def chordSeq (closed : Bool → Bool) : Completed ℚ closed :=
  ⟨fun n => if n = 1 then of ℚ closed (chordBetween 0) else 0, fun n => by
    change (if n = 1 then of ℚ closed (chordBetween 0) else 0) ∈ degreePart ℚ closed n
    split_ifs with hn
    · have h := of_mem_degreePart (k := ℚ) (closed := closed) (chordBetween 0)
      have hd : (chordBetween 0).degree = 1 := by
        change (Fintype.card Empty + Fintype.card (Fin 2)) / 2 = 1
        simp
      rw [hd] at h
      exact hn ▸ h
    · exact Submodule.zero_mem _⟩

/-- The element `chordSeq` is not zero. -/
theorem chordSeq_ne_zero (closed : Bool → Bool) : chordSeq closed ≠ 0 := by
  intro h
  have h1 := congrFun (congrArg Subtype.val h) 1
  exact of_chordBetween_ne_zero closed 0 h1

/-- On the completed space the map changes the sign of the element `chordSeq`, whichever
component is reversed. -/
theorem completedReversal_chordSeq (closed : Bool → Bool) (c : Bool) :
    completedReversal ℚ closed c (chordSeq closed) = - chordSeq closed := by
  refine Subtype.ext (funext fun n => ?_)
  change reversal ℚ closed c (if n = 1 then of ℚ closed (chordBetween 0) else 0)
    = - (if n = 1 then of ℚ closed (chordBetween 0) else 0)
  split_ifs
  · exact reversal_of_chordBetween closed 0 c
  · rw [map_zero, neg_zero]

/-- The element of the completed space with two terms: the chord between two components in
degree one and two parallel chords between them in degree two. -/
noncomputable def chordsSeq (closed : Bool → Bool) : Completed ℚ closed :=
  ⟨fun n => if n = 1 then of ℚ closed (chordBetween 0)
      else if n = 2 then of ℚ closed (twoChordsBetween false) else 0, fun n => by
    change (if n = 1 then of ℚ closed (chordBetween 0)
      else if n = 2 then of ℚ closed (twoChordsBetween false) else 0) ∈ degreePart ℚ closed n
    split_ifs with h1 h2
    · have h := of_mem_degreePart (k := ℚ) (closed := closed) (chordBetween 0)
      have hd : (chordBetween 0).degree = 1 := by
        change (Fintype.card Empty + Fintype.card (Fin 2)) / 2 = 1
        simp
      rw [hd] at h
      exact h1 ▸ h
    · have h := of_mem_degreePart (k := ℚ) (closed := closed) (twoChordsBetween false)
      have hd : (twoChordsBetween false).degree = 2 := by
        change (Fintype.card Empty + Fintype.card (Fin 4)) / 2 = 2
        simp
      rw [hd] at h
      exact h2 ▸ h
    · exact Submodule.zero_mem _⟩

/-- On the completed space the map acts on each term in its own way.  Of the element whose terms
are the chord between two components, in degree one, and two parallel chords between them, in
degree two, the image has the terms minus the chord and two crossing chords, whichever component
is reversed, and no other term. -/
theorem completedReversal_chordsSeq (closed : Bool → Bool) (c : Bool) :
    (completedReversal ℚ closed c (chordsSeq closed)).1 1 = - of ℚ closed (chordBetween 0) ∧
      (completedReversal ℚ closed c (chordsSeq closed)).1 2
        = of ℚ closed (twoChordsBetween true) ∧
      ∀ n, n ≠ 1 → n ≠ 2 → (completedReversal ℚ closed c (chordsSeq closed)).1 n = 0 := by
  refine ⟨reversal_of_chordBetween closed 0 c, reversal_of_twoChordsBetween closed c, ?_⟩
  intro n h1 h2
  change reversal ℚ closed c (if n = 1 then of ℚ closed (chordBetween 0)
    else if n = 2 then of ℚ closed (twoChordsBetween false) else 0) = 0
  rw [if_neg h1, if_neg h2, map_zero]

end SupportReversalTest

end Jacobi
