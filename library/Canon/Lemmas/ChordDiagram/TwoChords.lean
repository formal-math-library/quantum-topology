/-
The chord diagram of two chords on one circle.
-/
import Canon.ChordDiagram.Endpoints

/-!
# Two chords on one circle

Two chords with four distinct feet on one circle either cross, when their feet alternate along
the circle, or do not.  This file computes the Gauss code of such a configuration from the order
of the coordinates of the feet, and shows that its diagram is the one with the Gauss code
`0 1 0 1` exactly when the feet alternate.

## Main results

* `ChordDiagram.insertionSort_eq_of_perm_of_pairwise_lt`: sorting by a real key.
* `ChordDiagram.endpointWords_two_eq`: the word of two chords on one circle.
* `ChordDiagram.ofEndpoints_two_eq_cross_iff`: the two chords give the diagram of two crossing
  chords exactly when their feet alternate.
-/

namespace ChordDiagram

/-- Sorting a list by a real key returns any rearrangement of it whose keys increase
strictly. -/
theorem insertionSort_eq_of_perm_of_pairwise_lt {α : Type*} (key : α → ℝ) {l l' : List α}
    (hp : l'.Perm l) (hs : l'.Pairwise fun x y => key x < key y) :
    l.insertionSort (fun x y => key x ≤ key y) = l' := by
  have : Std.Total fun x y : α => key x ≤ key y := ⟨fun a b => le_total (key a) (key b)⟩
  have : IsTrans α fun x y : α => key x ≤ key y := ⟨fun a b c h1 h2 => le_trans h1 h2⟩
  have : Std.Symm fun x y : α => key x ≠ key y := ⟨fun a b h => h.symm⟩
  have hne : l'.Pairwise fun x y => key x ≠ key y := hs.imp fun h => h.ne
  have hinj : ∀ a ∈ l', ∀ b ∈ l', key a = key b → a = b := by
    intro a ha b hb hab
    by_contra hne'
    exact hne.forall ha hb hne' hab
  have hperm : (l.insertionSort (fun x y => key x ≤ key y)).Perm l' :=
    (List.perm_insertionSort _ l).trans hp.symm
  refine List.Perm.eq_of_pairwise ?_ (List.pairwise_insertionSort _ l)
    (hs.imp fun h => h.le) hperm
  intro a b ha hb h1 h2
  exact hinj a (hperm.subset ha) b hb (le_antisymm h1 h2)

/-- The word of two chords on one circle: the names of the chords along any rearrangement of
the four feet in which the coordinates increase strictly. -/
theorem endpointWords_two_eq (e : Fin 2 → Bool → Fin 1 × ℝ) (c : Fin 1)
    {l : List (Fin 2 × Bool)}
    (hp : l.Perm [((0 : Fin 2), false), (0, true), (1, false), (1, true)])
    (hs : l.Pairwise fun x y => (e x.1 x.2).2 < (e y.1 y.2).2) :
    endpointWords e c = l.map fun x => (x.1 : ℕ) := by
  unfold endpointWords
  have h : ∀ x : Fin 2 × Bool, decide ((e x.1 x.2).1 = c) = true := by
    intro x
    simp [Subsingleton.elim (e x.1 x.2).1 c]
  have h2 : (((List.finRange 2).flatMap fun j => [(j, false), (j, true)]).filter
      fun x => (e x.1 x.2).1 = c) = [((0 : Fin 2), false), (0, true), (1, false), (1, true)] := by
    simp [List.finRange, h]
  rw [h2, insertionSort_eq_of_perm_of_pairwise_lt (fun x : Fin 2 × Bool => (e x.1 x.2).2) hp hs]

/-- The Gauss codes `0 0 1 1` and `0 1 0 1` on one circle give different diagrams. -/
theorem codes_0011_ne_codes_0101 :
    codes (k := 1) ![[0, 0, 1, 1]] ≠ codes ![[0, 1, 0, 1]] := by
  decide

/-- The Gauss codes `0 1 1 0` and `0 1 0 1` on one circle give different diagrams. -/
theorem codes_0110_ne_codes_0101 :
    codes (k := 1) ![[0, 1, 1, 0]] ≠ codes ![[0, 1, 0, 1]] := by
  decide

/-- The Gauss codes `1 0 0 1` and `0 1 0 1` on one circle give different diagrams. -/
theorem codes_1001_ne_codes_0101 :
    codes (k := 1) ![[1, 0, 0, 1]] ≠ codes ![[0, 1, 0, 1]] := by
  decide

/-- The Gauss codes `1 0 1 0` and `0 1 0 1` on one circle give the same diagram. -/
theorem codes_1010_eq_codes_0101 :
    codes (k := 1) ![[1, 0, 1, 0]] = codes ![[0, 1, 0, 1]] := by
  decide

/-- The Gauss codes `1 1 0 0` and `0 1 0 1` on one circle give different diagrams. -/
theorem codes_1100_ne_codes_0101 :
    codes (k := 1) ![[1, 1, 0, 0]] ≠ codes ![[0, 1, 0, 1]] := by
  decide

/-- The diagram of two chords on one circle is the diagram with Gauss code `0 1 0 1` exactly
when the feet of the two chords alternate along the circle. -/
theorem ofEndpoints_two_eq_cross_iff (e : Fin 2 → Bool → Fin 1 × ℝ)
    (h : IsCode (k := 1) ![[0, 1, 0, 1]])
    (h0 : (e 0 false).2 < (e 0 true).2) (h1 : (e 1 false).2 < (e 1 true).2)
    (hne : ∀ b b', (e 0 b).2 ≠ (e 1 b').2) :
    ofEndpoints e = OnCircles.mk ![[0, 1, 0, 1]] h ↔
      ((e 0 false).2 < (e 1 false).2 ∧ (e 1 false).2 < (e 0 true).2 ∧
        (e 0 true).2 < (e 1 true).2) ∨
      ((e 1 false).2 < (e 0 false).2 ∧ (e 0 false).2 < (e 1 true).2 ∧
        (e 1 true).2 < (e 0 true).2) := by
  have key : ∀ l : List (Fin 2 × Bool),
      l.Perm [((0 : Fin 2), false), (0, true), (1, false), (1, true)] →
      (l.Pairwise fun x y => (e x.1 x.2).2 < (e y.1 y.2).2) →
      (ofEndpoints e = OnCircles.mk ![[0, 1, 0, 1]] h ↔
        codes (k := 1) ![l.map fun x => (x.1 : ℕ)] = codes ![[0, 1, 0, 1]]) := by
    intro l hp hs
    have hw : endpointWords e = ![l.map fun x => (x.1 : ℕ)] := by
      funext c
      rw [endpointWords_two_eq e c hp hs]
      simp
    rw [← hw]
    exact Subtype.mk_eq_mk
  rcases lt_or_gt_of_ne (hne false false) with hab | hab
  · rcases lt_or_gt_of_ne (hne true false) with ha'b | ha'b
    · -- a < a' < b < b'
      rw [key [(0, false), (0, true), (1, false), (1, true)] (by decide)
        (by simp [h0, h1, hab, ha'b, ha'b.trans h1, hab.trans h1])]
      simp [codes_0011_ne_codes_0101, not_lt.2 ha'b.le, not_lt.2 hab.le]
    · rcases lt_or_gt_of_ne (hne true true) with ha'b' | ha'b'
      · -- a < b < a' < b'
        rw [key [(0, false), (1, false), (0, true), (1, true)] (by decide)
          (by simp [h0, h1, hab, ha'b, ha'b', hab.trans h1])]
        simp [hab, ha'b, ha'b']
      · -- a < b < b' < a'
        rw [key [(0, false), (1, false), (1, true), (0, true)] (by decide)
          (by simp [h0, h1, hab, ha'b, ha'b', hab.trans h1])]
        simp [codes_0110_ne_codes_0101, not_lt.2 ha'b'.le, not_lt.2 hab.le]
  · rcases lt_or_gt_of_ne (hne false true) with hab' | hab'
    · rcases lt_or_gt_of_ne (hne true true) with ha'b' | ha'b'
      · -- b < a < a' < b'
        rw [key [(1, false), (0, false), (0, true), (1, true)] (by decide)
          (by simp [h0, h1, hab, hab', ha'b', hab.trans h0])]
        simp [codes_1001_ne_codes_0101, not_lt.2 ha'b'.le, not_lt.2 hab.le]
      · -- b < a < b' < a'
        rw [key [(1, false), (0, false), (1, true), (0, true)] (by decide)
          (by simp [h0, h1, hab, hab', ha'b', hab.trans h0])]
        simp [codes_1010_eq_codes_0101, hab, hab', ha'b']
    · -- b < b' < a < a'
      rw [key [(1, false), (1, true), (0, false), (0, true)] (by decide)
        (by simp [h0, h1, hab, hab', hab'.trans h0, hab.trans h0])]
      simp [codes_1100_ne_codes_0101, not_lt.2 hab'.le, not_lt.2 hab.le]

end ChordDiagram
