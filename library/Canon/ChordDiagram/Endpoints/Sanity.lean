/-
Tests for the chord diagram of a configuration of chords.
-/
import Canon.ChordDiagram.Endpoints
import Canon.Lemmas.ChordDiagram.Endpoints
import Canon.Lemmas.ChordDiagram.Order

/-!
# Tests for the chord diagram of a configuration of chords

The chord diagram of a configuration of chords on circles should be a chord diagram in the sense
of the sources: a set of unordered pairs of distinct points of oriented circles, up to orientation
preserving changes of coordinate. The tests check this for `ChordDiagram.ofEndpoints`.

* Values: no chord, one chord, two chords on one circle (crossing, one after the other, nested),
  a diagram of order four and its mirror
  image, chords on and between two circles.
* The number of chords is the order of the diagram.
* Invariance: under strictly increasing reparametrizations of the circles
  (`ofEndpoints_strictMono`), under the choice of the base point of each circle
  (`ofEndpoints_toIcoMod`), under renumbering the chords and exchanging the two feet of a chord
  (`ofEndpoints_relabel`).
* The orientation matters (`ofEndpoints_chiral_ne_mirror`), and so does the cyclic order of the
  feet (`ofEndpoints_cross_ne_parallel`, `ofEndpoints_two_circles_ne`).
* Every chord diagram is the diagram of a configuration with distinct feet
  (`exists_ofEndpoints_eq`).
* Coinciding feet, which the sources exclude: they are read in the order of the list of feet,
  chord by chord, first foot first (`ofEndpoints_add_rank`, `ofEndpoints_const`), and there the
  numbering of the chords matters (`ofEndpoints_coinciding_feet_ne`).
-/

namespace ChordDiagram
namespace EndpointsSanity

variable {k m : ℕ}

/-! ### Insertion sort -/

/-- Insertion sort only looks at the truth values of the relation on the members of the list. -/
theorem insertionSort_congr {α : Type*} {r s : α → α → Prop} [DecidableRel r]
    [DecidableRel s] (l : List α) (h : ∀ a ∈ l, ∀ b ∈ l, r a b ↔ s a b) :
    l.insertionSort r = l.insertionSort s := by
  have h1 := List.map_insertionSort r s id l h
  simpa using h1

/-- Inserting an element that comes after all the members of a first block. -/
theorem orderedInsert_append_left {α : Type*} (r : α → α → Prop) [DecidableRel r] (a : α)
    (A B : List α) (h : ∀ x ∈ A, ¬ r a x) :
    (A ++ B).orderedInsert r a = A ++ B.orderedInsert r a := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    rw [List.cons_append, List.orderedInsert_of_not_le _ _ (h x List.mem_cons_self),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.cons_append]

/-- Inserting an element that comes before all the members of a second block. -/
theorem orderedInsert_append_right {α : Type*} (r : α → α → Prop) [DecidableRel r] (a : α)
    (A B : List α) (h : ∀ b ∈ B, r a b) :
    (A ++ B).orderedInsert r a = A.orderedInsert r a ++ B := by
  induction A with
  | nil =>
    cases B with
    | nil => rfl
    | cons b B =>
      rw [List.nil_append, List.orderedInsert_cons_of_le _ _ (h b List.mem_cons_self)]
      rfl
  | cons x A ih =>
    by_cases hx : r a x
    · rw [List.cons_append, List.orderedInsert_cons_of_le _ _ hx,
        List.orderedInsert_cons_of_le _ _ hx]
      rfl
    · rw [List.cons_append, List.orderedInsert_of_not_le _ _ hx,
        List.orderedInsert_of_not_le _ _ hx, ih, List.cons_append]

/-- If every member of a list on which `p` fails comes strictly before every member on which `p`
holds, then sorting the list amounts to sorting the two kinds of members separately. -/
theorem insertionSort_eq_append {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (p : α → Bool) (l : List α)
    (h : ∀ a ∈ l, ∀ b ∈ l, p a = false → p b = true → r a b ∧ ¬ r b a) :
    l.insertionSort r =
      (l.filter fun x => !p x).insertionSort r ++ (l.filter p).insertionSort r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rw [List.insertionSort_cons, ih']
    cases hpa : p a
    · rw [List.filter_cons_of_pos (by simp [hpa]), List.filter_cons_of_neg (by simp [hpa]),
        List.insertionSort_cons]
      refine orderedInsert_append_right r a _ _ fun b hb => ?_
      rw [List.mem_insertionSort, List.mem_filter] at hb
      exact (h a List.mem_cons_self b (List.mem_cons_of_mem _ hb.1) hpa hb.2).1
    · rw [List.filter_cons_of_neg (by simp [hpa]), List.filter_cons_of_pos (by simp [hpa]),
        List.insertionSort_cons]
      refine orderedInsert_append_left r a _ _ fun x hx => ?_
      rw [List.mem_insertionSort, List.mem_filter] at hx
      exact (h x (List.mem_cons_of_mem _ hx.1) a List.mem_cons_self (by simpa using hx.2) hpa).2

/-! ### The diagram depends only on the order of the feet along each circle -/

/-- Two configurations whose feet lie on the same circles and come in the same order along each
circle have the same words. -/
theorem endpointWords_congr {e e' : Fin m → Bool → Fin k × ℝ}
    (h1 : ∀ j s, (e j s).1 = (e' j s).1)
    (h2 : ∀ j s j' s', (e j s).1 = (e j' s').1 →
      ((e j s).2 ≤ (e j' s').2 ↔ (e' j s).2 ≤ (e' j' s').2)) (c : Fin k) :
    endpointWords e c = endpointWords e' c := by
  unfold endpointWords
  have hf : (fun x : Fin m × Bool => decide ((e x.1 x.2).1 = c)) =
      fun x => decide ((e' x.1 x.2).1 = c) := by
    funext x
    rw [h1]
  rw [hf]
  congr 1
  refine insertionSort_congr _ fun a ha b hb => ?_
  rw [List.mem_filter] at ha hb
  have ha' : (e' a.1 a.2).1 = c := by simpa using ha.2
  have hb' : (e' b.1 b.2).1 = c := by simpa using hb.2
  exact h2 a.1 a.2 b.1 b.2 (by rw [h1, h1, ha', hb'])

/-- The diagram of a configuration whose words are known. -/
theorem ofEndpoints_eq_mk {e : Fin m → Bool → Fin k × ℝ} {w : Fin k → List ℕ}
    (hw : IsCode w) (h : ∀ c, endpointWords e c = w c) : ofEndpoints e = OnCircles.mk w hw :=
  Subtype.ext (congrArg codes (funext h))

/-- Two configurations whose feet lie on the same circles and come in the same order along each
circle have the same chord diagram. -/
theorem ofEndpoints_congr {e e' : Fin m → Bool → Fin k × ℝ}
    (h1 : ∀ j s, (e j s).1 = (e' j s).1)
    (h2 : ∀ j s j' s', (e j s).1 = (e j' s').1 →
      ((e j s).2 ≤ (e j' s').2 ↔ (e' j s).2 ≤ (e' j' s').2)) :
    ofEndpoints e = ofEndpoints e' :=
  ofEndpoints_eq_mk _ fun c => endpointWords_congr h1 h2 c

/-- The chord diagram does not change when each circle is reparametrized by a strictly increasing
function: it is invariant under the orientation preserving changes of coordinate. -/
theorem ofEndpoints_strictMono (e : Fin m → Bool → Fin k × ℝ) (φ : Fin k → ℝ → ℝ)
    (hφ : ∀ c, StrictMono (φ c)) :
    ofEndpoints (fun j s => ((e j s).1, φ (e j s).1 (e j s).2)) = ofEndpoints e := by
  refine ofEndpoints_congr (fun _ _ => rfl) fun j s j' s' h => ?_
  have h' : (e j s).1 = (e j' s').1 := h
  show φ (e j s).1 (e j s).2 ≤ φ (e j' s').1 (e j' s').2 ↔ _
  rw [← h']
  exact (hφ _).le_iff_le

/-! ### The number of chords -/

/-- The chord diagram of a configuration of `m` chords has order `m`, also when feet coincide. -/
theorem order_ofEndpoints (e : Fin m → Bool → Fin k × ℝ) : (ofEndpoints e).order = m :=
  ChordDiagram.order_ofEndpoints e

/-! ### Values -/

/-- For feet with natural coordinates the words are found by sorting natural numbers. -/
theorem endpointWords_natCast (circ : Fin m → Bool → Fin k) (g : Fin m → Bool → ℕ)
    (c : Fin k) :
    endpointWords (fun j s => (circ j s, (g j s : ℝ))) c =
      ((((List.finRange m).flatMap fun j => [(j, false), (j, true)]).filter
        fun x => circ x.1 x.2 = c).insertionSort
          fun x y => g x.1 x.2 ≤ g y.1 y.2).map fun x => (x.1 : ℕ) := by
  unfold endpointWords
  congr 1
  exact insertionSort_congr _ fun a _ b _ => Nat.cast_le

/-- Without chords the diagram is the empty one. -/
theorem ofEndpoints_zero (e : Fin 0 → Bool → Fin k × ℝ) :
    ofEndpoints e = OnCircles.mk (fun _ => []) fun _ _ ha => (List.not_mem_nil ha).elim :=
  ofEndpoints_eq_mk _ fun c => by simp [endpointWords]

/-- One chord on one circle gives the only chord diagram of order one, wherever its feet are. -/
theorem ofEndpoints_one (e : Fin 1 → Bool → Fin 1 × ℝ) :
    ofEndpoints e = OnCircles.mk ![[0, 0]] (by decide) := by
  refine ofEndpoints_eq_mk _ fun c => ?_
  have hc : c = 0 := Subsingleton.elim _ _
  subst hc
  have hlen : (endpointWords e 0).length = 2 := by
    have h := sum_length_endpointWords e
    simpa using h
  have hall : ∀ a ∈ endpointWords e 0, a = 0 := by
    intro a ha
    unfold endpointWords at ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    simp
  have h2 : endpointWords e 0 = List.replicate 2 0 := List.eq_replicate_iff.2 ⟨hlen, hall⟩
  rw [h2]
  rfl

/-- Two chords on one circle with interlaced feet `a < b < c < d`, the first chord joining `a`
and `c`, the second one `b` and `d`: the diagram with two crossing chords. -/
theorem ofEndpoints_cross {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ofEndpoints (k := 1) (fun j s => (0, bif s then ![c, d] j else ![a, b] j)) =
      OnCircles.mk ![[0, 1, 0, 1]] (by decide) := by
  have h1 : ofEndpoints (k := 1) (fun j s => (0, bif s then ![c, d] j else ![a, b] j)) =
      ofEndpoints (k := 1)
        (fun j s => (0, ((bif s then ![2, 3] j else ![0, 1] j : ℕ) : ℝ))) := by
    refine ofEndpoints_congr (fun _ _ => rfl) fun j s j' s' _ => ?_
    fin_cases j <;> fin_cases j' <;> cases s <;> cases s' <;> simp <;>
      first | linarith | (constructor <;> intro <;> linarith)
  rw [h1]
  refine ofEndpoints_eq_mk _ fun i => ?_
  fin_cases i
  exact (endpointWords_natCast (fun _ _ => 0)
    (fun j s => bif s then ![2, 3] j else ![0, 1] j) 0).trans (by decide)

/-- Two chords on one circle, one after the other: for feet `a < b < c < d` the first chord joins
`a` and `b`, the second one `c` and `d`. The diagram with two parallel chords. -/
theorem ofEndpoints_parallel {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ofEndpoints (k := 1) (fun j s => (0, bif s then ![b, d] j else ![a, c] j)) =
      OnCircles.mk ![[0, 0, 1, 1]] (by decide) := by
  have h1 : ofEndpoints (k := 1) (fun j s => (0, bif s then ![b, d] j else ![a, c] j)) =
      ofEndpoints (k := 1)
        (fun j s => (0, ((bif s then ![1, 3] j else ![0, 2] j : ℕ) : ℝ))) := by
    refine ofEndpoints_congr (fun _ _ => rfl) fun j s j' s' _ => ?_
    fin_cases j <;> fin_cases j' <;> cases s <;> cases s' <;> simp <;>
      first | linarith | (constructor <;> intro <;> linarith)
  rw [h1]
  refine ofEndpoints_eq_mk _ fun i => ?_
  fin_cases i
  exact (endpointWords_natCast (fun _ _ => 0)
    (fun j s => bif s then ![1, 3] j else ![0, 2] j) 0).trans (by decide)

/-- Two nested chords on one circle: for feet `a < b < c < d` the first chord joins `a` and `d`,
the second one `b` and `c`. The words differ from those of two chords one after the other by a
rotation, and the diagram is the same. -/
theorem ofEndpoints_nested {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ofEndpoints (k := 1) (fun j s => (0, bif s then ![d, c] j else ![a, b] j)) =
      OnCircles.mk ![[0, 0, 1, 1]] (by decide) := by
  have h1 : ofEndpoints (k := 1) (fun j s => (0, bif s then ![d, c] j else ![a, b] j)) =
      ofEndpoints (k := 1)
        (fun j s => (0, ((bif s then ![3, 2] j else ![0, 1] j : ℕ) : ℝ))) := by
    refine ofEndpoints_congr (fun _ _ => rfl) fun j s j' s' _ => ?_
    fin_cases j <;> fin_cases j' <;> cases s <;> cases s' <;> simp <;>
      first | linarith | (constructor <;> intro <;> linarith)
  rw [h1]
  have h2 : ofEndpoints (k := 1)
      (fun j s => (0, ((bif s then ![3, 2] j else ![0, 1] j : ℕ) : ℝ))) =
      OnCircles.mk ![[0, 1, 1, 0]] (by decide) := by
    refine ofEndpoints_eq_mk _ fun i => ?_
    fin_cases i
    exact (endpointWords_natCast (fun _ _ => 0)
      (fun j s => bif s then ![3, 2] j else ![0, 1] j) 0).trans (by decide)
  rw [h2]
  decide

/-- Crossing chords and parallel chords give different diagrams: both elements of the set of
chord diagrams of order two on the circle arise. -/
theorem ofEndpoints_cross_ne_parallel {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ofEndpoints (k := 1) (fun j s => (0, bif s then ![c, d] j else ![a, b] j)) ≠
      ofEndpoints (k := 1) (fun j s => (0, bif s then ![b, d] j else ![a, c] j)) := by
  rw [ofEndpoints_cross hab hbc hcd, ofEndpoints_parallel hab hbc hcd]
  decide

/-- Four chords on one circle with the feet `0, …, 7`: the chords join `0` and `1`, `2` and `5`,
`3` and `7`, `4` and `6`. The feet are read in the direction of increasing coordinate. -/
theorem ofEndpoints_chiral :
    ofEndpoints (k := 1)
        (fun j s => (0, ((bif s then ![1, 5, 7, 6] j else ![0, 2, 3, 4] j : ℕ) : ℝ))) =
      OnCircles.mk ![[0, 0, 1, 2, 3, 1, 3, 2]] (by decide) := by
  refine ofEndpoints_eq_mk _ fun i => ?_
  fin_cases i
  exact (endpointWords_natCast (fun _ _ => 0)
    (fun j s => bif s then ![1, 5, 7, 6] j else ![0, 2, 3, 4] j) 0).trans (by decide)

/-- The same four chords with the circle run in the opposite direction, the foot `x` having the
new coordinate `7 - x`: the mirror image of the previous diagram. -/
theorem ofEndpoints_mirror :
    ofEndpoints (k := 1)
        (fun j s => (0, ((bif s then ![6, 2, 0, 1] j else ![7, 5, 4, 3] j : ℕ) : ℝ))) =
      OnCircles.mk ![[2, 3, 1, 3, 2, 1, 0, 0]] (by decide) := by
  refine ofEndpoints_eq_mk _ fun i => ?_
  fin_cases i
  exact (endpointWords_natCast (fun _ _ => 0)
    (fun j s => bif s then ![6, 2, 0, 1] j else ![7, 5, 4, 3] j) 0).trans (by decide)

/-- The orientation of the circle matters: reversing it can change the chord diagram. -/
theorem ofEndpoints_chiral_ne_mirror :
    ofEndpoints (k := 1)
        (fun j s => (0, ((bif s then ![1, 5, 7, 6] j else ![0, 2, 3, 4] j : ℕ) : ℝ))) ≠
      ofEndpoints (k := 1)
        (fun j s => (0, ((bif s then ![6, 2, 0, 1] j else ![7, 5, 4, 3] j : ℕ) : ℝ))) := by
  rw [ofEndpoints_chiral, ofEndpoints_mirror]
  decide

/-- One chord joining two circles, wherever its feet are. -/
theorem ofEndpoints_join (x y : ℝ) :
    ofEndpoints (k := 2) (fun (_ : Fin 1) s => (bif s then 1 else 0, bif s then y else x)) =
      OnCircles.mk ![[0], [0]] (by decide) := by
  refine ofEndpoints_eq_mk _ fun i => ?_
  fin_cases i <;> simp [endpointWords, List.finRange_succ]

/-- One chord with both feet on the second of two circles. -/
theorem ofEndpoints_second_circle (x y : ℝ) :
    ofEndpoints (k := 2) (fun (_ : Fin 1) s => (1, bif s then y else x)) =
      OnCircles.mk ![[], [0, 0]] (by decide) := by
  refine ofEndpoints_eq_mk _ fun i => ?_
  fin_cases i
  · simp [endpointWords, List.finRange_succ]
  · by_cases h : x ≤ y <;> simp [endpointWords, List.finRange_succ, h]

/-- The circles are numbered, and a chord between two circles is not a chord on one circle. -/
theorem ofEndpoints_join_ne_second_circle (x y x' y' : ℝ) :
    ofEndpoints (k := 2) (fun (_ : Fin 1) s => (bif s then 1 else 0, bif s then y else x)) ≠
      ofEndpoints (k := 2) (fun (_ : Fin 1) s => (1, bif s then y' else x')) := by
  rw [ofEndpoints_join, ofEndpoints_second_circle]
  decide

/-- Three chords joining two circles, with the feet `0`, `1`, `2` in the same order on both: the
second circle is read in the direction of increasing coordinate as well. -/
theorem ofEndpoints_two_circles :
    ofEndpoints (k := 2) (fun (j : Fin 3) s => (bif s then 1 else 0, ((j : ℕ) : ℝ))) =
      OnCircles.mk ![[0, 1, 2], [0, 1, 2]] (by decide) := by
  refine ofEndpoints_eq_mk _ fun i => ?_
  have h := endpointWords_natCast (m := 3) (fun _ s => (bif s then 1 else 0 : Fin 2)) fun j _ => j
  fin_cases i
  exacts [(h 0).trans (by decide), (h 1).trans (by decide)]

/-- Three chords joining two circles, with feet `0, 1, 2` on the first circle: the diagram
depends on the cyclic order of their feet on the second circle. -/
theorem ofEndpoints_two_circles_ne :
    ofEndpoints (k := 2)
        (fun j s =>
          (bif s then 1 else 0, ((bif s then ![0, 1, 2] j else ![0, 1, 2] j : ℕ) : ℝ)))
      ≠ ofEndpoints (k := 2)
        (fun j s =>
          (bif s then 1 else 0, ((bif s then ![0, 2, 1] j else ![0, 1, 2] j : ℕ) : ℝ)))
      := by
  have h1 : ofEndpoints (k := 2)
      (fun j s => (bif s then 1 else 0, ((bif s then ![0, 1, 2] j else ![0, 1, 2] j : ℕ) : ℝ)))
      = OnCircles.mk ![[0, 1, 2], [0, 1, 2]] (by decide) := by
    refine ofEndpoints_eq_mk _ fun i => ?_
    fin_cases i
    · exact (endpointWords_natCast (fun _ s => bif s then 1 else 0)
        (fun j s => bif s then ![0, 1, 2] j else ![0, 1, 2] j) 0).trans (by decide)
    · exact (endpointWords_natCast (fun _ s => bif s then 1 else 0)
        (fun j s => bif s then ![0, 1, 2] j else ![0, 1, 2] j) 1).trans (by decide)
  have h2 : ofEndpoints (k := 2)
      (fun j s => (bif s then 1 else 0, ((bif s then ![0, 2, 1] j else ![0, 1, 2] j : ℕ) : ℝ)))
      = OnCircles.mk ![[0, 1, 2], [0, 2, 1]] (by decide) := by
    refine ofEndpoints_eq_mk _ fun i => ?_
    fin_cases i
    · exact (endpointWords_natCast (fun _ s => bif s then 1 else 0)
        (fun j s => bif s then ![0, 2, 1] j else ![0, 1, 2] j) 0).trans (by decide)
    · exact (endpointWords_natCast (fun _ s => bif s then 1 else 0)
        (fun j s => bif s then ![0, 2, 1] j else ![0, 1, 2] j) 1).trans (by decide)
  rw [h1, h2]
  decide

/-! ### The base point of a circle -/

/-- Cutting a circle of length `T` at another point: if the feet of `e` on the circle `c` have
coordinates in `[0, T)`, and `e'` has the same feet with the coordinates below `σ` increased by
`T` (and all coordinates shifted by a constant `d`), then the word of `e'` on `c` is a rotation of
the word of `e`. -/
theorem isRotated_endpointWords {e e' : Fin m → Bool → Fin k × ℝ}
    (h1 : ∀ j s, (e j s).1 = (e' j s).1) (c : Fin k) {σ T d : ℝ}
    (hlo : ∀ j s, (e j s).1 = c → 0 ≤ (e j s).2)
    (hhi : ∀ j s, (e j s).1 = c → (e j s).2 < T)
    (h2 : ∀ j s, (e j s).1 = c →
      (e' j s).2 = (if (e j s).2 < σ then (e j s).2 + T else (e j s).2) + d) :
    endpointWords e c ~r endpointWords e' c := by
  unfold endpointWords
  have hf : (fun x : Fin m × Bool => decide ((e' x.1 x.2).1 = c)) =
      fun x => decide ((e x.1 x.2).1 = c) := by
    funext x
    rw [h1]
  rw [hf]
  set L := ((List.finRange m).flatMap fun j => [(j, false), (j, true)]).filter
    fun x : Fin m × Bool => decide ((e x.1 x.2).1 = c) with hL
  have hmem : ∀ x ∈ L, (e x.1 x.2).1 = c := by
    intro x hx
    rw [hL, List.mem_filter] at hx
    simpa using hx.2
  set p : Fin m × Bool → Bool := fun x => decide ((e x.1 x.2).2 < σ) with hp
  have hpt : ∀ x, p x = true ↔ (e x.1 x.2).2 < σ := fun x => by simp [hp]
  have hpf : ∀ x, p x = false ↔ σ ≤ (e x.1 x.2).2 := fun x => by simp [hp]
  -- the word of `e`: the feet before the cut, then the others
  have hr : L.insertionSort (fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2) =
      (L.filter p).insertionSort (fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2) ++
        (L.filter fun x => !p x).insertionSort (fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2) := by
    have h := insertionSort_eq_append (fun x y : Fin m × Bool => (e x.1 x.2).2 ≤ (e y.1 y.2).2)
      (fun x => !p x) L (fun a _ b _ ha hb => by
        have ha' : (e a.1 a.2).2 < σ := (hpt a).1 (by simpa using ha)
        have hb' : σ ≤ (e b.1 b.2).2 := (hpf b).1 (by simpa using hb)
        exact ⟨by linarith, by linarith⟩)
    simpa using h
  -- the word of `e'`: the others first, then the feet before the cut
  have hs : L.insertionSort (fun x y => (e' x.1 x.2).2 ≤ (e' y.1 y.2).2) =
      (L.filter fun x => !p x).insertionSort (fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2) ++
        (L.filter p).insertionSort (fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2) := by
    have h := insertionSort_eq_append (fun x y : Fin m × Bool => (e' x.1 x.2).2 ≤ (e' y.1 y.2).2)
      p L (fun a ha b hb hpa hpb => by
        have ha' : σ ≤ (e a.1 a.2).2 := (hpf a).1 hpa
        have hb' : (e b.1 b.2).2 < σ := (hpt b).1 hpb
        have e1 := h2 a.1 a.2 (hmem a ha)
        have e2 := h2 b.1 b.2 (hmem b hb)
        rw [if_neg (not_lt.2 ha')] at e1
        rw [if_pos hb'] at e2
        have h3 := hhi a.1 a.2 (hmem a ha)
        have h4 := hlo b.1 b.2 (hmem b hb)
        exact ⟨by linarith, by linarith⟩)
    rw [h]
    congr 1
    · refine insertionSort_congr _ fun a ha b hb => ?_
      rw [List.mem_filter] at ha hb
      have e1 := h2 a.1 a.2 (hmem a ha.1)
      have e2 := h2 b.1 b.2 (hmem b hb.1)
      rw [if_neg (not_lt.2 ((hpf a).1 (by simpa using ha.2)))] at e1
      rw [if_neg (not_lt.2 ((hpf b).1 (by simpa using hb.2)))] at e2
      rw [e1, e2]
      exact add_le_add_iff_right d
    · refine insertionSort_congr _ fun a ha b hb => ?_
      rw [List.mem_filter] at ha hb
      have e1 := h2 a.1 a.2 (hmem a ha.1)
      have e2 := h2 b.1 b.2 (hmem b hb.1)
      rw [if_pos ((hpt a).1 ha.2)] at e1
      rw [if_pos ((hpt b).1 hb.2)] at e2
      rw [e1, e2]
      constructor <;> intro h5 <;> linarith
  rw [hr, hs]
  exact List.isRotated_append.map _

/-- The representative of a real number modulo `T` in the window of length `T` that starts at a
point `σ` of `[0, T)`, in terms of its representative in `[0, T)`. -/
theorem toIcoMod_eq_ite {T : ℝ} (hT : 0 < T) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < T) (y : ℝ) :
    toIcoMod hT σ y =
      if toIcoMod hT 0 y < σ then toIcoMod hT 0 y + T else toIcoMod hT 0 y := by
  have hm := toIcoMod_mem_Ico' hT y
  have hy := toIcoMod_add_toIcoDiv_zsmul hT 0 y
  rw [toIcoMod_eq_iff]
  split_ifs with h
  · refine ⟨⟨by linarith [hm.1], by linarith⟩, toIcoDiv hT 0 y - 1, ?_⟩
    rw [sub_smul, one_smul]
    linarith
  · exact ⟨⟨not_lt.1 h, by linarith [hm.2]⟩, toIcoDiv hT 0 y, hy.symm⟩

/-- **The base point of each circle is irrelevant.** Let the circles have length `T` and let the
feet be given by arbitrary real coordinates, read modulo `T`. Choosing on every circle `c` the
representatives of the coordinates in the window `[s c, s c + T)` gives the same chord diagram
for every choice of the starting points `s c`: the diagram depends only on the cyclic order of
the feet. -/
theorem ofEndpoints_toIcoMod {T : ℝ} (hT : 0 < T) (e : Fin m → Bool → Fin k × ℝ)
    (s : Fin k → ℝ) :
    ofEndpoints (fun j b => ((e j b).1, toIcoMod hT (s (e j b).1) (e j b).2)) =
      ofEndpoints (fun j b => ((e j b).1, toIcoMod hT 0 (e j b).2)) := by
  unfold ofEndpoints
  refine OnCircles.mk_eq_of_isRotated _ _ fun c => ?_
  refine isRotated_endpointWords (e := fun j b => ((e j b).1, toIcoMod hT 0 (e j b).2))
    (e' := fun j b => ((e j b).1, toIcoMod hT (s (e j b).1) (e j b).2)) (fun _ _ => rfl) c
    (σ := toIcoMod hT 0 (s c)) (T := T) (d := toIcoDiv hT 0 (s c) • T)
    (fun j b _ => (toIcoMod_mem_Ico' hT _).1) (fun j b _ => (toIcoMod_mem_Ico' hT _).2)
    fun j b hjb => ?_
  have hjb' : (e j b).1 = c := hjb
  show toIcoMod hT (s (e j b).1) (e j b).2 = _
  rw [hjb', ← toIcoMod_eq_ite hT (toIcoMod_mem_Ico' hT (s c)).1 (toIcoMod_mem_Ico' hT (s c)).2,
    ← toIcoMod_add_zsmul', toIcoMod_add_toIcoDiv_zsmul]

/-! ### The numbering of the chords and the order of the two feet of a chord -/

/-- Renaming the chords by a permutation `σ` and exchanging the two feet of some chords changes
the words of a configuration with pairwise distinct feet only by the renaming of the letters. -/
theorem endpointWords_relabel (e : Fin m → Bool → Fin k × ℝ)
    (hinj : ∀ j s j' s', e j s = e j' s' → j = j' ∧ s = s')
    (σ : Equiv.Perm (Fin m)) (f : Fin m → Bool) (c : Fin k) :
    endpointWords e c =
      (endpointWords (fun j s => e (σ j) (xor (f j) s)) c).map
        fun n => if h : n < m then (σ ⟨n, h⟩ : ℕ) else n := by
  set Φ : Fin m × Bool → Fin m × Bool := fun x => (σ x.1, xor (f x.1) x.2) with hΦ
  have hΦinj : Function.Injective Φ := by
    rintro ⟨j, s⟩ ⟨j', s'⟩ h
    have h1 : σ j = σ j' := congrArg Prod.fst h
    have h2 : xor (f j) s = xor (f j') s' := congrArg Prod.snd h
    have h3 : j = j' := σ.injective h1
    subst h3
    have h4 : s = s' := by
      revert h2
      cases f j <;> cases s <;> cases s' <;> simp
    rw [h4]
  have hΦsurj : Function.Surjective Φ := by
    rintro ⟨j, s⟩
    refine ⟨(σ.symm j, xor (f (σ.symm j)) s), ?_⟩
    simp only [hΦ, Equiv.apply_symm_apply]
    congr 1
    cases f (σ.symm j) <;> cases s <;> rfl
  set F := (List.finRange m).flatMap fun j : Fin m => [(j, false), (j, true)] with hF
  have hperm : List.Perm (F.map Φ) F := by
    rw [List.perm_ext_iff_of_nodup ((nodup_allFeet).map hΦinj) nodup_allFeet]
    intro x
    refine ⟨fun _ => mem_allFeet x, fun _ => ?_⟩
    obtain ⟨y, rfl⟩ := hΦsurj x
    exact List.mem_map_of_mem (mem_allFeet y)
  unfold endpointWords
  rw [List.map_map]
  set r : Fin m × Bool → Fin m × Bool → Prop := fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2
    with hr
  have htot : Std.Total r := ⟨fun a b => le_total _ _⟩
  have htrans : IsTrans (Fin m × Bool) r := ⟨fun a b c hab hbc => le_trans hab hbc⟩
  set L' := F.filter fun x : Fin m × Bool => decide ((e (σ x.1) (xor (f x.1) x.2)).1 = c)
    with hL'
  have H1 : (L'.insertionSort fun x y : Fin m × Bool =>
      (e (σ x.1) (xor (f x.1) x.2)).2 ≤ (e (σ y.1) (xor (f y.1) y.2)).2).map Φ =
      (L'.map Φ).insertionSort r :=
    List.map_insertionSort _ r Φ L' fun _ _ _ _ => Iff.rfl
  have H2 : List.Perm (L'.map Φ)
      (F.filter fun x : Fin m × Bool => decide ((e x.1 x.2).1 = c)) := by
    have h1 : L'.map Φ =
        (F.map Φ).filter fun x : Fin m × Bool => decide ((e x.1 x.2).1 = c) := by
      rw [List.filter_map]
      rfl
    rw [h1]
    exact hperm.filter _
  have H3 : (L'.map Φ).insertionSort r =
      (F.filter fun x : Fin m × Bool => decide ((e x.1 x.2).1 = c)).insertionSort r := by
    refine List.Perm.eq_of_pairwise (fun a b ha hb hab hba => ?_)
      (List.pairwise_insertionSort r _) (List.pairwise_insertionSort r _)
      (((List.perm_insertionSort r _).trans H2).trans (List.perm_insertionSort r _).symm)
    rw [List.mem_insertionSort] at ha hb
    have ha' : (e a.1 a.2).1 = c := by
      have := (H2.mem_iff.1 ha)
      rw [List.mem_filter] at this
      simpa using this.2
    have hb' : (e b.1 b.2).1 = c := by
      rw [List.mem_filter] at hb
      simpa using hb.2
    have hkey : (e a.1 a.2).2 = (e b.1 b.2).2 := le_antisymm hab hba
    have := hinj a.1 a.2 b.1 b.2 (Prod.ext (ha'.trans hb'.symm) hkey)
    exact Prod.ext this.1 this.2
  have H4 : ((fun n => if h : n < m then (σ ⟨n, h⟩ : ℕ) else n) ∘ fun x : Fin m × Bool =>
      (x.1 : ℕ)) = (fun x : Fin m × Bool => (x.1 : ℕ)) ∘ Φ := by
    funext x
    simp [hΦ]
  rw [H4, ← List.map_map, H1, H3]

/-- **The numbering of the chords and the order of the two feet of a chord are irrelevant.** For
a configuration with pairwise distinct feet, renaming the chords by a permutation and exchanging
the two feet of some chords does not change the chord diagram. -/
theorem ofEndpoints_relabel (e : Fin m → Bool → Fin k × ℝ)
    (hinj : ∀ j s j' s', e j s = e j' s' → j = j' ∧ s = s')
    (σ : Equiv.Perm (Fin m)) (f : Fin m → Bool) :
    ofEndpoints (fun j s => e (σ j) (xor (f j) s)) = ofEndpoints e := by
  have hw' := isCode_endpointWords fun j s => e (σ j) (xor (f j) s)
  have hlt : ∀ x ∈ flat (endpointWords fun j s => e (σ j) (xor (f j) s)), x < m := by
    intro x hx
    obtain ⟨c, hc⟩ := mem_flat.1 hx
    unfold endpointWords at hc
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hc
    exact y.1.2
  have hginj : ∀ a ∈ flat (endpointWords fun j s => e (σ j) (xor (f j) s)),
      ∀ b ∈ flat (endpointWords fun j s => e (σ j) (xor (f j) s)),
      (fun n => if h : n < m then (σ ⟨n, h⟩ : ℕ) else n) a =
        (fun n => if h : n < m then (σ ⟨n, h⟩ : ℕ) else n) b → a = b := by
    intro a ha b hb hab
    have ha' := hlt a ha
    have hb' := hlt b hb
    simp only [dif_pos ha', dif_pos hb'] at hab
    exact congrArg Fin.val (σ.injective (Fin.ext hab))
  have h1 := OnCircles.mk_map hw' _ hginj
  have h2 : ofEndpoints e = OnCircles.mk _ (hw'.map _ hginj) :=
    ofEndpoints_eq_mk _ fun c => endpointWords_relabel e hinj σ f c
  rw [h2, h1]
  rfl

/-- Exchanging the two feet of every chord of a configuration with pairwise distinct feet does
not change the chord diagram: a chord is an unordered pair of points. -/
theorem ofEndpoints_swap_feet (e : Fin m → Bool → Fin k × ℝ)
    (hinj : ∀ j s j' s', e j s = e j' s' → j = j' ∧ s = s') :
    ofEndpoints (fun j s => e j (!s)) = ofEndpoints e := by
  have h := ofEndpoints_relabel e hinj 1 fun _ => true
  simpa using h

/-! ### Every chord diagram arises -/

/-- **Every chord diagram is the diagram of a configuration of chords**: for every chord diagram
`D` on `k` circles there are a number `m` and `m` chords with pairwise distinct feet, with
coordinates in `[0, 2π)`, whose chord diagram is `D`. -/
theorem exists_ofEndpoints_eq (D : OnCircles k) :
    ∃ (m : ℕ) (e : Fin m → Bool → Fin k × ℝ),
      (∀ j s, (e j s).2 ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (∀ j s j' s', e j s = e j' s' → j = j' ∧ s = s') ∧ ofEndpoints e = D :=
  ChordDiagram.exists_ofEndpoints_eq D

/-- The number of chords of a configuration with a given chord diagram is the order of the
diagram. -/
theorem eq_order_of_ofEndpoints_eq {D : OnCircles k} {e : Fin m → Bool → Fin k × ℝ}
    (h : ofEndpoints e = D) : m = D.order := by
  rw [← h, ChordDiagram.order_ofEndpoints]

/-! ### Coinciding feet -/

/-- The rank `2 j + s` of the foot `s` of the chord `j` increases strictly along the list of all
feet. -/
theorem pairwise_rank_allFeet :
    ((List.finRange m).flatMap fun j => [(j, false), (j, true)]).Pairwise
      fun x y => 2 * (x.1 : ℕ) + (bif x.2 then 1 else 0) <
        2 * (y.1 : ℕ) + (bif y.2 then 1 else 0) := by
  rw [List.pairwise_flatMap]
  refine ⟨fun j _ => by simp, ?_⟩
  refine (List.pairwise_lt_finRange m).imp ?_
  intro j j' hjj' x hx y hy
  have h : (j : ℕ) < (j' : ℕ) := hjj'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp <;> omega

/-- Insertion sort is stable: if the members of a list have strictly increasing ranks `ρ`, then
after sorting by a key `f` the members come by increasing key, and members with equal keys by
increasing rank. -/
theorem pairwise_insertionSort_of_pairwise_rank {α : Type*} (f : α → ℝ) (ρ : α → ℕ)
    (l : List α) (h : l.Pairwise fun x y => ρ x < ρ y) :
    (l.insertionSort fun x y => f x ≤ f y).Pairwise
      fun x y => f x < f y ∨ (f x = f y ∧ ρ x ≤ ρ y) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [List.insertionSort_cons]
    have key : ∀ L : List α, (∀ y ∈ L, ρ a < ρ y) →
        L.Pairwise (fun x y => f x < f y ∨ (f x = f y ∧ ρ x ≤ ρ y)) →
        (L.orderedInsert (fun x y => f x ≤ f y) a).Pairwise
          fun x y => f x < f y ∨ (f x = f y ∧ ρ x ≤ ρ y) := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons b L ihL =>
        intro hρ hL
        rw [List.pairwise_cons] at hL
        by_cases hab : f a ≤ f b
        · rw [List.orderedInsert_cons_of_le (fun x y => f x ≤ f y) L hab, List.pairwise_cons]
          refine ⟨fun y hy => ?_, List.pairwise_cons.2 hL⟩
          have hay : f a ≤ f y := by
            rcases List.mem_cons.1 hy with rfl | hy'
            · exact hab
            · rcases hL.1 y hy' with h1 | h1
              · exact hab.trans h1.le
              · exact hab.trans h1.1.le
          rcases hay.lt_or_eq with h1 | h1
          · exact Or.inl h1
          · exact Or.inr ⟨h1, (hρ y hy).le⟩
        · rw [List.orderedInsert_of_not_le (fun x y => f x ≤ f y) L hab, List.pairwise_cons]
          refine ⟨fun y hy => ?_,
            ihL (fun y hy => hρ y (List.mem_cons_of_mem _ hy)) hL.2⟩
          rcases (List.mem_orderedInsert _).1 hy with rfl | hy'
          · exact Or.inl (not_le.1 hab)
          · exact hL.1 y hy'
    exact key _ (fun y hy => h.1 y ((List.mem_insertionSort _).1 hy)) (ih h.2)

/-- The words of a configuration do not change when every foot is pushed forward by a small
multiple `ε` of its rank in the list of feet, as long as feet with smaller coordinates keep
smaller coordinates. -/
theorem endpointWords_add_rank (e : Fin m → Bool → Fin k × ℝ) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ j s j' s', (e j s).2 < (e j' s').2 →
      ε * (2 * m + 1) < (e j' s').2 - (e j s).2) (c : Fin k) :
    endpointWords
      (fun j s => ((e j s).1, (e j s).2 + ε * (2 * (j : ℝ) + bif s then 1 else 0))) c =
      endpointWords e c := by
  unfold endpointWords
  congr 1
  set l := ((List.finRange m).flatMap fun j => [(j, false), (j, true)]).filter
    fun x => (e x.1 x.2).1 = c with hl
  have hrank : ∀ x : Fin m × Bool,
      ((2 * (x.1 : ℕ) + (bif x.2 then 1 else 0) : ℕ) : ℝ) =
        2 * ((x.1 : ℕ) : ℝ) + bif x.2 then 1 else 0 := by
    intro x
    cases x.2 <;> simp
  have hrank_le : ∀ x : Fin m × Bool,
      2 * ((x.1 : ℕ) : ℝ) + (bif x.2 then 1 else 0) ≤ 2 * m + 1 := by
    intro x
    have h1 : ((x.1 : ℕ) : ℝ) < m := by exact_mod_cast x.1.2
    cases x.2 <;> simp
    linarith
  have hrank_nonneg : ∀ x : Fin m × Bool,
      (0 : ℝ) ≤ 2 * ((x.1 : ℕ) : ℝ) + (bif x.2 then 1 else 0) := by
    intro x
    have h1 : (0 : ℝ) ≤ ((x.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    cases x.2 <;> simp
    linarith
  refine List.Perm.eq_of_pairwise
    (le := fun x y : Fin m × Bool => (e x.1 x.2).2 < (e y.1 y.2).2 ∨
      ((e x.1 x.2).2 = (e y.1 y.2).2 ∧
        2 * (x.1 : ℕ) + (bif x.2 then 1 else 0) ≤ 2 * (y.1 : ℕ) + (bif y.2 then 1 else 0)))
    ?_ ?_ ?_ ?_
  · intro a b _ _ hab hba
    have h1 : 2 * (a.1 : ℕ) + (bif a.2 then 1 else 0) =
        2 * (b.1 : ℕ) + (bif b.2 then 1 else 0) := by
      rcases hab with h | h
      · rcases hba with h' | h'
        · exact absurd h (not_lt.2 h'.le)
        · exact absurd h (by rw [h'.1]; exact lt_irrefl _)
      · rcases hba with h' | h'
        · exact absurd h' (by rw [h.1]; exact lt_irrefl _)
        · exact le_antisymm h.2 h'.2
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    have h2 : (a1 : ℕ) = (b1 : ℕ) ∧ a2 = b2 := by
      cases a2 <;> cases b2 <;> simp at h1 ⊢ <;> omega
    exact Prod.ext (Fin.ext h2.1) h2.2
  · have : Std.Total fun x y : Fin m × Bool =>
        (e x.1 x.2).2 + ε * (2 * ((x.1 : ℕ) : ℝ) + bif x.2 then 1 else 0) ≤
          (e y.1 y.2).2 + ε * (2 * ((y.1 : ℕ) : ℝ) + bif y.2 then 1 else 0) :=
      ⟨fun _ _ => le_total _ _⟩
    have : IsTrans (Fin m × Bool) fun x y : Fin m × Bool =>
        (e x.1 x.2).2 + ε * (2 * ((x.1 : ℕ) : ℝ) + bif x.2 then 1 else 0) ≤
          (e y.1 y.2).2 + ε * (2 * ((y.1 : ℕ) : ℝ) + bif y.2 then 1 else 0) :=
      ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
    refine (List.pairwise_insertionSort (fun x y : Fin m × Bool =>
        (e x.1 x.2).2 + ε * (2 * ((x.1 : ℕ) : ℝ) + bif x.2 then 1 else 0) ≤
          (e y.1 y.2).2 + ε * (2 * ((y.1 : ℕ) : ℝ) + bif y.2 then 1 else 0)) l).imp ?_
    intro x y hxy
    rcases lt_trichotomy (e x.1 x.2).2 (e y.1 y.2).2 with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rw [h] at hxy
      have h3 := le_of_mul_le_mul_left (le_of_add_le_add_left hxy) hε
      rw [← hrank x, ← hrank y] at h3
      exact_mod_cast h3
    · exfalso
      have h1 := hsmall y.1 y.2 x.1 x.2 h
      have h2 := hrank_le y
      have h3 := hrank_nonneg x
      nlinarith
  · exact pairwise_insertionSort_of_pairwise_rank (fun x : Fin m × Bool => (e x.1 x.2).2)
      (fun x => 2 * (x.1 : ℕ) + (bif x.2 then 1 else 0)) l
      (pairwise_rank_allFeet.filter _)
  · exact (List.perm_insertionSort _ _).trans (List.perm_insertionSort _ _).symm

/-- **The rule for coinciding feet.** The sources take chords with pairwise distinct feet. Feet
with equal coordinates on one circle are read in the order of the list of feet, chord by chord,
the foot `false` of a chord before its foot `true`: for every configuration `e` and every small
enough `ε > 0`, pushing the foot `s` of the chord `j` forward by `ε` times its rank `2 j + s`
gives a configuration with pairwise distinct feet and the same chord diagram as `e`. -/
theorem ofEndpoints_add_rank (e : Fin m → Bool → Fin k × ℝ) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      (∀ j s j' s',
        ((e j s).1, (e j s).2 + ε * (2 * (j : ℝ) + bif s then 1 else 0)) =
          ((e j' s').1, (e j' s').2 + ε * (2 * (j' : ℝ) + bif s' then 1 else 0)) →
        j = j' ∧ s = s') ∧
      ofEndpoints
        (fun j s => ((e j s).1, (e j s).2 + ε * (2 * (j : ℝ) + bif s then 1 else 0))) =
        ofEndpoints e := by
  classical
  -- a positive lower bound for the gaps between distinct coordinates
  obtain ⟨γ, hγ, hgap⟩ : ∃ γ > 0, ∀ j s j' s', (e j s).2 < (e j' s').2 →
      γ ≤ (e j' s').2 - (e j s).2 := by
    let S : Finset ℝ := insert 1 ((Finset.univ.image
      fun p : (Fin m × Bool) × (Fin m × Bool) =>
        (e p.2.1 p.2.2).2 - (e p.1.1 p.1.2).2).filter fun x => 0 < x)
    have hS : S.Nonempty := Finset.insert_nonempty _ _
    refine ⟨S.min' hS, ?_, fun j s j' s' h => ?_⟩
    · rw [gt_iff_lt, Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact one_pos
      · exact (Finset.mem_filter.1 hy).2
    · refine Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨?_, ?_⟩))
      · exact Finset.mem_image.2 ⟨((j, s), (j', s')), Finset.mem_univ _, rfl⟩
      · linarith
  have hm : (0 : ℝ) < 2 * m + 1 := by positivity
  refine ⟨γ / (2 * m + 1), div_pos hγ hm, fun ε hε hεδ => ?_⟩
  have hsmall : ∀ j s j' s', (e j s).2 < (e j' s').2 →
      ε * (2 * m + 1) < (e j' s').2 - (e j s).2 := by
    intro j s j' s' h
    have h1 := (lt_div_iff₀ hm).1 hεδ
    exact h1.trans_le (hgap j s j' s' h)
  refine ⟨?_, ofEndpoints_eq_mk _ fun c => endpointWords_add_rank e hε hsmall c⟩
  intro j s j' s' h
  have h2 : (e j s).2 + ε * (2 * ((j : ℕ) : ℝ) + bif s then 1 else 0) =
      (e j' s').2 + ε * (2 * ((j' : ℕ) : ℝ) + bif s' then 1 else 0) := congrArg Prod.snd h
  have hle : ∀ (i : Fin m) (b : Bool),
      2 * ((i : ℕ) : ℝ) + (bif b then 1 else 0) ≤ 2 * m + 1 := by
    intro i b
    have h1 : ((i : ℕ) : ℝ) < m := by exact_mod_cast i.2
    cases b <;> simp
    linarith
  have hnn : ∀ (i : Fin m) (b : Bool),
      (0 : ℝ) ≤ 2 * ((i : ℕ) : ℝ) + (bif b then 1 else 0) := by
    intro i b
    have h1 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    cases b <;> simp
    linarith
  have hr : 2 * ((j : ℕ) : ℝ) + (bif s then 1 else 0) =
      2 * ((j' : ℕ) : ℝ) + (bif s' then 1 else 0) := by
    rcases lt_trichotomy (e j s).2 (e j' s').2 with h3 | h3 | h3
    · exfalso
      have h4 := hsmall j s j' s' h3
      have h5 := hle j s
      have h6 := hnn j' s'
      nlinarith
    · rw [h3] at h2
      exact mul_left_cancel₀ hε.ne' (add_left_cancel h2)
    · exfalso
      have h4 := hsmall j' s' j s h3
      have h5 := hle j' s'
      have h6 := hnn j s
      nlinarith
  have h7 : (j : ℕ) = (j' : ℕ) ∧ s = s' := by
    cases s <;> cases s' <;> simp at hr ⊢
    · exact_mod_cast hr
    · have h8 : 2 * (j : ℕ) = 2 * (j' : ℕ) + 1 := by exact_mod_cast hr
      omega
    · have h8 : 2 * (j : ℕ) + 1 = 2 * (j' : ℕ) := by exact_mod_cast hr
      omega
    · exact_mod_cast hr
  exact ⟨Fin.ext h7.1, h7.2⟩

/-- Two chords with all four feet at one point: the feet are read chord by chord. -/
theorem ofEndpoints_const_two (t : ℝ) :
    ofEndpoints (k := 1) (fun (_ : Fin 2) (_ : Bool) => (0, t)) =
      OnCircles.mk ![[0, 0, 1, 1]] (by decide) := by
  refine ofEndpoints_eq_mk _ fun c => ?_
  have hc : c = 0 := Subsingleton.elim _ _
  subst hc
  unfold endpointWords
  rw [List.Pairwise.insertionSort_eq (List.pairwise_of_forall fun _ _ => le_refl t)]
  simp only [decide_true, List.filter_true]
  decide

/-- All feet of `m` chords at one point of the circle `c`: the feet are read chord by chord, so
the word of `c` is `0 0 1 1 … (m - 1) (m - 1)`. -/
theorem ofEndpoints_const (c : Fin k) (t : ℝ) :
    ∃ hw, ofEndpoints (fun (_ : Fin m) (_ : Bool) => (c, t)) =
      OnCircles.mk
        (fun c' => if c' = c then (List.range m).flatMap fun j => [j, j] else []) hw := by
  have hwords : ∀ c', endpointWords (fun (_ : Fin m) (_ : Bool) => (c, t)) c' =
      if c' = c then (List.range m).flatMap fun j => [j, j] else [] := by
    intro c'
    unfold endpointWords
    rw [List.Pairwise.insertionSort_eq (List.pairwise_of_forall fun _ _ => le_refl t)]
    by_cases hc : c' = c
    · rw [if_pos hc, List.filter_eq_self.2 (fun _ _ => by simp [hc]), List.map_flatMap,
        ← List.map_coe_finRange_eq_range, List.flatMap_map]
      rfl
    · rw [if_neg hc, List.filter_eq_nil_iff.2 (fun _ _ => by simpa using Ne.symm hc)]
      rfl
  exact ⟨(funext hwords : endpointWords _ = _) ▸ isCode_endpointWords _,
    ofEndpoints_eq_mk _ hwords⟩

/-- Coinciding feet are outside the notion: a chord diagram has distinct points. There the words
depend on the numbering of the chords, and so may the diagram: the two configurations below
differ by exchanging the numbers of the two chords, the feet `0` of the two chords coincide, and
the diagrams are different. So distinct feet cannot be dropped from the invariance under
renumbering. -/
theorem ofEndpoints_coinciding_feet_ne :
    ofEndpoints (k := 1) (fun j s => (0, ((bif s then ![2, 1] j else ![0, 0] j : ℕ) : ℝ))) ≠
      ofEndpoints (k := 1)
        (fun j s => (0, ((bif s then ![1, 2] j else ![0, 0] j : ℕ) : ℝ))) := by
  have h1 : ofEndpoints (k := 1)
      (fun j s => (0, ((bif s then ![2, 1] j else ![0, 0] j : ℕ) : ℝ))) =
      OnCircles.mk ![[0, 1, 1, 0]] (by decide) := by
    refine ofEndpoints_eq_mk _ fun i => ?_
    fin_cases i
    exact (endpointWords_natCast (fun _ _ => 0)
      (fun j s => bif s then ![2, 1] j else ![0, 0] j) 0).trans (by decide)
  have h2 : ofEndpoints (k := 1)
      (fun j s => (0, ((bif s then ![1, 2] j else ![0, 0] j : ℕ) : ℝ))) =
      OnCircles.mk ![[0, 1, 0, 1]] (by decide) := by
    refine ofEndpoints_eq_mk _ fun i => ?_
    fin_cases i
    exact (endpointWords_natCast (fun _ _ => 0)
      (fun j s => bif s then ![1, 2] j else ![0, 0] j) 0).trans (by decide)
  rw [h1, h2]
  decide

end EndpointsSanity
end ChordDiagram
