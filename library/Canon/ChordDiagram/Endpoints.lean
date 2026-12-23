/-
The chord diagram of a finite set of chords with given end points on circles.
-/
import Canon.ChordDiagram.Circles
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# The chord diagram of a configuration of chords

Given `m` chords, each joining two points of `k` circles, the Gauss code of the resulting diagram
lists, for each circle, the chords in the order in which their feet are met along the circle.

## Main definitions

* `ChordDiagram.endpointWords`: the Gauss code of a configuration of chords.
* `ChordDiagram.ofEndpoints`: its chord diagram.
-/

namespace ChordDiagram

variable {k m : ℕ}

/-- The Gauss code of `m` chords on `k` circles, the `j`-th chord joining the points `e j false`
and `e j true`; a point is given by the number of its circle and a real coordinate along that
circle. The word of the circle `c` lists the chords with a foot on `c` by increasing coordinate
of the foot; a chord is named by its index. -/
noncomputable def endpointWords (e : Fin m → Bool → Fin k × ℝ) (c : Fin k) : List ℕ :=
  ((((List.finRange m).flatMap fun j => [(j, false), (j, true)]).filter
      fun x => (e x.1 x.2).1 = c).insertionSort
        fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2).map fun x => (x.1 : ℕ)

theorem sum_countP_filter_eq {α : Type*} (l : List α) (f : α → Fin k) (p : α → Bool) :
    ∑ c, ((l.filter fun x => f x = c).countP p) = l.countP p := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h : ∀ c, ((x :: l).filter fun y => f y = c).countP p
        = (if f x = c then (if p x then 1 else 0) else 0) + (l.filter fun y => f y = c).countP p := by
      intro c
      by_cases hc : f x = c
      · by_cases hp : p x <;> simp [hc, hp, add_comm]
      · simp [hc]
    simp only [h, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hp : p x <;> simp [hp, add_comm]

theorem count_endpointWords (e : Fin m → Bool → Fin k × ℝ) (c : Fin k) (a : ℕ) :
    (endpointWords e c).count a
      = ((((List.finRange m).flatMap fun j => [(j, false), (j, true)]).filter
          fun x => (e x.1 x.2).1 = c).countP fun x => (x.1 : ℕ) = a) := by
  unfold endpointWords
  rw [List.count_eq_countP, List.countP_map]
  refine (List.Perm.countP_eq _ (List.perm_insertionSort _ _)).trans ?_
  congr 1

theorem countP_allEndpoints (a : ℕ) :
    (((List.finRange m).flatMap fun j => [(j, false), (j, true)]).countP
      fun x : Fin m × Bool => (x.1 : ℕ) = a) = if a < m then 2 else 0 := by
  rw [List.countP_flatMap]
  have h : ∀ j : Fin m, ([(j, false), (j, true)].countP fun x : Fin m × Bool => (x.1 : ℕ) = a)
      = if (j : ℕ) = a then 2 else 0 := by
    intro j
    by_cases hj : (j : ℕ) = a <;> simp [hj]
  simp only [Function.comp_def, h]
  by_cases ha : a < m
  · rw [if_pos ha]
    have : (List.map (fun j : Fin m => if (j : ℕ) = a then 2 else 0) (List.finRange m)).sum
        = ∑ j : Fin m, if (j : ℕ) = a then 2 else 0 := by
      rw [← List.ofFn_eq_map, List.sum_ofFn]
    rw [this, Finset.sum_eq_single ⟨a, ha⟩]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro h'
      exact hj (Fin.ext h')
    · simp
  · rw [if_neg ha]
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨j, rfl⟩ := hx
    rw [if_neg]
    intro h'
    exact ha (h' ▸ j.2)

/-- The words of a configuration of chords form a Gauss code. -/
theorem isCode_endpointWords (e : Fin m → Bool → Fin k × ℝ) : IsCode (endpointWords e) := by
  intro c a ha
  have hlt : a < m := by
    unfold endpointWords at ha
    simp only [List.mem_map] at ha
    obtain ⟨x, _, rfl⟩ := ha
    exact x.1.2
  simp only [count_endpointWords]
  rw [sum_countP_filter_eq, countP_allEndpoints, if_pos hlt]

/-- The chord diagram with `m` chords on `k` circles whose `j`-th chord joins the points
`e j false` and `e j true`, a point being given by the number of its circle and a real coordinate
that increases along the orientation of the circle: on each circle the feet are met in the order
of their coordinates. This is the chord diagram of a pairing in the Kontsevich integral, whose
class in the space of chord diagrams is denoted `D_P` there, and the chord diagram of a singular
knot when the chords join the two parameters of each double point. Feet of one circle with equal
coordinates, which occur in neither of these two situations, are kept in the order
`(0, false), (0, true), (1, false), …` of the list of all feet.

Convention: in the sources the feet are distinct; by default outside that domain, feet of a circle with equal coordinates keep their order in the list of feet, chord by chord, first foot first; the coordinate of a point increases along the orientation of its circle; the value is the diagram, not its class.
See more: cdm-vassiliev-book p.232
See more: chmutov-duzhin-kontsevich-integral p.4
See more: cdm-vassiliev-book p.80 -/
noncomputable def ofEndpoints (e : Fin m → Bool → Fin k × ℝ) : OnCircles k :=
  OnCircles.mk (endpointWords e) (isCode_endpointWords e)

end ChordDiagram
