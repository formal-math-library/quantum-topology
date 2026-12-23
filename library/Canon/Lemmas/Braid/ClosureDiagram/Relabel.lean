import Canon.Braid.ClosureDiagram
import Canon.Lemmas.Braid.ClosureDiagram.Arcs
import Canon.Lemmas.Braid.ClosureDiagram.Edge
import Canon.Lemmas.Diagram.Iso
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.OrientedMoves

/-!
# Closed braid diagrams that differ by a relabelling of the letters

A bijection between the letters of two braid words that preserves the letters and their cyclic
succession at every strand position is a relabelling of the closure diagrams. The file proves
this criterion and applies it to the cyclic rotation of a word, which gives the closure
diagrams of conjugate braids, and to the exchange of two far generators at the end of a word.
-/

section

/-!
## Relabelling the letters of a braid word

A bijection between the letters of two braid words that preserves the letters and, at every
strand position, the cyclic succession of the letters crossing there, carries the closure
diagram of the first word to that of the second by a relabelling of the crossings. The dart
labels are not rotated, and the orientation along the braid is carried to the orientation along
the braid.

### Main results

* `Braid.closureEdge_relabel`, `Braid.loops_closureDiagram_relabel`: the arcs and the components
  without crossings correspond as soon as the strand positions of the letters are preserved.
* `Braid.closureDiagram_isIsoVia`: the criterion.
* `Braid.isoCarrying_closureOrientation`: the orientations correspond.
-/

namespace Braid

open Diagram

variable {n : ℕ}

/-- A bijection between the letters of two braid words that preserves the strand positions of
the letters and the cyclic succession of the letters at every strand position carries the arcs
of the first closure diagram to the arcs of the second, whatever the exponent signs. -/
theorem closureEdge_relabel {w w' : List (Fin (n - 1) × Bool)}
    (e : Fin w.length ≃ Fin w'.length)
    (hval : ∀ j : Fin w.length, (w'.get (e j)).1.val = (w.get j).1.val)
    (hnext : ∀ (p : ℕ) (j k : Fin w.length), Touches w p j → IsCyclicNext (Touches w p) j k →
      IsCyclicNext (Touches w' p) (e j) (e k)) (c : Fin w.length) (i : ZMod 4) :
    closureEdge w' (e c, i) = (e (closureEdge w (c, i)).1, (closureEdge w (c, i)).2) := by
  have hdart : ∀ (j : Fin w.length) (p : ℕ) (b : Bool), dartAt w' (e j) p b = dartAt w j p b := by
    intro j p b
    unfold dartAt
    rw [hval]
  have htouch : ∀ (p : ℕ) (j : Fin w.length), Touches w p j → Touches w' p (e j) := by
    intro p j h
    unfold Touches
    rw [hval]
    exact h
  obtain ⟨p, j, k, hj, hjk, hd | hd⟩ := exists_below_or_above w (c, i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
    rw [closureEdge_below hj hjk, ← hdart,
      closureEdge_below (htouch p c hj) (hnext p c k hj hjk), hdart]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
    rw [closureEdge_above hj hjk, ← hdart,
      closureEdge_above (htouch p j hj) (hnext p j c hj hjk), hdart]

/-- A bijection between the letters of two braid words that preserves the strand positions of
the letters gives closure diagrams with the same number of components without crossings. -/
theorem loops_closureDiagram_relabel {w w' : List (Fin (n - 1) × Bool)}
    (e : Fin w.length ≃ Fin w'.length)
    (hval : ∀ j : Fin w.length, (w'.get (e j)).1.val = (w.get j).1.val) :
    (closureDiagram w).loops = (closureDiagram w').loops := by
  have hmem : ∀ q : ℕ, (∀ a ∈ w, q ≠ a.1.val ∧ q ≠ a.1.val + 1) ↔
      ∀ a ∈ w', q ≠ a.1.val ∧ q ≠ a.1.val + 1 := by
    intro q
    constructor
    · intro h a ha
      obtain ⟨j', rfl⟩ := List.mem_iff_get.1 ha
      have h1 := h (w.get (e.symm j')) (List.get_mem w _)
      rw [← hval, Equiv.apply_symm_apply] at h1
      exact h1
    · intro h a ha
      obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
      have h1 := h (w'.get (e j)) (List.get_mem w' _)
      rw [hval] at h1
      exact h1
  change (Finset.univ.filter fun p : Fin n =>
      ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card =
    (Finset.univ.filter fun p : Fin n =>
      ∀ a ∈ w', p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hmem p.val

/-- A bijection between the letters of two braid words that preserves the letters and the cyclic
succession of the letters at every strand position is a relabelling of the closure diagrams. -/
theorem closureDiagram_isIsoVia {w w' : List (Fin (n - 1) × Bool)}
    (e : Fin w.length ≃ Fin w'.length) (hget : ∀ j : Fin w.length, w'.get (e j) = w.get j)
    (hnext : ∀ (p : ℕ) (j k : Fin w.length), Touches w p j → IsCyclicNext (Touches w p) j k →
      IsCyclicNext (Touches w' p) (e j) (e k)) :
    (closureDiagram w).IsIsoVia (closureDiagram w') e fun _ => 0 := by
  have hval : ∀ j : Fin w.length, (w'.get (e j)).1.val = (w.get j).1.val := fun j => by
    rw [hget]
  have hedge : ∀ (c : Fin w.length) (i : ZMod 4), closureEdge w' (e c, i + 0) =
      (e (closureEdge w (c, i)).1, (closureEdge w (c, i)).2 + 0) := by
    intro c i
    rw [add_zero, add_zero]
    exact closureEdge_relabel e hval hnext c i
  have hover : ∀ (c : Fin w.length) (i : ZMod 4),
      (decide (i + 0 = 1 ∨ i + 0 = 3) == (w'.get (e c)).2) =
        (decide (i = 1 ∨ i = 3) == (w.get c).2) := by
    intro c i
    rw [hget, add_zero]
  exact ⟨loops_closureDiagram_relabel e hval, hedge, hover⟩

/-- A relabelling of the letters that does not rotate the dart labels is a relabelling of the
closure diagrams that carries the directions of the strands along the braid. -/
theorem isoCarrying_closureOrientation {w w' : List (Fin (n - 1) × Bool)}
    {e : Fin w.length ≃ Fin w'.length}
    (h : (closureDiagram w).IsIsoVia (closureDiagram w') e fun _ => 0) :
    PD.IsoCarrying (closureDiagram w) (closureDiagram w') (closureOrientation w).out
      (closureOrientation w').out := by
  have hdir : ∀ (c : Fin w.length) (i : ZMod 4),
      decide (i + 0 = 0 ∨ i + 0 = 3) = decide (i = 0 ∨ i = 3) := by
    intro c i
    rw [add_zero]
  exact ⟨h.1, e, fun _ => 0, h.2.1, h.2.2, hdir⟩

end Braid


end

section

/-!
## Cyclic rotation of a braid word

Moving the first letter of a braid word to its end does not change the closure diagram, up to a
relabelling of the crossings: the closures of conjugate braids have the same diagrams.

### Main results

* `Braid.closureDiagram_cons_isIsoVia`: the relabelling between the closure diagrams of
  `x :: w` and `w ++ [x]`.
* `Braid.isoCarrying_closureOrientation_append_comm`: the closure diagrams of `u ++ v` and
  `v ++ u` differ by a relabelling that carries the directions of the strands along the braid.
-/

namespace Braid

open Diagram

variable {n : ℕ}

/-- The bijection between the letters of `x :: w` and the letters of `w ++ [x]`: the first letter
becomes the last one, and every other letter moves one step up. -/
def rotateLetters (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    Fin (x :: w).length ≃ Fin (w ++ [x]).length where
  toFun m := if m.val = 0 then ⟨w.length, by simp⟩ else
    ⟨m.val - 1, by
      have := m.isLt
      simp only [List.length_cons, List.length_append, List.length_nil] at this ⊢
      omega⟩
  invFun m := if h : m.val = w.length then ⟨0, by simp⟩ else
    ⟨m.val + 1, by
      have := m.isLt
      simp only [List.length_cons, List.length_append, List.length_nil] at this ⊢
      omega⟩
  left_inv m := by
    dsimp only
    by_cases h : m.val = 0
    · rw [if_pos h, dif_pos rfl]
      exact Fin.ext h.symm
    · have := m.isLt
      simp only [List.length_cons] at this
      rw [if_neg h, dif_neg (by simp only; omega)]
      exact Fin.ext (by simp only; omega)
  right_inv m := by
    dsimp only
    by_cases h : m.val = w.length
    · rw [dif_pos h, if_pos rfl]
      exact Fin.ext h.symm
    · rw [dif_neg h, if_neg (by simp)]
      exact Fin.ext (by simp)

/-- The bijection `Braid.rotateLetters` sends the first letter to the last place. -/
theorem rotateLetters_val_zero (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (m : Fin (x :: w).length) (h : m.val = 0) : (rotateLetters x w m).val = w.length := by
  change (if m.val = 0 then (⟨w.length, _⟩ : Fin (w ++ [x]).length) else ⟨m.val - 1, _⟩).val = _
  rw [if_pos h]

/-- The bijection `Braid.rotateLetters` moves every letter but the first one place up. -/
theorem rotateLetters_val_succ (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (m : Fin (x :: w).length) (h : m.val ≠ 0) : (rotateLetters x w m).val = m.val - 1 := by
  change (if m.val = 0 then (⟨w.length, _⟩ : Fin (w ++ [x]).length) else ⟨m.val - 1, _⟩).val = _
  rw [if_neg h]

/-- The bijection `Braid.rotateLetters` carries every letter of `x :: w` to the same letter of
`w ++ [x]`. -/
theorem get_rotateLetters (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (m : Fin (x :: w).length) : (w ++ [x]).get (rotateLetters x w m) = (x :: w).get m := by
  by_cases h : m.val = 0
  · have h1 := rotateLetters_val_zero x w m h
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp only [h1, h]
    simp
  · have h1 := rotateLetters_val_succ x w m h
    have hlt := m.isLt
    simp only [List.length_cons] at hlt
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp only [h1]
    obtain ⟨s, hs⟩ : ∃ s, m.val = s + 1 := ⟨m.val - 1, by omega⟩
    simp only [hs, Nat.add_sub_cancel, List.getElem_cons_succ]
    rw [List.getElem_append_left (by omega)]

/-- The closure diagrams of the words `x :: w` and `w ++ [x]` differ by the relabelling
`Braid.rotateLetters` of the crossings. -/
theorem closureDiagram_cons_isIsoVia (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    (closureDiagram (x :: w)).IsIsoVia (closureDiagram (w ++ [x])) (rotateLetters x w)
      fun _ => 0 := by
  refine closureDiagram_isIsoVia (rotateLetters x w) (get_rotateLetters x w) ?_
  intro p j k _ hjk
  refine hjk.shift (rotateLetters x w) (by simp) (fun m hm => ?_) (fun m hm => ?_) (fun m => ?_)
  · rw [rotateLetters_val_zero x w m hm]
    simp
  · rw [rotateLetters_val_succ x w m hm]
    omega
  · unfold Touches
    rw [get_rotateLetters]

/-- Equal braid words have the same closure diagram, with the same directions. -/
theorem isoCarrying_closureOrientation_of_eq {w w' : List (Fin (n - 1) × Bool)} (h : w = w') :
    PD.IsoCarrying (closureDiagram w) (closureDiagram w') (closureOrientation w).out
      (closureOrientation w').out := by
  subst h
  exact PD.IsoCarrying.refl _ _

/-- The closure diagrams of the words `u ++ v` and `v ++ u` differ by a relabelling that carries
the directions of the strands along the braid. -/
theorem isoCarrying_closureOrientation_append_comm (u v : List (Fin (n - 1) × Bool)) :
    PD.IsoCarrying (closureDiagram (u ++ v)) (closureDiagram (v ++ u))
      (closureOrientation (u ++ v)).out (closureOrientation (v ++ u)).out := by
  induction u generalizing v with
  | nil => exact isoCarrying_closureOrientation_of_eq (List.append_nil v).symm
  | cons x u ih =>
    have h1 : PD.IsoCarrying (closureDiagram (x :: (u ++ v))) (closureDiagram ((u ++ v) ++ [x]))
        (closureOrientation (x :: (u ++ v))).out (closureOrientation ((u ++ v) ++ [x])).out :=
      isoCarrying_closureOrientation (closureDiagram_cons_isIsoVia x (u ++ v))
    have h2 := isoCarrying_closureOrientation_of_eq (List.append_assoc u v [x])
    have h3 := ih (v ++ [x])
    have h4 : PD.IsoCarrying (closureDiagram ((v ++ [x]) ++ u)) (closureDiagram (v ++ x :: u))
        (closureOrientation ((v ++ [x]) ++ u)).out (closureOrientation (v ++ x :: u)).out :=
      isoCarrying_closureOrientation_of_eq (by
        rw [List.append_assoc, List.singleton_append])
    exact h1.trans (h2.trans (h3.trans h4))

end Braid


end

section

/-!
## Exchanging two far letters at the end of a braid word

Two letters whose indices differ by at least two cross at disjoint pairs of strand positions.
Exchanging two such letters at the end of a braid word does not change the closure diagram, up to
a relabelling of the crossings.

### Main results

* `Braid.closureDiagram_swap_isIsoVia`: the relabelling between the closure diagrams of
  `w ++ [a, b]` and `w ++ [b, a]`.
-/

namespace Braid

open Diagram

variable {n : ℕ}

/-- The bijection between the letters of `w ++ [a, b]` and the letters of `w ++ [b, a]` that
exchanges the last two letters. -/
def swapLastTwo (w : List (Fin (n - 1) × Bool)) (a b : Fin (n - 1) × Bool) :
    Fin (w ++ [a, b]).length ≃ Fin (w ++ [b, a]).length where
  toFun m := if h : m.val = w.length then ⟨w.length + 1, by simp⟩ else
    if h' : m.val = w.length + 1 then ⟨w.length, by simp⟩ else
      ⟨m.val, by
        have := m.isLt
        simp only [List.length_cons, List.length_append, List.length_nil] at this ⊢
        exact this⟩
  invFun m := if h : m.val = w.length then ⟨w.length + 1, by simp⟩ else
    if h' : m.val = w.length + 1 then ⟨w.length, by simp⟩ else
      ⟨m.val, by
        have := m.isLt
        simp only [List.length_cons, List.length_append, List.length_nil] at this ⊢
        exact this⟩
  left_inv m := by
    dsimp only
    by_cases h : m.val = w.length
    · rw [dif_pos h, dif_neg (by simp), dif_pos rfl]
      exact Fin.ext h.symm
    · by_cases h' : m.val = w.length + 1
      · rw [dif_neg h, dif_pos h', dif_pos rfl]
        exact Fin.ext h'.symm
      · rw [dif_neg h, dif_neg h', dif_neg h, dif_neg h']
  right_inv m := by
    dsimp only
    by_cases h : m.val = w.length
    · rw [dif_pos h, dif_neg (by simp), dif_pos rfl]
      exact Fin.ext h.symm
    · by_cases h' : m.val = w.length + 1
      · rw [dif_neg h, dif_pos h', dif_pos rfl]
        exact Fin.ext h'.symm
      · rw [dif_neg h, dif_neg h', dif_neg h, dif_neg h']

/-- The bijection `Braid.swapLastTwo` exchanges the indices of the two last letters and keeps all
other indices. -/
theorem swapLastTwo_val (w : List (Fin (n - 1) × Bool)) (a b : Fin (n - 1) × Bool)
    (m : Fin (w ++ [a, b]).length) : (swapLastTwo w a b m).val =
      if m.val = w.length then w.length + 1 else if m.val = w.length + 1 then w.length
        else m.val := by
  change (if h : m.val = w.length then (⟨w.length + 1, _⟩ : Fin (w ++ [b, a]).length) else
    if h' : m.val = w.length + 1 then ⟨w.length, _⟩ else ⟨m.val, _⟩).val = _
  by_cases h : m.val = w.length
  · rw [dif_pos h, if_pos h]
  · by_cases h' : m.val = w.length + 1
    · rw [dif_neg h, dif_pos h', if_neg h, if_pos h']
    · rw [dif_neg h, dif_neg h', if_neg h, if_neg h']

/-- The bijection `Braid.swapLastTwo` carries every letter of `w ++ [a, b]` to the same letter of
`w ++ [b, a]`. -/
theorem get_swapLastTwo (w : List (Fin (n - 1) × Bool)) (a b : Fin (n - 1) × Bool)
    (m : Fin (w ++ [a, b]).length) :
    (w ++ [b, a]).get (swapLastTwo w a b m) = (w ++ [a, b]).get m := by
  have hval := swapLastTwo_val w a b m
  have hlt := m.isLt
  simp only [List.length_cons, List.length_append, List.length_nil] at hlt
  rw [List.get_eq_getElem, List.get_eq_getElem]
  by_cases h : m.val = w.length
  · rw [if_pos h] at hval
    simp only [hval, h]
    simp
  · by_cases h' : m.val = w.length + 1
    · rw [if_neg h, if_pos h'] at hval
      simp only [hval, h']
      simp
    · rw [if_neg h, if_neg h'] at hval
      simp only [hval]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]

/-- The letters at the end of the word `w ++ [a, b]`. -/
theorem get_append_pair (w : List (Fin (n - 1) × Bool)) (a b : Fin (n - 1) × Bool)
    (m : Fin (w ++ [a, b]).length) :
    (m.val = w.length → (w ++ [a, b]).get m = a) ∧
      (m.val = w.length + 1 → (w ++ [a, b]).get m = b) := by
  rw [List.get_eq_getElem]
  constructor
  · intro h
    simp only [h]
    simp
  · intro h
    simp only [h]
    simp

/-- If the indices of the letters `a` and `b` differ by at least two, the closure diagrams of the
words `w ++ [a, b]` and `w ++ [b, a]` differ by the relabelling `Braid.swapLastTwo` of the
crossings. -/
theorem closureDiagram_swap_isIsoVia (w : List (Fin (n - 1) × Bool)) (a b : Fin (n - 1) × Bool)
    (hab : a.1.val + 2 ≤ b.1.val) :
    (closureDiagram (w ++ [a, b])).IsIsoVia (closureDiagram (w ++ [b, a])) (swapLastTwo w a b)
      fun _ => 0 := by
  refine closureDiagram_isIsoVia (swapLastTwo w a b) (get_swapLastTwo w a b) ?_
  intro p j k hj hjk
  refine hjk.map_of_strictMonoOn (swapLastTwo w a b) (fun m => ?_) (fun x y hx hy hxy => ?_) hj
  · unfold Touches
    rw [get_swapLastTwo]
  · have hvx := swapLastTwo_val w a b x
    have hvy := swapLastTwo_val w a b y
    have hxy' : x.val < y.val := hxy
    have hgx := get_append_pair w a b x
    have hgy := get_append_pair w a b y
    have hlty := y.isLt
    simp only [List.length_cons, List.length_append, List.length_nil] at hlty
    refine Fin.lt_def.2 ?_
    rw [hvx, hvy]
    by_cases hx1 : x.val = w.length
    · have hy1 : y.val = w.length + 1 := by omega
      exfalso
      unfold Touches at hx hy
      rw [hgx.1 hx1] at hx
      rw [hgy.2 hy1] at hy
      omega
    · by_cases hx2 : x.val = w.length + 1
      · omega
      · rw [if_neg hx1, if_neg hx2]
        split_ifs <;> omega

end Braid


end
