import Canon.Braid.ClosureDiagram
import Canon.Lemmas.Braid.ClosureDiagram.Arcs
import Canon.Lemmas.Braid.ClosureDiagram.Edge
import Canon.Lemmas.Diagram.StraightenedPath

/-!
# Closed braid diagrams of a word and of a longer word

Let the braid word `W` begin with the letters of the braid word `w`. This file compares the arcs
of the two closure diagrams: an arc of the closure of `w` is an arc of the closure of `W`,
unless it runs around the closure at a strand position where a further letter of `W` crosses;
then it is cut into arcs through the crossings of the further letters. If passing straight
through these crossings joins the pieces again, the closure diagram of `w` is the closure
diagram of `W` with the crossings of the further letters erased.

## Main results

* `Braid.IsWordPrefix`: the word `W` begins with the letters of `w`.
* `Braid.IsWordPrefix.closureEdge_head`, `Braid.IsWordPrefix.closureEdge_head_last`,
  `Braid.IsWordPrefix.closureEdge_tail_last`, `Braid.closureEdge_of_val_lt`,
  `Braid.closureEdge_of_val_le`: the arcs of the closure of `W`.
* `Braid.IsWordPrefix.erasesVia`: the criterion for erasing the crossings of the further
  letters.
-/

namespace Braid

open Diagram

variable {n n' : ℕ}

/-- The two ends of an arc of a closed braid diagram are exchanged by the arcs. -/
theorem closureEdge_symm {W : List (Fin (n - 1) × Bool)} {d d' : Fin W.length × ZMod 4}
    (h : closureEdge W d = d') : closureEdge W d' = d := by
  rw [← h, closureEdge_closureEdge]

/-- Below a crossing, the dart at its left strand position is `3`. -/
theorem dartAt_left_below {W : List (Fin (n - 1) × Bool)} {m : Fin W.length} {p : ℕ}
    (h : p = (W.get m).1.val) : dartAt W m p true = 3 := by
  unfold dartAt
  rw [if_pos h]
  rfl

/-- Above a crossing, the dart at its left strand position is `2`. -/
theorem dartAt_left_above {W : List (Fin (n - 1) × Bool)} {m : Fin W.length} {p : ℕ}
    (h : p = (W.get m).1.val) : dartAt W m p false = 2 := by
  unfold dartAt
  rw [if_pos h]
  rfl

/-- Below a crossing, the dart at its right strand position is `0`. -/
theorem dartAt_right_below {W : List (Fin (n - 1) × Bool)} {m : Fin W.length} {p : ℕ}
    (h : p ≠ (W.get m).1.val) : dartAt W m p true = 0 := by
  unfold dartAt
  rw [if_neg h]
  rfl

/-- Above a crossing, the dart at its right strand position is `1`. -/
theorem dartAt_right_above {W : List (Fin (n - 1) × Bool)} {m : Fin W.length} {p : ℕ}
    (h : p ≠ (W.get m).1.val) : dartAt W m p false = 1 := by
  unfold dartAt
  rw [if_neg h]
  rfl

/-- If some index satisfies a predicate, there are a last and a first index satisfying it, and
the first one is the cyclic successor of the last one. -/
theorem exists_last_first {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (h : ∃ j, P j) :
    ∃ j k, P j ∧ IsCyclicNext P j k ∧ k ≤ j := by
  have hne : (Finset.univ.filter fun j => P j).Nonempty := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, by simp [hj]⟩
  have hmax := Finset.max'_mem _ hne
  have hPmax : P ((Finset.univ.filter fun j => P j).max' hne) := by
    simpa using hmax
  have hnext := isCyclicNext_formPerm P hPmax
  refine ⟨_, _, hPmax, hnext, ?_⟩
  obtain ⟨hk, h1 | h1⟩ := hnext
  · exact absurd (Finset.le_max' _ _ (by simp [hk])) (not_le.2 h1.1)
  · exact h1.1

/-- The arc that leaves a crossing downwards at the strand position `p` ends above the next
crossing at `p` further down the word. -/
theorem closureEdge_of_val_lt {W : List (Fin (n - 1) × Bool)} {p : ℕ} {m m' : Fin W.length}
    (hm : Touches W p m) (hm' : Touches W p m') (hlt : m.val < m'.val)
    (hbetween : ∀ m'' : Fin W.length, m.val < m''.val → m''.val < m'.val → ¬ Touches W p m'') :
    closureEdge W (m, dartAt W m p true) = (m', dartAt W m' p false) :=
  closureEdge_below hm (isCyclicNext_of_val_lt hm' hlt hbetween)

/-- The arc that leaves the last crossing at the strand position `p` downwards runs around the
closure and ends above the first crossing at `p`. -/
theorem closureEdge_of_val_le {W : List (Fin (n - 1) × Bool)} {p : ℕ} {m m' : Fin W.length}
    (hm : Touches W p m) (hm' : Touches W p m') (hle : m'.val ≤ m.val)
    (hafter : ∀ m'' : Fin W.length, m.val < m''.val → ¬ Touches W p m'')
    (hbefore : ∀ m'' : Fin W.length, m''.val < m'.val → ¬ Touches W p m'') :
    closureEdge W (m, dartAt W m p true) = (m', dartAt W m' p false) :=
  closureEdge_below hm (isCyclicNext_of_val_le hm' hle hafter hbefore)

/-- The letters of `w ++ t` after those of `w` are the letters of `t`. -/
theorem get_append_of_val (w t : List (Fin (n - 1) × Bool)) (m : Fin (w ++ t).length) (a : ℕ)
    (ha : a < t.length) (hm : m.val = w.length + a) : (w ++ t).get m = t[a] := by
  rw [List.get_eq_getElem]
  simp only [hm]
  rw [List.getElem_append_right (by omega)]
  simp

/-- The number of components without crossings of a closed braid diagram is the number of
strand positions at which no letter of the word crosses. -/
theorem loops_closureDiagram_eq_card_filter (w : List (Fin (n - 1) × Bool)) :
    (closureDiagram w).loops =
      (Finset.univ.filter fun q : Fin n => ∀ j : Fin w.length, ¬ Touches w q.val j).card := by
  change (Finset.univ.filter fun q : Fin n =>
    ∀ a ∈ w, q.val ≠ a.1.val ∧ q.val ≠ a.1.val + 1).card = _
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h j hj
    have := h (w.get j) (List.get_mem w j)
    rcases hj with hj | hj
    · exact this.1 hj
    · exact this.2 hj
  · intro h a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
    exact ⟨fun e => h j (Or.inl e), fun e => h j (Or.inr e)⟩

/-- Splitting a count of strand positions according to a second condition. -/
theorem card_filter_and_not_add (U T : ℕ → Prop) [DecidablePred U] [DecidablePred T] :
    (Finset.univ.filter fun q : Fin n => U q.val ∧ ¬ T q.val).card +
        (Finset.univ.filter fun q : Fin n => U q.val ∧ T q.val).card =
      (Finset.univ.filter fun q : Fin n => U q.val).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun q : Fin n => U q.val)
    (p := fun q : Fin n => ¬ T q.val), Finset.filter_filter, Finset.filter_filter]
  simp only [not_not]

/-- Counting the strand positions with a property among one given position. -/
theorem card_filter_and_eq (U : ℕ → Prop) [DecidablePred U] {i : ℕ} (hi : i < n) :
    (Finset.univ.filter fun q : Fin n => U q.val ∧ q.val = i).card = if U i then 1 else 0 := by
  by_cases hU : U i
  · rw [if_pos hU]
    have : (Finset.univ.filter fun q : Fin n => U q.val ∧ q.val = i) = {⟨i, hi⟩} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hq⟩
        exact Fin.ext hq
      · rintro rfl
        exact ⟨hU, rfl⟩
    rw [this, Finset.card_singleton]
  · rw [if_neg hU]
    rw [Finset.card_eq_zero]
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hq, rfl⟩
    exact hU hq

/-- Counting the strand positions with a property among two neighbouring positions. -/
theorem card_filter_and_eq_or (U : ℕ → Prop) [DecidablePred U] {i : ℕ} (hi : i + 1 < n) :
    (Finset.univ.filter fun q : Fin n => U q.val ∧ (q.val = i ∨ q.val = i + 1)).card =
      (if U i then 1 else 0) + (if U (i + 1) then 1 else 0) := by
  rw [← card_filter_and_eq U (Nat.lt_of_succ_lt hi), ← card_filter_and_eq U hi,
    ← Finset.card_union_of_disjoint]
  · congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  · rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega

/-- Two counts of numbers with a property, below two bounds, agree if the numbers counted are
the same. -/
theorem card_filter_val_eq {m : ℕ} (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ q, (q < m ∧ P q) ↔ (q < n ∧ Q q)) :
    (Finset.univ.filter fun q : Fin m => P q.val).card =
      (Finset.univ.filter fun q : Fin n => Q q.val).card := by
  refine Finset.card_bij (fun q _ => ⟨q.val, ((h q.val).1 ⟨q.isLt, ?_⟩).1⟩) ?_ ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    assumption
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ((h q.val).1 ⟨q.isLt, hq⟩).2
  · intro q _ q' _ hqq
    exact Fin.ext (Fin.mk.inj hqq)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hq' := (h q.val).2 ⟨q.isLt, hq⟩
    exact ⟨⟨q.val, hq'.1⟩, by simpa using hq'.2, rfl⟩

/-- With the strands directed down the braid, the crossing of a letter is positive exactly if
the letter is a generator. -/
theorem sign_closureOrientation_eq_one_iff (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    (closureDiagram w).sign (closureOrientation w) j = 1 ↔ (w.get j).2 = true := by
  have h3 : (closureDiagram w).oddOver j = (w.get j).2 := by
    change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (w.get j).2) = (w.get j).2
    cases (w.get j).2 <;> rfl
  change (if ((true == false) != (closureDiagram w).oddOver j) = true then (1 : ℤ) else -1) = 1 ↔ _
  rw [h3]
  cases (w.get j).2 <;> decide

/-- The word `W` begins with the letters of the word `w`: it is at least as long, and its
letters with the indices of the letters of `w` have the same generator indices and the same
exponent signs. The two words may be words on different numbers of strands. -/
structure IsWordPrefix (w : List (Fin (n - 1) × Bool)) (W : List (Fin (n' - 1) × Bool)) :
    Prop where
  /-- The word `W` is at least as long as `w`. -/
  length_le : w.length ≤ W.length
  /-- The letters of `W` and `w` with the same index cross at the same strand positions. -/
  val_eq : ∀ j : Fin w.length, (W.get (Fin.castLE length_le j)).1.val = (w.get j).1.val
  /-- The letters of `W` and `w` with the same index have the same exponent sign. -/
  snd_eq : ∀ j : Fin w.length, (W.get (Fin.castLE length_le j)).2 = (w.get j).2

/-- A word is the beginning of its concatenation with any word. -/
theorem isWordPrefix_append (w t : List (Fin (n - 1) × Bool)) : IsWordPrefix w (w ++ t) := by
  have hle : w.length ≤ (w ++ t).length := by simp
  have hget : ∀ j : Fin w.length, (w ++ t).get (Fin.castLE hle j) = w.get j := by
    intro j
    rw [List.get_eq_getElem, List.get_eq_getElem]
    exact List.getElem_append_left j.isLt
  exact ⟨hle, fun j => by rw [hget], fun j => by rw [hget]⟩

namespace IsWordPrefix

variable {w : List (Fin (n - 1) × Bool)} {W : List (Fin (n' - 1) × Bool)}

/-- The letter of `W` with the same index as a letter of `w`. -/
def head (h : IsWordPrefix w W) (j : Fin w.length) : Fin W.length :=
  Fin.castLE h.length_le j

/-- The letter of `W` with the same index as a letter of `w` has the same index. -/
theorem head_val (h : IsWordPrefix w W) (j : Fin w.length) : (h.head j).val = j.val :=
  rfl

/-- Different letters of `w` give different letters of `W`. -/
theorem head_injective (h : IsWordPrefix w W) : Function.Injective h.head :=
  fun a b e => Fin.ext (by
    have := congrArg Fin.val e
    rwa [h.head_val, h.head_val] at this)

/-- A letter of `W` whose index is less than the length of `w` comes from a letter of `w`. -/
theorem eq_head_of_lt (h : IsWordPrefix w W) {m : Fin W.length} (hm : m.val < w.length) :
    m = h.head ⟨m.val, hm⟩ :=
  Fin.ext rfl

/-- A letter of `w` and the letter of `W` with the same index cross at the same strand positions. -/
theorem touches_head (h : IsWordPrefix w W) {p : ℕ} {j : Fin w.length} :
    Touches W p (h.head j) ↔ Touches w p j := by
  unfold Touches head
  rw [h.val_eq]

/-- A letter of `w` and the letter of `W` with the same index have the same dart at every strand
position. -/
theorem dartAt_head (h : IsWordPrefix w W) (j : Fin w.length) (p : ℕ) (b : Bool) :
    dartAt W (h.head j) p b = dartAt w j p b := by
  unfold dartAt head
  rw [h.val_eq]

/-- An arc of the closure of `w` between a letter and its cyclic successor at the strand
position `p` is an arc of the closure of `W`, if the successor comes later in the word or no
further letter of `W` crosses at `p`. -/
theorem closureEdge_head (h : IsWordPrefix w W) {p : ℕ} {j k : Fin w.length}
    (hj : Touches w p j) (hjk : IsCyclicNext (Touches w p) j k)
    (hor : j < k ∨ ∀ m : Fin W.length, w.length ≤ m.val → ¬ Touches W p m) :
    closureEdge W (h.head j, dartAt w j p true) = (h.head k, dartAt w k p false) := by
  have hnext : IsCyclicNext (Touches W p) (h.head j) (h.head k) := by
    rcases hor with hlt | hempty
    · exact hjk.castLE_of_lt h.length_le (fun _ => h.touches_head) hlt
    · exact hjk.castLE_of_tail_empty h.length_le (fun _ => h.touches_head) hempty
  rw [← h.dartAt_head, ← h.dartAt_head]
  exact closureEdge_below (h.touches_head.2 hj) hnext

/-- The arc of the closure of `W` that leaves the last letter of `w` at the strand position `p`
downwards ends above the first further letter of `W` that crosses at `p`. -/
theorem closureEdge_head_last (h : IsWordPrefix w W) {p : ℕ} {j k : Fin w.length}
    (hj : Touches w p j) (hjk : IsCyclicNext (Touches w p) j k) (hkj : k ≤ j)
    {m : Fin W.length} (hm : w.length ≤ m.val) (hpm : Touches W p m)
    (hfirst : ∀ m' : Fin W.length, w.length ≤ m'.val → m'.val < m.val → ¬ Touches W p m') :
    closureEdge W (h.head j, dartAt w j p true) = (m, dartAt W m p false) := by
  have hnext : IsCyclicNext (Touches W p) (h.head j) m :=
    hjk.castLE_tail_first h.length_le (fun _ => h.touches_head) hkj hm hpm hfirst
  rw [← h.dartAt_head]
  exact closureEdge_below (h.touches_head.2 hj) hnext

/-- The arc of the closure of `W` that leaves the last further letter at the strand position `p`
downwards runs around the closure and ends above the first letter of `w` that crosses at `p`. -/
theorem closureEdge_tail_last (h : IsWordPrefix w W) {p : ℕ} {j k : Fin w.length}
    (hjk : IsCyclicNext (Touches w p) j k) (hkj : k ≤ j) {m : Fin W.length}
    (hm : w.length ≤ m.val) (hpm : Touches W p m)
    (hlast : ∀ m' : Fin W.length, m.val < m'.val → ¬ Touches W p m') :
    closureEdge W (m, dartAt W m p true) = (h.head k, dartAt w k p false) := by
  have hnext : IsCyclicNext (Touches W p) m (h.head k) :=
    hjk.tail_last_castLE h.length_le (fun _ => h.touches_head) hkj hm hlast
  rw [← h.dartAt_head]
  exact closureEdge_below hpm hnext

/-- **Erasing the further letters.** Let `W` begin with the letters of `w`, and let `cs` list the
crossings of the further letters of `W`. Suppose that, at every strand position where a further
letter crosses, passing straight through the crossings of `cs` leads from the last letter of `w`
to the first one, and back; and that the strands which close up account for the difference of
the numbers of components without crossings. Then the closure diagram of `w` is the closure
diagram of `W` with the crossings of `cs` erased. -/
theorem erasesVia (h : IsWordPrefix w W) {cs : List (Fin W.length)} (hnodup : cs.Nodup)
    (hcs : ∀ m : Fin W.length, m ∈ cs ↔ w.length ≤ m.val)
    (hpath : ∀ (p : ℕ) (j k : Fin w.length), Touches w p j → IsCyclicNext (Touches w p) j k →
      k ≤ j → (∃ m : Fin W.length, w.length ≤ m.val ∧ Touches W p m) →
      (closureDiagram W).Exits cs (closureEdge W (h.head j, dartAt w j p true))
          (h.head k, dartAt w k p false) ∧
        (closureDiagram W).Exits cs (closureEdge W (h.head k, dartAt w k p false))
          (h.head j, dartAt w j p true))
    (hloops : (closureDiagram w).loops =
      (closureDiagram W).loops + (closureDiagram W).closedStrands cs) :
    (closureDiagram W).ErasesVia cs (closureDiagram w) h.head fun _ => 0 := by
  have hhead : ∀ x : Fin w.length, h.head x ∉ cs := fun x hx =>
    absurd ((hcs _).1 hx) (not_le.2 x.isLt)
  have hrange : ∀ b : Fin W.length, b ∈ cs ↔ ∀ x : Fin w.length, h.head x ≠ b := by
    intro b
    constructor
    · intro hb x hx
      exact hhead x (hx ▸ hb)
    · intro hb
      by_contra hcon
      have hlt : b.val < w.length := not_le.1 fun hle => hcon ((hcs b).2 hle)
      exact hb ⟨b.val, hlt⟩ (h.eq_head_of_lt hlt).symm
  have hedge : ∀ (x : Fin w.length) (i : ZMod 4),
      (closureDiagram W).straightened cs (h.head x, i + 0) =
        (h.head (closureEdge w (x, i)).1, (closureEdge w (x, i)).2 + 0) := by
    intro x i
    rw [add_zero, add_zero]
    obtain ⟨p, j, k, hj, hjk, hd | hd⟩ := exists_below_or_above w (x, i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
      rw [closureEdge_below hj hjk]
      refine PD.straightened_eq_of_exits hnodup (hhead x) ?_
      by_cases hor : x < k ∨ ∀ m : Fin W.length, w.length ≤ m.val → ¬ Touches W p m
      · have he : closureEdge W (h.head x, dartAt w x p true) =
            (h.head k, dartAt w k p false) := h.closureEdge_head hj hjk hor
        change (closureDiagram W).Exits cs (closureEdge W (h.head x, dartAt w x p true)) _
        rw [he]
        exact PD.Exits.done (hhead k)
      · rw [not_or] at hor
        obtain ⟨hkx, htail⟩ := hor
        have htail' : ∃ m : Fin W.length, w.length ≤ m.val ∧ Touches W p m := by
          by_contra hcon
          exact htail fun m hm hpm => hcon ⟨m, hm, hpm⟩
        exact (hpath p x k hj hjk (not_lt.1 hkx) htail').1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
      rw [closureEdge_above hj hjk]
      refine PD.straightened_eq_of_exits hnodup (hhead x) ?_
      by_cases hor : j < x ∨ ∀ m : Fin W.length, w.length ≤ m.val → ¬ Touches W p m
      · have he : closureEdge W (h.head x, dartAt w x p false) =
            (h.head j, dartAt w j p true) := closureEdge_symm (h.closureEdge_head hj hjk hor)
        change (closureDiagram W).Exits cs (closureEdge W (h.head x, dartAt w x p false)) _
        rw [he]
        exact PD.Exits.done (hhead j)
      · rw [not_or] at hor
        obtain ⟨hkx, htail⟩ := hor
        have htail' : ∃ m : Fin W.length, w.length ≤ m.val ∧ Touches W p m := by
          by_contra hcon
          exact htail fun m hm hpm => hcon ⟨m, hm, hpm⟩
        exact (hpath p j x hj hjk (not_lt.1 hkx) htail').2
  have hover : ∀ (x : Fin w.length) (i : ZMod 4),
      (decide (i + 0 = 1 ∨ i + 0 = 3) == (W.get (h.head x)).2) =
        (decide (i = 1 ∨ i = 3) == (w.get x).2) := by
    intro x i
    rw [add_zero]
    unfold head
    rw [h.snd_eq]
  exact ⟨hloops, h.head_injective, hrange, hedge, hover⟩

end IsWordPrefix

end Braid
