import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.List.Sort
import Canon.Braid.ClosureArcs

/-!
# Cyclic successors and the arcs of a closed braid diagram

The arcs of the closure diagram of a braid word join, at every strand position, each letter
that crosses there to the next such letter, cyclically. The first part of this file describes
the cyclic successor among the indices that satisfy a predicate; the second part describes in
these terms the arcs of the model `Braid.ClosureModel.closureEdge` of the rule for the arcs of
`Braid.closureDiagram`. The statements about the rule itself are in
`Canon/Lemmas/Braid/ClosureDiagram/Arcs.lean`.
-/

section

/-!
## The cyclic successor among the indices that satisfy a predicate

For a predicate `P` on `Fin N`, the list of the indices satisfying `P`, in increasing order,
defines a cyclic permutation of these indices. This part describes the image of an index under
this permutation without any reference to lists: it is the next index after it that satisfies
`P`, or the first index satisfying `P` if there is none after it.

### Main results

* `Braid.IsCyclicNext`: the description of the cyclic successor.
* `Braid.isCyclicNext_formPerm`: the permutation defined by the list sends an index to its
  cyclic successor.
* `Braid.IsCyclicNext.unique`: the cyclic successor is unique.
* `Braid.IsCyclicNext.map_of_strictMonoOn`, `Braid.IsCyclicNext.shift`: cyclic successors are
  preserved by a bijection of the indices that is increasing on the indices satisfying `P`, and
  by the cyclic shift that moves the first index to the end.
* `Braid.IsCyclicNext.castLE_of_lt`, `Braid.IsCyclicNext.castLE_of_tail_empty`,
  `Braid.IsCyclicNext.castLE_tail_first`, `Braid.IsCyclicNext.tail_last_castLE`: cyclic
  successors when further indices are added after the last one.
-/

namespace Braid

variable {N : ℕ}

/-- The index `k` is the cyclic successor of the index `j` among the indices satisfying `P`: it
satisfies `P`, and either it is the first such index after `j`, or no index after `j` satisfies
`P` and `k` is the first index of all that satisfies `P`. -/
def IsCyclicNext (P : Fin N → Prop) (j k : Fin N) : Prop :=
  P k ∧ ((j < k ∧ ∀ m, j < m → m < k → ¬ P m) ∨
    (k ≤ j ∧ (∀ m, j < m → ¬ P m) ∧ ∀ m, m < k → ¬ P m))

/-- The cyclic successor of an index is unique. -/
theorem IsCyclicNext.unique {P : Fin N → Prop} {j k k' : Fin N} (h : IsCyclicNext P j k)
    (h' : IsCyclicNext P j k') : k = k' := by
  obtain ⟨hk, h | h⟩ := h <;> obtain ⟨hk', h' | h'⟩ := h'
  · rcases lt_trichotomy k k' with hlt | heq | hgt
    · exact absurd hk (h'.2 k h.1 hlt)
    · exact heq
    · exact absurd hk' (h.2 k' h'.1 hgt)
  · exact absurd hk (h'.2.1 k h.1)
  · exact absurd hk' (h.2.1 k' h'.1)
  · rcases lt_trichotomy k k' with hlt | heq | hgt
    · exact absurd hk (h'.2.2 k hlt)
    · exact heq
    · exact absurd hk' (h.2.2 k' hgt)

/-- The permutation defined by the increasing list of the indices satisfying `P` sends an index
satisfying `P` to its cyclic successor. -/
theorem isCyclicNext_formPerm (P : Fin N → Prop) [DecidablePred P] {j : Fin N} (hj : P j) :
    IsCyclicNext P j (((List.finRange N).filter fun m => P m).formPerm j) := by
  set l := (List.finRange N).filter fun m => P m with hl
  have hmem : ∀ m, m ∈ l ↔ P m := fun m => by simp [hl]
  have hsorted : l.SortedLT :=
    ((List.sortedLT_finRange N).pairwise.filter _).sortedLT
  have hmono : StrictMono l.get := hsorted.strictMono_get
  have hnodup : l.Nodup := hsorted.nodup
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem ((hmem j).2 hj)
  rw [List.formPerm_apply_getElem l hnodup a ha]
  have hlt : (a + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  refine ⟨(hmem _).1 (List.getElem_mem hlt), ?_⟩
  by_cases hlast : a + 1 < l.length
  · left
    have hmod : (a + 1) % l.length = a + 1 := Nat.mod_eq_of_lt hlast
    have h1 : l[a] < l[(a + 1) % l.length] := by
      have := hmono (a := ⟨a, ha⟩) (b := ⟨(a + 1) % l.length, hlt⟩)
        (by simp only [Fin.mk_lt_mk, hmod]; omega)
      simpa using this
    refine ⟨h1, fun m hm1 hm2 hPm => ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem ((hmem m).2 hPm)
    have hab : a < b := by
      by_contra hcon
      have : l.get ⟨b, hb⟩ ≤ l.get ⟨a, ha⟩ := hmono.monotone (by simp only [Fin.mk_le_mk]; omega)
      exact absurd hm1 (not_lt.2 (by simpa using this))
    have hba : b < (a + 1) % l.length := by
      by_contra hcon
      have : l.get ⟨(a + 1) % l.length, hlt⟩ ≤ l.get ⟨b, hb⟩ :=
        hmono.monotone (by simp only [Fin.mk_le_mk]; omega)
      exact absurd hm2 (not_lt.2 (by simpa using this))
    omega
  · right
    have hmod : (a + 1) % l.length = 0 := by
      have : a + 1 = l.length := by omega
      rw [this, Nat.mod_self]
    refine ⟨?_, fun m hm1 hPm => ?_, fun m hm2 hPm => ?_⟩
    · have : l.get ⟨(a + 1) % l.length, hlt⟩ ≤ l.get ⟨a, ha⟩ :=
        hmono.monotone (by simp only [Fin.mk_le_mk, hmod]; omega)
      simpa using this
    · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem ((hmem m).2 hPm)
      have : l.get ⟨b, hb⟩ ≤ l.get ⟨a, ha⟩ := hmono.monotone (by simp only [Fin.mk_le_mk]; omega)
      exact absurd hm1 (not_lt.2 (by simpa using this))
    · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem ((hmem m).2 hPm)
      have : l.get ⟨(a + 1) % l.length, hlt⟩ ≤ l.get ⟨b, hb⟩ :=
        hmono.monotone (by simp only [Fin.mk_le_mk, hmod]; omega)
      exact absurd hm2 (not_lt.2 (by simpa using this))

/-- A bijection of the indices that matches the predicates and is increasing on the indices
satisfying the predicate preserves cyclic successors. -/
theorem IsCyclicNext.map_of_strictMonoOn {N' : ℕ} {P : Fin N → Prop} {P' : Fin N' → Prop}
    (e : Fin N ≃ Fin N') (hP : ∀ m, P' (e m) ↔ P m)
    (hmono : ∀ a b, P a → P b → a < b → e a < e b) {j k : Fin N} (hj : P j)
    (h : IsCyclicNext P j k) : IsCyclicNext P' (e j) (e k) := by
  have hle : ∀ a b, P a → P b → a ≤ b → e a ≤ e b := by
    intro a b ha hb hab
    rcases hab.lt_or_eq with hlt | rfl
    · exact (hmono a b ha hb hlt).le
    · exact le_rfl
  have hlt_of : ∀ a b, P a → P b → e a < e b → a < b := by
    intro a b ha hb hab
    by_contra hcon
    exact absurd hab (not_lt.2 (hle b a hb ha (not_lt.1 hcon)))
  obtain ⟨hk, h | h⟩ := h
  · refine ⟨(hP k).2 hk, Or.inl ⟨hmono j k hj hk h.1, fun m' hm1 hm2 hPm' => ?_⟩⟩
    obtain ⟨m, rfl⟩ := e.surjective m'
    have hPm := (hP m).1 hPm'
    exact h.2 m (hlt_of j m hj hPm hm1) (hlt_of m k hPm hk hm2) hPm
  · refine ⟨(hP k).2 hk, Or.inr ⟨hle k j hk hj h.1, fun m' hm1 hPm' => ?_, fun m' hm2 hPm' => ?_⟩⟩
    · obtain ⟨m, rfl⟩ := e.surjective m'
      have hPm := (hP m).1 hPm'
      exact h.2.1 m (hlt_of j m hj hPm hm1) hPm
    · obtain ⟨m, rfl⟩ := e.surjective m'
      have hPm := (hP m).1 hPm'
      exact h.2.2 m (hlt_of m k hPm hk hm2) hPm

/-- The cyclic shift of the indices that moves the first index to the end and every other index
one step down preserves cyclic successors. -/
theorem IsCyclicNext.shift {N' : ℕ} {P : Fin N → Prop} {P' : Fin N' → Prop}
    (e : Fin N ≃ Fin N') (hN : N = N') (he0 : ∀ m : Fin N, m.val = 0 → (e m).val + 1 = N')
    (hes : ∀ m : Fin N, m.val ≠ 0 → (e m).val + 1 = m.val) (hP : ∀ m, P' (e m) ↔ P m)
    {j k : Fin N} (h : IsCyclicNext P j k) : IsCyclicNext P' (e j) (e k) := by
  have key : ∀ m : Fin N, (m.val = 0 ∧ (e m).val + 1 = N') ∨ (m.val ≠ 0 ∧ (e m).val + 1 = m.val) :=
    fun m => (Nat.eq_zero_or_pos m.val).elim (fun h0 => Or.inl ⟨h0, he0 m h0⟩)
      fun h0 => Or.inr ⟨by omega, hes m (by omega)⟩
  obtain ⟨hk, h | h⟩ := h
  · have hjk : j.val < k.val := h.1
    refine ⟨(hP k).2 hk, ?_⟩
    rcases key j with ⟨hj0, hj1⟩ | ⟨hj0, hj1⟩
    · right
      refine ⟨?_, fun m' hm1 _ => ?_, fun m' hm2 hPm' => ?_⟩
      · have := (e k).isLt
        exact Fin.le_def.2 (by omega)
      · have h1 : (e j).val < m'.val := hm1
        have := m'.isLt
        omega
      · obtain ⟨m, rfl⟩ := e.surjective m'
        have h2 : (e m).val < (e k).val := hm2
        have hkk := key k
        have hmm := key m
        have := (e m).isLt
        refine h.2 m (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 (by omega)) ((hP m).1 hPm')
    · left
      have hkk := key k
      refine ⟨Fin.lt_def.2 (by omega), fun m' hm1 hm2 hPm' => ?_⟩
      obtain ⟨m, rfl⟩ := e.surjective m'
      have h1 : (e j).val < (e m).val := hm1
      have h2 : (e m).val < (e k).val := hm2
      have hmm := key m
      have := (e k).isLt
      refine h.2 m (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 (by omega)) ((hP m).1 hPm')
  · have hkj : k.val ≤ j.val := h.1
    refine ⟨(hP k).2 hk, ?_⟩
    rcases key k with ⟨hk0, hk1⟩ | ⟨hk0, hk1⟩
    · rcases key j with ⟨hj0, hj1⟩ | ⟨hj0, hj1⟩
      · right
        refine ⟨Fin.le_def.2 (by omega), fun m' hm1 _ => ?_, fun m' hm2 hPm' => ?_⟩
        · have h1 : (e j).val < m'.val := hm1
          have := m'.isLt
          omega
        · obtain ⟨m, rfl⟩ := e.surjective m'
          have h2 : (e m).val < (e k).val := hm2
          have hmm := key m
          refine h.2.1 m (Fin.lt_def.2 (by omega)) ((hP m).1 hPm')
      · left
        refine ⟨Fin.lt_def.2 (by have := j.isLt; omega), fun m' hm1 hm2 hPm' => ?_⟩
        obtain ⟨m, rfl⟩ := e.surjective m'
        have h1 : (e j).val < (e m).val := hm1
        have h2 : (e m).val < (e k).val := hm2
        have hmm := key m
        refine h.2.1 m (Fin.lt_def.2 (by omega)) ((hP m).1 hPm')
    · have hj0 : j.val ≠ 0 := by omega
      have hj1 := hes j hj0
      right
      refine ⟨Fin.le_def.2 (by omega), fun m' hm1 hPm' => ?_, fun m' hm2 hPm' => ?_⟩
      · obtain ⟨m, rfl⟩ := e.surjective m'
        have h1 : (e j).val < (e m).val := hm1
        rcases key m with ⟨hm0, _⟩ | ⟨hm0, hm3⟩
        · exact h.2.2 m (Fin.lt_def.2 (by omega)) ((hP m).1 hPm')
        · exact h.2.1 m (Fin.lt_def.2 (by omega)) ((hP m).1 hPm')
      · obtain ⟨m, rfl⟩ := e.surjective m'
        have h2 : (e m).val < (e k).val := hm2
        have hmm := key m
        have := (e m).isLt
        have := k.isLt
        refine h.2.2 m (Fin.lt_def.2 (by omega)) ((hP m).1 hPm')

/-- An index that satisfies the predicate, lies after `m` and has no index satisfying the
predicate between `m` and itself is the cyclic successor of `m`. -/
theorem isCyclicNext_of_val_lt {Q : Fin N → Prop} {m m' : Fin N} (hQ : Q m')
    (hlt : m.val < m'.val)
    (hbetween : ∀ m'' : Fin N, m.val < m''.val → m''.val < m'.val → ¬ Q m'') :
    IsCyclicNext Q m m' :=
  ⟨hQ, Or.inl ⟨hlt, fun m'' h1 h2 => hbetween m'' h1 h2⟩⟩

/-- If no index after `m` satisfies the predicate, the first index satisfying it is the cyclic
successor of `m`. -/
theorem isCyclicNext_of_val_le {Q : Fin N → Prop} {m m' : Fin N} (hQ : Q m')
    (hle : m'.val ≤ m.val) (hafter : ∀ m'' : Fin N, m.val < m''.val → ¬ Q m'')
    (hbefore : ∀ m'' : Fin N, m''.val < m'.val → ¬ Q m'') : IsCyclicNext Q m m' :=
  ⟨hQ, Or.inr ⟨hle, fun m'' h1 => hafter m'' h1, fun m'' h1 => hbefore m'' h1⟩⟩

section Prefix

variable {M : ℕ} {P : Fin N → Prop} {Q : Fin M → Prop} (hNM : N ≤ M)
  (hPQ : ∀ j, Q (Fin.castLE hNM j) ↔ P j)

include hPQ

/-- A cyclic successor that lies after its index stays the cyclic successor when further
indices are added at the end. -/
theorem IsCyclicNext.castLE_of_lt {j k : Fin N} (h : IsCyclicNext P j k) (hjk : j < k) :
    IsCyclicNext Q (Fin.castLE hNM j) (Fin.castLE hNM k) := by
  obtain ⟨hk, h | h⟩ := h
  · refine isCyclicNext_of_val_lt ((hPQ k).2 hk) hjk fun m'' h1 h2 hQ => ?_
    have hlt : m''.val < N := lt_trans h2 k.isLt
    have e : m'' = Fin.castLE hNM ⟨m''.val, hlt⟩ := Fin.ext rfl
    rw [e] at hQ
    exact h.2 ⟨m''.val, hlt⟩ h1 h2 ((hPQ _).1 hQ)
  · exact absurd hjk (not_lt.2 h.1)

/-- Cyclic successors are not changed by adding at the end indices that do not satisfy the
predicate. -/
theorem IsCyclicNext.castLE_of_tail_empty {j k : Fin N} (h : IsCyclicNext P j k)
    (hQ : ∀ m : Fin M, N ≤ m.val → ¬ Q m) :
    IsCyclicNext Q (Fin.castLE hNM j) (Fin.castLE hNM k) := by
  by_cases hjk : j < k
  · exact h.castLE_of_lt hNM hPQ hjk
  obtain ⟨hk, h | h⟩ := h
  · exact absurd h.1 hjk
  · refine isCyclicNext_of_val_le ((hPQ k).2 hk) h.1 (fun m'' h1 hQ' => ?_) fun m'' h1 hQ' => ?_
    · by_cases hlt : m''.val < N
      · have e : m'' = Fin.castLE hNM ⟨m''.val, hlt⟩ := Fin.ext rfl
        rw [e] at hQ'
        exact h.2.1 ⟨m''.val, hlt⟩ h1 ((hPQ _).1 hQ')
      · exact hQ m'' (not_lt.1 hlt) hQ'
    · have hlt : m''.val < N := lt_trans h1 k.isLt
      have e : m'' = Fin.castLE hNM ⟨m''.val, hlt⟩ := Fin.ext rfl
      rw [e] at hQ'
      exact h.2.2 ⟨m''.val, hlt⟩ h1 ((hPQ _).1 hQ')

/-- If the cyclic successor of the last index satisfying the predicate is the first one, then
after further indices are added at the end its cyclic successor is the first added index that
satisfies the predicate. -/
theorem IsCyclicNext.castLE_tail_first {j k : Fin N} (h : IsCyclicNext P j k) (hkj : k ≤ j)
    {m : Fin M} (hm : N ≤ m.val) (hQm : Q m)
    (hfirst : ∀ m' : Fin M, N ≤ m'.val → m'.val < m.val → ¬ Q m') :
    IsCyclicNext Q (Fin.castLE hNM j) m := by
  obtain ⟨hk, h | h⟩ := h
  · exact absurd h.1 (not_lt.2 hkj)
  · refine isCyclicNext_of_val_lt hQm (lt_of_lt_of_le j.isLt hm) fun m'' h1 h2 hQ' => ?_
    by_cases hlt : m''.val < N
    · have e : m'' = Fin.castLE hNM ⟨m''.val, hlt⟩ := Fin.ext rfl
      rw [e] at hQ'
      exact h.2.1 ⟨m''.val, hlt⟩ h1 ((hPQ _).1 hQ')
    · exact hfirst m'' (not_lt.1 hlt) h2 hQ'

/-- If the cyclic successor of the last index satisfying the predicate is the first one, then
after further indices are added at the end this first index is the cyclic successor of the last
added index that satisfies the predicate. -/
theorem IsCyclicNext.tail_last_castLE {j k : Fin N} (h : IsCyclicNext P j k) (hkj : k ≤ j)
    {m : Fin M} (hm : N ≤ m.val) (hlast : ∀ m' : Fin M, m.val < m'.val → ¬ Q m') :
    IsCyclicNext Q m (Fin.castLE hNM k) := by
  obtain ⟨hk, h | h⟩ := h
  · exact absurd h.1 (not_lt.2 hkj)
  · refine isCyclicNext_of_val_le ((hPQ k).2 hk) (le_of_lt (lt_of_lt_of_le k.isLt hm)) hlast
      fun m'' h1 hQ' => ?_
    have hlt : m''.val < N := lt_trans h1 k.isLt
    have e : m'' = Fin.castLE hNM ⟨m''.val, hlt⟩ := Fin.ext rfl
    rw [e] at hQ'
    exact h.2.2 ⟨m''.val, hlt⟩ h1 ((hPQ _).1 hQ')

end Prefix

end Braid


end

section

/-!
## The arcs of a closed braid diagram

The arcs of a closed braid diagram, in the model `Braid.ClosureModel.closureEdge w` of their
rule, are described without lists: the dart below the crossing of a letter, at a strand position
`p`, is joined to the dart above the crossing of the cyclically next letter of the word that
crosses at `p`.

### Main results

* `Braid.ClosureModel.closureEdge_below`, `Braid.ClosureModel.closureEdge_above`: the two ends
  of the arc between a letter and its cyclic successor at a strand position.
* `Braid.ClosureModel.exists_below_or_above`: every dart is the lower end or the upper end of
  such an arc.
-/

namespace Braid

variable {n : ℕ}

/-- The letter of the word `w` with index `j` crosses at the strand position `p`. -/
abbrev Touches (w : List (Fin (n - 1) × Bool)) (p : ℕ) (j : Fin w.length) : Prop :=
  p = (w.get j).1.val ∨ p = (w.get j).1.val + 1

namespace ClosureModel

/-- The next letter crossing at a strand position is the cyclic successor among the letters that
cross there. -/
theorem isCyclicNext_nextLetterAt (w : List (Fin (n - 1) × Bool)) {p : ℕ} {j : Fin w.length}
    (hj : Touches w p j) : IsCyclicNext (Touches w p) j (nextLetterAt w p j) :=
  isCyclicNext_formPerm (Touches w p) hj

/-- The cyclic successor of a letter among the letters crossing at a strand position is the next
letter crossing there. -/
theorem nextLetterAt_eq {w : List (Fin (n - 1) × Bool)} {p : ℕ} {j k : Fin w.length}
    (hj : Touches w p j) (h : IsCyclicNext (Touches w p) j k) : nextLetterAt w p j = k :=
  (isCyclicNext_nextLetterAt w hj).unique h

/-- The arc that leaves the crossing of a letter downwards at the strand position `p` ends above
the crossing of the cyclically next letter that crosses at `p`. -/
theorem closureEdge_below {w : List (Fin (n - 1) × Bool)} {p : ℕ} {j k : Fin w.length}
    (hj : Touches w p j) (h : IsCyclicNext (Touches w p) j k) :
    closureEdge w (j, dartAt w j p true) = (k, dartAt w k p false) := by
  have hmem : j ∈ lettersAt w p := (mem_lettersAt w p j).2 hj
  have hpos : dartPosition w (j, dartAt w j p true) = p := dartPosition_dartAt w hmem true
  have hlow : dartAt w j p true = 0 ∨ dartAt w j p true = 3 := (dartAt_below_iff w j p true).2 rfl
  have h1 : closureEdge w (j, dartAt w j p true) =
      (nextLetterAt w (dartPosition w (j, dartAt w j p true)) j,
        dartAt w (nextLetterAt w (dartPosition w (j, dartAt w j p true)) j)
          (dartPosition w (j, dartAt w j p true)) false) := if_pos hlow
  rw [h1, hpos, nextLetterAt_eq hj h]

/-- The arc that leaves the crossing of a letter upwards at the strand position `p` ends below
the crossing of the letter of which it is the cyclic successor at `p`. -/
theorem closureEdge_above {w : List (Fin (n - 1) × Bool)} {p : ℕ} {j k : Fin w.length}
    (hj : Touches w p j) (h : IsCyclicNext (Touches w p) j k) :
    closureEdge w (k, dartAt w k p false) = (j, dartAt w j p true) := by
  rw [← closureEdge_below hj h, closureEdge_closureEdge]

/-- Every dart of a closed braid diagram is the lower end or the upper end of the arc between a
letter and its cyclic successor at some strand position. -/
theorem exists_below_or_above (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    ∃ (p : ℕ) (j k : Fin w.length), Touches w p j ∧ IsCyclicNext (Touches w p) j k ∧
      (d = (j, dartAt w j p true) ∨ d = (k, dartAt w k p false)) := by
  have hmem : d.1 ∈ lettersAt w (dartPosition w d) := mem_lettersAt_dartPosition w d
  have htouch : Touches w (dartPosition w d) d.1 := (mem_lettersAt w _ _).1 hmem
  have hd := dartAt_dartPosition w d
  by_cases hlow : d.2 = 0 ∨ d.2 = 3
  · refine ⟨dartPosition w d, d.1, nextLetterAt w (dartPosition w d) d.1, htouch,
      isCyclicNext_nextLetterAt w htouch, Or.inl ?_⟩
    rw [decide_eq_true hlow] at hd
    exact Prod.ext rfl hd.symm
  · have hmem' : (nextLetterAt w (dartPosition w d)).symm d.1 ∈ lettersAt w (dartPosition w d) := by
      apply List.formPerm_mem_iff_mem.1
      change nextLetterAt w (dartPosition w d) ((nextLetterAt w (dartPosition w d)).symm d.1) ∈ _
      rw [Equiv.apply_symm_apply]
      exact hmem
    have htouch' := (mem_lettersAt w _ _).1 hmem'
    have hnext := isCyclicNext_nextLetterAt w htouch'
    rw [Equiv.apply_symm_apply] at hnext
    refine ⟨dartPosition w d, (nextLetterAt w (dartPosition w d)).symm d.1, d.1, htouch', hnext,
      Or.inr ?_⟩
    rw [decide_eq_false hlow] at hd
    exact Prod.ext rfl hd.symm

end ClosureModel

end Braid


end
