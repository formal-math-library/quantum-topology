import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Congruence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Walks

/-!
# A diagram cut at a cut is a linked stack

A diagram whose levels are those of a diagram followed by those of another one with the middle
word in common is their linked stack: every component runs through one orbit of linked pieces.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.exists_isLinkedStack`
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace QTangleDecomposition

variable {X Y Z : Type}

/-- A diagram has finitely many components. -/
theorem finite_components (D : QTangleDecomposition X) : Finite X := by
  refine Finite.of_injective (β := {s // s ∈ (QTangle.points D.top D.levels).toFinset})
    (fun x => ⟨_, List.mem_toFinset.mpr ((D.walk_nodup x).2 _ (D.walk_head_mem x))⟩)
    fun x y e => ?_
  have e' := congrArg Subtype.val e
  exact (D.covers _ ((D.walk_nodup x).2 _ (D.walk_head_mem x))).unique (D.walk_head_mem x)
    (by simp only at e'; rw [e']; exact D.walk_head_mem y)

variable (A : QTangleDecomposition Y) (B : QTangleDecomposition Z)

/-- The piece after a given one in a stack. -/
def linkNext (t : Y ⊕ Z) : Option (Y ⊕ Z) := by
  classical exact if h : ∃ t', Link A B t t' then some h.choose else none

theorem linkNext_eq_some {t t' : Y ⊕ Z} : linkNext A B t = some t' ↔ Link A B t t' := by
  unfold linkNext
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun hl => congrArg some (h.choose_spec.right_unique hl)⟩
  · simp only [false_iff]
    exact fun hl => h ⟨t', hl⟩

theorem isPartialInjection_linkNext [Fintype Y] [Fintype Z] :
    IsPartialInjection (linkNext A B) Finset.univ :=
  ⟨fun _ _ _ _ => Finset.mem_univ _, fun _ _ _ _ _ h h' =>
    left_unique_link ((linkNext_eq_some A B).mp h) ((linkNext_eq_some A B).mp h')⟩

/-- All points of a piece of a stack, the middle line included, the cuts counted in the stack. -/
def fullPoints : Y ⊕ Z → List (ℕ × ℕ) :=
  Sum.elim A.walk fun z => (B.walk z).map fun s => (A.levels.length + s.1, s.2)

/-- The point on the middle line with which a piece of the upper diagram begins. -/
def leadPoints : Y ⊕ Z → List (ℕ × ℕ)
  | .inl y => if A.closed y = false ∧ (A.entryPlace y).1 = false then
      [(A.walk y).head (A.walk_ne_nil y)] else []
  | .inr _ => []

/-- The point on the middle line with which a piece of the upper diagram ends. -/
def trailPoints : Y ⊕ Z → List (ℕ × ℕ)
  | .inl y => if A.closed y = false ∧ (A.exitPlace y).1 = false then
      [(A.walk y).getLast (A.walk_ne_nil y)] else []
  | .inr _ => []

/-- The points along linked pieces, each middle point once. -/
def joinPoints : List (Y ⊕ Z) → List (ℕ × ℕ)
  | [] => []
  | [t] => fullPoints A B t
  | t :: l => (fullPoints A B t).dropLast ++ joinPoints l

theorem fullPoints_ne_nil (t : Y ⊕ Z) : fullPoints A B t ≠ [] := by
  rcases t with y | z <;> simp [fullPoints, A.walk_ne_nil, B.walk_ne_nil]

/-- The middle line of a stack carries the same directions on both sides. -/
theorem getD_dirs_middle (hm : A.bottom = B.top) :
    (QTangle.dirs A.top A.levels).getD A.levels.length [] =
      (QTangle.dirs B.top B.levels).getD 0 [] := by
  have e : (A.top :: A.levels.map Kontsevich.Level.bottom)[A.levels.length]? = some B.top := by
    rw [← A.joins, List.getElem?_append_right (by simp)]
    simp [hm]
  simp only [QTangle.dirs, List.getD_eq_getElem?_getD, List.getElem?_map, e,
    List.getElem?_cons_zero]

variable {A B} {D : QTangleDecomposition X}

theorem entryPlace_fst (y : Y) :
    (A.entryPlace y).1 = !A.isUp ((A.walk y).head (A.walk_ne_nil y)) := by
  simp [entryPlace, List.head?_eq_some_head (A.walk_ne_nil y)]

theorem exitPlace_fst (y : Y) :
    (A.exitPlace y).1 = A.isUp ((A.walk y).getLast (A.walk_ne_nil y)) := by
  simp [exitPlace, List.getLast?_eq_getLast_of_ne_nil (A.walk_ne_nil y)]

theorem head_eq (y : Y) (h : A.closed y = false) : (A.walk y).head (A.walk_ne_nil y) =
    (if (A.entryPlace y).1 then 0 else A.levels.length, (A.entryPlace y).2) := by
  rw [← A.head_eq_of_entryPlace h]
  simp [List.head?_eq_some_head (A.walk_ne_nil y)]

theorem getLast_eq (y : Y) (h : A.closed y = false) : (A.walk y).getLast (A.walk_ne_nil y) =
    (if (A.exitPlace y).1 then 0 else A.levels.length, (A.exitPlace y).2) := by
  rw [← A.last_eq_of_exitPlace h]
  simp [List.getLast?_eq_getLast_of_ne_nil (A.walk_ne_nil y)]

/-- A piece meets the bottom line only where it begins upwards or ends downwards. -/
theorem at_bottom {y : Y} {s : ℕ × ℕ} (hs : s ∈ A.walk y) (hb : s.1 = A.levels.length) :
    A.closed y = false ∧
      ((s = (A.walk y).head (A.walk_ne_nil y) ∧ (A.entryPlace y).1 = false) ∨
        (s = (A.walk y).getLast (A.walk_ne_nil y) ∧ (A.exitPlace y).1 = false)) := by
  have hp := (A.walk_nodup y).2 s hs
  have huniq : ∀ y', s ∈ A.walk y' → y' = y := fun y' h' => (A.covers s hp).unique h' hs
  rcases Bool.eq_false_or_eq_true (A.isUp s) with hu | hu
  · obtain ⟨y', hy', e⟩ := A.exists_arc_of_enters hp (by
      have : QTangle.isUp A.top A.levels s = true := hu
      simp [QTangle.enters, this, hb])
    obtain rfl := huniq y' (e ▸ List.head_mem _)
    exact ⟨hy', Or.inl ⟨e.symm, by rw [entryPlace_fst, e, hu]; rfl⟩⟩
  · obtain ⟨y', hy', e⟩ := A.exists_arc_of_next?_eq_none hp (by
      have : QTangle.isUp A.top A.levels s = false := hu
      simp [QTangle.next?, this, hb])
    obtain rfl := huniq y' (e ▸ List.getLast_mem _)
    exact ⟨hy', Or.inr ⟨e.symm, by rw [exitPlace_fst, e, hu]⟩⟩

/-- The points of a piece: a middle point in front, those of the stack, a middle point behind. -/
theorem fullPoints_eq (t : Y ⊕ Z) :
    fullPoints A B t = leadPoints A t ++ stackPoints A B t ++ trailPoints A t := by
  rcases t with y | z
  swap
  · simp [fullPoints, leadPoints, stackPoints, trailPoints]
  simp only [fullPoints, leadPoints, stackPoints, trailPoints, Sum.elim_inl]
  have hp : ∀ s ∈ A.walk y, s.1 ≤ A.levels.length := fun s hs =>
    (mem_points_iff.mp ((A.walk_nodup y).2 s hs)).1
  have hfilter : ∀ l : List (ℕ × ℕ), (∀ s ∈ l, s ∈ A.walk y ∧ s.1 ≠ A.levels.length) →
      (l.filter fun s => decide (s.1 < A.levels.length)) = l := fun l hl =>
    List.filter_eq_self.mpr fun s hs => by
      have := hp s (hl s hs).1
      have := (hl s hs).2
      simp
      omega
  have hne := A.walk_ne_nil y
  by_cases hlead : A.closed y = false ∧ (A.entryPlace y).1 = false
  · have h1 : ((A.walk y).head hne).1 = A.levels.length := by rw [head_eq y hlead.1, hlead.2]; simp
    by_cases htrail : A.closed y = false ∧ (A.exitPlace y).1 = false
    · have h2 : ((A.walk y).getLast hne).1 = A.levels.length := by
        rw [getLast_eq y htrail.1, htrail.2]; simp
      have hlt : (A.walk y).tail ≠ [] := fun e => by
        have h : (A.walk y).head hne = (A.walk y).getLast hne := by
          obtain ⟨a, l, hw⟩ := List.exists_cons_of_ne_nil hne
          obtain rfl : l = [] := by simpa [hw] using e
          simp [hw]
        have := entryPlace_fst (A := A) y
        rw [hlead.2, h, ← exitPlace_fst, htrail.2] at this
        cases this
      rw [if_pos hlead, if_pos htrail]
      have hnd := (A.walk_nodup y).1
      obtain ⟨a, m, z, hw⟩ : ∃ a m z, A.walk y = a :: (m ++ [z]) := by
        rcases hw : A.walk y with _ | ⟨a, l⟩
        · exact absurd hw hne
        · exact ⟨a, l.dropLast, l.getLast (by simpa [hw] using hlt),
            by rw [List.dropLast_append_getLast]⟩
      have hm : ∀ s ∈ m, s ∈ A.walk y ∧ s.1 ≠ A.levels.length := fun s hs => by
        refine ⟨by simp [hw, hs], fun e => ?_⟩
        rw [hw, List.nodup_cons, List.nodup_append] at hnd
        rcases (at_bottom (A := A) (y := y) (by simp [hw, hs]) e).2 with ⟨e', -⟩ | ⟨e', -⟩
        · simp only [hw, List.head_cons] at e'
          exact hnd.1 (e' ▸ List.mem_append_left _ hs)
        · simp [hw] at e'
          exact hnd.2.2.2 s hs z (by simp) e'
      simp [hw] at h1 h2 ⊢
      simp [List.filter_append, h1, h2, hfilter m hm]
    · rw [if_pos hlead, if_neg htrail, List.append_nil]
      obtain ⟨a, l, hw⟩ := List.exists_cons_of_ne_nil hne
      have hl' : ∀ s ∈ l, s ∈ A.walk y ∧ s.1 ≠ A.levels.length := fun s hs => by
        refine ⟨by simp [hw, hs], fun e => ?_⟩
        rcases (at_bottom (A := A) (y := y) (by simp [hw, hs]) e).2 with ⟨e', -⟩ | ⟨-, e'⟩
        · simp only [hw, List.head_cons] at e'
          exact (List.nodup_cons.mp (hw ▸ (A.walk_nodup y).1)).1 (e' ▸ hs)
        · exact htrail ⟨hlead.1, e'⟩
      simp [hw] at h1
      simp [h1, hfilter l hl', hw]
  · rw [if_neg hlead, List.nil_append]
    by_cases htrail : A.closed y = false ∧ (A.exitPlace y).1 = false
    · rw [if_pos htrail]
      have h2 : ((A.walk y).getLast hne).1 = A.levels.length := by
        rw [getLast_eq y htrail.1, htrail.2]; simp
      have hm : ∀ s ∈ (A.walk y).dropLast, s ∈ A.walk y ∧ s.1 ≠ A.levels.length := fun s hs => by
        refine ⟨List.mem_of_mem_dropLast hs, fun e => ?_⟩
        rcases (at_bottom (A := A) (y := y) (List.mem_of_mem_dropLast hs) e).2 with
          ⟨-, e'⟩ | ⟨e', -⟩
        · exact hlead ⟨htrail.1, e'⟩
        · have hnd := (A.walk_nodup y).1
          rw [← List.dropLast_append_getLast hne, List.nodup_append] at hnd
          exact hnd.2.2 s hs _ (by simp) e'
      conv_rhs => arg 1; rw [← List.dropLast_append_getLast hne]
      rw [List.filter_append, hfilter _ hm, List.filter_singleton]
      simp [h2, List.dropLast_append_getLast]
    · rw [if_neg htrail, List.append_nil, hfilter]
      intro s hs
      refine ⟨hs, fun e => ?_⟩
      obtain ⟨hc, ⟨-, e'⟩ | ⟨-, e'⟩⟩ := at_bottom (A := A) hs e
      · exact hlead ⟨hc, e'⟩
      · exact htrail ⟨hc, e'⟩

variable (hl : D.levels = A.levels ++ B.levels) (ht : D.top = A.top) (hm : A.bottom = B.top)
include hl ht

theorem dirs_upper {j : ℕ} (hj : j ≤ A.levels.length) :
    (QTangle.dirs D.top D.levels).getD j [] = (QTangle.dirs A.top A.levels).getD j [] := by
  unfold QTangle.dirs
  rw [hl, ht, List.map_append, ← List.cons_append, List.map_append,
    List.getD_append _ _ _ _ (by simpa using Nat.lt_succ_of_le hj)]

/-- Successors in the upper diagram are successors in the stack. -/
theorem next?_upper {s u : ℕ × ℕ} (hs : s ∈ QTangle.points A.top A.levels)
    (e : QTangle.next? A.top A.levels s = some u) : QTangle.next? D.top D.levels s = some u := by
  have hk := (mem_points_iff.mp hs).1
  have hup : QTangle.isUp D.top D.levels s = QTangle.isUp A.top A.levels s := by
    unfold QTangle.isUp; rw [dirs_upper hl ht hk]
  unfold QTangle.next? at e ⊢
  rw [hup, show QTangle.rows D.levels = QTangle.rows A.levels ++ QTangle.rows B.levels by
    simp [QTangle.rows, hl], hl, List.length_append]
  rcases Bool.eq_false_or_eq_true (QTangle.isUp A.top A.levels s) with h | h <;>
    simp only [h, if_true, Bool.false_eq_true, if_false] at e ⊢
  · split_ifs at e with h0
    rw [if_neg h0, List.getD_append _ _ _ _ (by simp [QTangle.rows]; omega)]
    exact e
  · split_ifs at e with h0
    rw [if_pos (by omega), List.getD_append _ _ _ _ (by simpa [QTangle.rows] using h0)]
    exact e

include hm

theorem dirs_lower (j : ℕ) :
    (QTangle.dirs D.top D.levels).getD (A.levels.length + j) [] =
      (QTangle.dirs B.top B.levels).getD j [] := by
  have e : (D.top :: D.levels.map Kontsevich.Level.bottom)[A.levels.length + j]? =
      (B.top :: B.levels.map Kontsevich.Level.bottom)[j]? := by
    rw [hl, ht, List.map_append, ← List.cons_append]
    rcases j with _ | j
    · rw [List.getElem?_append_left (by simp), ← A.joins,
        List.getElem?_append_right (by simp)]
      simp [hm]
    · rw [List.getElem?_append_right (by simp), List.getElem?_cons_succ]
      congr 1
      simp
      omega
  simp only [QTangle.dirs, List.getD_eq_getElem?_getD, List.getElem?_map, e]

theorem isUp_lower (s : ℕ × ℕ) :
    D.isUp (A.levels.length + s.1, s.2) = B.isUp s := by
  unfold QTangleDecomposition.isUp QTangle.isUp
  rw [dirs_lower hl ht hm]

/-- Successors in the lower diagram are successors in the stack. -/
theorem next?_lower {s u : ℕ × ℕ} (e : QTangle.next? B.top B.levels s = some u) :
    QTangle.next? D.top D.levels (A.levels.length + s.1, s.2) =
      some (A.levels.length + u.1, u.2) := by
  have hup := isUp_lower hl ht hm s
  simp only [QTangleDecomposition.isUp] at hup
  have hexit : ∀ (k : ℕ) (d : Bool × ℕ), QTangle.exitPoint (A.levels.length + k) d =
      (A.levels.length + (QTangle.exitPoint k d).1, (QTangle.exitPoint k d).2) := by
    rintro k ⟨d, i⟩
    cases d <;> simp [QTangle.exitPoint, Nat.add_assoc]
  unfold QTangle.next? at e ⊢
  rw [hup, show QTangle.rows D.levels = QTangle.rows A.levels ++ QTangle.rows B.levels by
    simp [QTangle.rows, hl], hl, List.length_append]
  have hlen : (QTangle.rows A.levels).length = A.levels.length := by simp [QTangle.rows]
  rcases Bool.eq_false_or_eq_true (QTangle.isUp B.top B.levels s) with h | h <;>
    simp only [h, if_true, Bool.false_eq_true, if_false] at e ⊢
  · split_ifs at e with h0
    rw [if_neg (by omega), List.getD_append_right _ _ _ _ (by omega), hlen,
      show A.levels.length + s.1 - 1 = A.levels.length + (s.1 - 1) by omega, Nat.add_sub_cancel_left,
      hexit, Option.some.inj e]
  · split_ifs at e with h0
    rw [if_pos (by omega), List.getD_append_right _ _ _ _ (by omega), hlen,
      Nat.add_sub_cancel_left, hexit, Option.some.inj e]

/-- A piece is a chain of successors in the stack. -/
theorem isChain_fullPoints (t : Y ⊕ Z) :
    (fullPoints A B t).IsChain fun s u => QTangle.next? D.top D.levels s = some u := by
  rw [List.isChain_iff_getElem]
  rcases t with y | z <;> simp only [fullPoints, Sum.elim_inl, Sum.elim_inr]
  · intro i hi
    exact next?_upper hl ht ((A.walk_nodup y).2 _ (List.getElem_mem _))
      ((A.isOrbit_walk y).map_getElem i hi)
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact next?_lower hl ht hm ((B.isOrbit_walk z).map_getElem i hi)

omit hl ht hm in
/-- Linked pieces share a point, which the stack gives to the lower one. -/
theorem Link.step {t t' : Y ⊕ Z} (h : Link A B t t') :
    (fullPoints A B t).getLast (fullPoints_ne_nil A B t) =
        (fullPoints A B t').head (fullPoints_ne_nil A B t') ∧
      (fullPoints A B t).dropLast ++ leadPoints A t' = leadPoints A t ++ stackPoints A B t := by
  rcases t with y | z <;> rcases t' with y' | z'
  · exact h.elim
  · obtain ⟨hy, hz, i, hi, hi'⟩ := h
    refine ⟨?_, ?_⟩
    · simp [fullPoints, getLast_eq (A := A) y hy, head_eq (A := B) z' hz, hi, hi']
    · rw [fullPoints_eq]
      simp [trailPoints, leadPoints, hy, hi]
  · obtain ⟨hy, hz, i, hi, hi'⟩ := h
    have e : (A.levels.length + ((B.walk z).getLast (B.walk_ne_nil z)).1,
        ((B.walk z).getLast (B.walk_ne_nil z)).2) = (A.walk y').head (A.walk_ne_nil y') := by
      simp [getLast_eq (A := B) z hz, head_eq (A := A) y' hy, hi, hi']
    refine ⟨by simpa [fullPoints] using e, ?_⟩
    conv_rhs => simp only [leadPoints, stackPoints, Sum.elim_inr, List.nil_append]
    rw [← List.dropLast_append_getLast (l := (B.walk z).map fun s : ℕ × ℕ =>
      (A.levels.length + s.1, s.2)) (by simp [B.walk_ne_nil])]
    simp [fullPoints, leadPoints, hy, hi', e]
  · exact h.elim

/-- The points along linked pieces. -/
theorem joinPoints_spec : ∀ {l : List (Y ⊕ Z)} (hne : l ≠ []), l.IsChain (Link A B) →
    joinPoints A B l =
        leadPoints A (l.head hne) ++ l.flatMap (stackPoints A B) ++
          trailPoints A (l.getLast hne) ∧
      (joinPoints A B l).IsChain (fun s u => QTangle.next? D.top D.levels s = some u) ∧
      ∃ hj : joinPoints A B l ≠ [],
        (joinPoints A B l).head hj = (fullPoints A B (l.head hne)).head (fullPoints_ne_nil A B _) ∧
        (joinPoints A B l).getLast hj =
          (fullPoints A B (l.getLast hne)).getLast (fullPoints_ne_nil A B _) := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons t l ih =>
    intro hne hc
    rcases l with _ | ⟨t', l⟩
    · exact ⟨by simp [joinPoints, fullPoints_eq], isChain_fullPoints hl ht hm t,
        fullPoints_ne_nil A B t, rfl, rfl⟩
    · obtain ⟨hlink, hc⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨e, hchain, hj, hh, hla⟩ := ih (List.cons_ne_nil _ _) hc
      obtain ⟨hshare, hstep⟩ := hlink.step
      simp only [List.head_cons] at e hh ⊢
      have hsplit : (fullPoints A B t).dropLast ++
          [(joinPoints A B (t' :: l)).head hj] = fullPoints A B t := by
        rw [hh, ← hshare, List.dropLast_append_getLast]
      have hj' : (fullPoints A B t).dropLast ++ joinPoints A B (t' :: l) ≠ [] := by simp [hj]
      refine ⟨?_, ?_, hj', ?_, ?_⟩
      · change (fullPoints A B t).dropLast ++ joinPoints A B (t' :: l) = _
        rw [e, List.getLast_cons (List.cons_ne_nil _ _), List.flatMap_cons (x := t)]
        simp only [← List.append_assoc, hstep]
      · change ((fullPoints A B t).dropLast ++ joinPoints A B (t' :: l)).IsChain _
        rw [← List.cons_head_tail hj,
          show ∀ (u : List (ℕ × ℕ)) (a : ℕ × ℕ) (v : List (ℕ × ℕ)), u ++ a :: v = u ++ [a] ++ v
            from fun u a v => by simp]
        refine List.IsChain.append_overlap ?_ ?_ (by simp)
        · rw [hsplit]; exact isChain_fullPoints hl ht hm t
        · rwa [List.singleton_append, List.cons_head_tail]
      · change ((fullPoints A B t).dropLast ++ joinPoints A B (t' :: l)).head hj' = _
        apply Option.some.inj
        rw [← List.head?_eq_some_head, ← List.head?_eq_some_head]
        conv_rhs => rw [← hsplit]
        simp [List.head?_append, List.head?_eq_some_head hj]
      · change ((fullPoints A B t).dropLast ++ joinPoints A B (t' :: l)).getLast hj' = _
        rw [List.getLast_append_of_right_ne_nil _ _ hj, hla]
        simp

omit hl ht in
/-- A piece that ends on the middle line is followed by one. -/
theorem exists_link_from {t : Y ⊕ Z} (hc : Sum.elim A.closed B.closed t = false)
    (he : ¬ EndsOutside A B t) : ∃ t', Link A B t t' := by
  rcases t with y | z
  · have hx : (A.exitPlace y).1 = false := by
      cases h : (A.exitPlace y).1
      · rfl
      · exact absurd ⟨hc, h⟩ he
    have hlast := getLast_eq (A := A) y hc
    rw [hx] at hlast
    simp only [Bool.false_eq_true, if_false] at hlast
    have hmem := (A.walk_nodup y).2 _ (List.getLast_mem (A.walk_ne_nil y))
    have hdown : A.isUp ((A.walk y).getLast (A.walk_ne_nil y)) = false :=
      (exitPlace_fst (A := A) y).symm.trans hx
    rw [hlast] at hmem hdown
    have hd := getD_dirs_middle A B hm
    rw [mem_points_iff] at hmem
    obtain ⟨z, hz, e⟩ := B.exists_arc_of_enters (s := (0, (A.exitPlace y).2))
      (mem_points_iff.mpr ⟨Nat.zero_le _, by rw [← hd]; exact hmem.2⟩)
      (by
        simp only [QTangleDecomposition.isUp, QTangle.isUp, hd] at hdown
        simp only [QTangle.enters, QTangle.isUp]
        simp [hdown, -List.getD_eq_getElem?_getD])
    refine ⟨.inr z, hc, hz, (A.exitPlace y).2, Prod.ext hx rfl, Prod.ext ?_ ?_⟩
    · rw [entryPlace_fst, e]
      simp only [QTangleDecomposition.isUp, QTangle.isUp, hd] at hdown
      simp only [QTangleDecomposition.isUp, QTangle.isUp, hdown]
      rfl
    · simp [entryPlace, List.head?_eq_some_head (B.walk_ne_nil z), e]
  · have hx : (B.exitPlace z).1 = true := by
      cases h : (B.exitPlace z).1
      · exact absurd ⟨hc, h⟩ he
      · rfl
    have hlast := getLast_eq (A := B) z hc
    rw [hx] at hlast
    simp only [if_true] at hlast
    have hmem := (B.walk_nodup z).2 _ (List.getLast_mem (B.walk_ne_nil z))
    have hup : B.isUp ((B.walk z).getLast (B.walk_ne_nil z)) = true :=
      (exitPlace_fst (A := B) z).symm.trans hx
    rw [hlast] at hmem hup
    have hd := getD_dirs_middle A B hm
    rw [mem_points_iff] at hmem
    obtain ⟨y, hy, e⟩ := A.exists_arc_of_enters (s := (A.levels.length, (B.exitPlace z).2))
      (mem_points_iff.mpr ⟨le_rfl, by rw [hd]; exact hmem.2⟩)
      (by
        simp only [QTangleDecomposition.isUp, QTangle.isUp] at hup
        simp only [QTangle.enters, QTangle.isUp, hd]
        simp [hup, -List.getD_eq_getElem?_getD])
    refine ⟨.inl y, hy, hc, (B.exitPlace z).2, Prod.ext hx rfl, Prod.ext ?_ ?_⟩
    · rw [entryPlace_fst, e]
      simp only [QTangleDecomposition.isUp, QTangle.isUp] at hup
      simp only [QTangleDecomposition.isUp, QTangle.isUp, hd, hup]
      rfl
    · simp [entryPlace, List.head?_eq_some_head (A.walk_ne_nil y), e]

omit hl ht in
/-- A piece that begins on the middle line is preceded by one. -/
theorem exists_link_to {t : Y ⊕ Z} (hc : Sum.elim A.closed B.closed t = false)
    (hs : ¬ StartsOutside A B t) : ∃ t', Link A B t' t := by
  rcases t with y | z
  · have hx : (A.entryPlace y).1 = false := by
      cases h : (A.entryPlace y).1
      · rfl
      · exact absurd ⟨hc, h⟩ hs
    have hhead := head_eq (A := A) y hc
    rw [hx] at hhead
    simp only [Bool.false_eq_true, if_false] at hhead
    have hmem := (A.walk_nodup y).2 _ (List.head_mem (A.walk_ne_nil y))
    have hup : A.isUp ((A.walk y).head (A.walk_ne_nil y)) = true := by
      have := entryPlace_fst (A := A) y
      rw [hx] at this
      simpa using this
    rw [hhead] at hmem hup
    have hd := getD_dirs_middle A B hm
    rw [mem_points_iff] at hmem
    simp only [QTangleDecomposition.isUp, QTangle.isUp, hd] at hup
    obtain ⟨z, hz, e⟩ := B.exists_arc_of_next?_eq_none (s := (0, (A.entryPlace y).2))
      (mem_points_iff.mpr ⟨Nat.zero_le _, by rw [← hd]; exact hmem.2⟩)
      (by simp only [QTangle.next?, QTangle.isUp, hup]; simp)
    refine ⟨.inr z, hc, hz, (A.entryPlace y).2, Prod.ext ?_ ?_, Prod.ext hx rfl⟩
    · rw [exitPlace_fst, e]
      exact hup
    · simp [exitPlace, List.getLast?_eq_getLast_of_ne_nil (B.walk_ne_nil z), e]
  · have hx : (B.entryPlace z).1 = true := by
      cases h : (B.entryPlace z).1
      · exact absurd ⟨hc, h⟩ hs
      · rfl
    have hhead := head_eq (A := B) z hc
    rw [hx] at hhead
    simp only [if_true] at hhead
    have hmem := (B.walk_nodup z).2 _ (List.head_mem (B.walk_ne_nil z))
    have hdown : B.isUp ((B.walk z).head (B.walk_ne_nil z)) = false := by
      have := entryPlace_fst (A := B) z
      rw [hx] at this
      simpa using this
    rw [hhead] at hmem hdown
    have hd := getD_dirs_middle A B hm
    rw [mem_points_iff] at hmem
    simp only [QTangleDecomposition.isUp, QTangle.isUp] at hdown
    obtain ⟨y, hy, e⟩ := A.exists_arc_of_next?_eq_none (s := (A.levels.length, (B.entryPlace z).2))
      (mem_points_iff.mpr ⟨le_rfl, by rw [hd]; exact hmem.2⟩)
      (by simp only [QTangle.next?, QTangle.isUp, hd, hdown]; simp)
    refine ⟨.inl y, hy, hc, (B.entryPlace z).2, Prod.ext ?_ ?_, Prod.ext hx rfl⟩
    · rw [exitPlace_fst, e]
      simp only [QTangleDecomposition.isUp, QTangle.isUp, hd, hdown]
    · simp [exitPlace, List.getLast?_eq_getLast_of_ne_nil (A.walk_ne_nil y), e]

/-- Through every piece runs an orbit of linked pieces whose points are an orbit of the stack. -/
theorem exists_linkedOrbit [Fintype Y] [Fintype Z] (t : Y ⊕ Z) :
    ∃ (clX cl : Bool) (L : List (Y ⊕ Z)) (hne : L ≠ []),
      IsOrbit (linkNext A B) Finset.univ cl L ∧ t ∈ L ∧ L.IsChain (Link A B) ∧
      IsOrbit (QTangle.next? D.top D.levels) (QTangle.points D.top D.levels).toFinset clX
        (L.flatMap (stackPoints A B)) ∧
      (clX = false → StartsOutside A B (L.head hne) ∧ EndsOutside A B (L.getLast hne) ∧
        L.flatMap (stackPoints A B) = joinPoints A B L) ∧
      (clX = true → (∃ u, L = [u] ∧ Sum.elim A.closed B.closed u = true) ∨
        Link A B (L.getLast hne) (L.head hne)) := by
  classical
  obtain ⟨cl, L, ho, htL⟩ := exists_isOrbit (isPartialInjection_linkNext A B) (Finset.mem_univ t)
  have hchainOf : ∀ {cl : Bool} {L : List (Y ⊕ Z)}, IsOrbit (linkNext A B) Finset.univ cl L →
      L.IsChain (Link A B) := fun h => h.isChain.imp fun _ _ e => (linkNext_eq_some A B).mp e
  have hsub : ∀ L : List (Y ⊕ Z), ∀ s ∈ L.flatMap (stackPoints A B),
      s ∈ (QTangle.points D.top D.levels).toFinset := by
    intro L s hs
    obtain ⟨u, -, hu⟩ := List.mem_flatMap.mp hs
    rw [List.mem_toFinset, mem_points_iff, hl, List.length_append]
    rcases u with y | z <;>
      simp only [stackPoints, Sum.elim_inl, Sum.elim_inr, List.mem_filter, List.mem_map,
        decide_eq_true_eq] at hu
    · have := mem_points_iff.mp ((A.walk_nodup y).2 s hu.1)
      exact ⟨by omega, by rw [← hl, dirs_upper hl ht this.1]; exact this.2⟩
    · obtain ⟨v, hv, rfl⟩ := hu
      have := mem_points_iff.mp ((B.walk_nodup z).2 v hv)
      exact ⟨by simp only; omega, by simp only; rw [← hl, dirs_lower hl ht hm]; exact this.2⟩
  have hnd : ∀ L : List (Y ⊕ Z), L.Nodup → (L.flatMap (stackPoints A B)).Nodup := fun L hL => by
    refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, hL.imp fun hne => disjoint_stackPoints A B hne⟩
    rcases u with y | z
    · exact (A.walk_nodup y).1.filter _
    · exact (B.walk_nodup z).1.map fun a b e => by
        simp only [Prod.mk.injEq, Nat.add_left_cancel_iff] at e
        exact Prod.ext e.1 e.2
  -- a circle of one part
  have hsingle : ∀ u, Sum.elim A.closed B.closed u = true →
      IsOrbit (QTangle.next? D.top D.levels) (QTangle.points D.top D.levels).toFinset true
        ([u].flatMap (stackPoints A B)) := by
    intro u hu
    have e : [u].flatMap (stackPoints A B) = fullPoints A B u := by
      rw [fullPoints_eq]
      rcases u with y | z
      · simp only [Sum.elim_inl] at hu
        simp [leadPoints, trailPoints, hu]
      · simp [leadPoints, trailPoints]
    refine isOrbit_of_isChain (e ▸ fullPoints_ne_nil A B u) (hnd _ (List.nodup_singleton _))
      (hsub _) (e ▸ isChain_fullPoints hl ht hm u) ?_ (by simp)
    simp only [e, if_true]
    rcases u with y | z
    · have h := (A.isOrbit_walk y).map_getLast
      simp only [Sum.elim_inl] at hu
      simp only [hu, if_true] at h
      exact next?_upper hl ht ((A.walk_nodup y).2 _ (List.getLast_mem _)) h
    · have h := (B.isOrbit_walk z).map_getLast
      simp only [Sum.elim_inr] at hu
      simp only [hu, if_true] at h
      simp only [fullPoints, Sum.elim_inr, List.getLast_map, List.head_map]
      exact next?_lower hl ht hm h
  cases cl with
  | false =>
    by_cases hclosed : ∃ u ∈ L, Sum.elim A.closed B.closed u = true
    · obtain ⟨u, hu, huc⟩ := hclosed
      have hLu : L = [u] := by
        have hnolink : ∀ v, ¬ Link A B u v ∧ ¬ Link A B v u := fun v =>
          ⟨fun h => by have := h.interval.1; simp [huc] at this,
            fun h => by have := h.interval.2; simp [huc] at this⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        have hch := List.isChain_iff_getElem.mp (hchainOf ho)
        rcases i with _ | i
        · rcases Nat.lt_or_ge 1 L.length with h1 | h1
          · exact absurd (hch 0 h1) (hnolink _).1
          · rcases L with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp at hi h1 ⊢
        · exact absurd (hch i hi) (hnolink _).2
      subst hLu
      exact ⟨true, false, [u], List.cons_ne_nil _ _, ho, htL, List.isChain_singleton _,
        hsingle u huc, by simp, fun _ => Or.inl ⟨u, rfl, huc⟩⟩
    · push Not at hclosed
      simp only [ne_eq, Bool.not_eq_true] at hclosed
      have hc := hchainOf ho
      have hlast : EndsOutside A B (L.getLast ho.ne_nil) := by
        by_contra he
        obtain ⟨v, hv⟩ := exists_link_from hm (hclosed _ (List.getLast_mem _)) he
        have h := ho.map_getLast
        rw [(linkNext_eq_some A B).mpr hv] at h
        simp at h
      have hfirst : StartsOutside A B (L.head ho.ne_nil) := by
        by_contra hs
        obtain ⟨v, hv⟩ := exists_link_to hm (hclosed _ (List.head_mem _)) hs
        exact ho.not_map_head (Finset.mem_univ v) ((linkNext_eq_some A B).mpr hv)
      obtain ⟨e, hch, hj, hh, hla⟩ := joinPoints_spec hl ht hm ho.ne_nil hc
      have hlead : leadPoints A (L.head ho.ne_nil) = [] := by
        generalize L.head ho.ne_nil = v at hfirst
        rcases v with y | z
        · simp [leadPoints, hfirst.2]
        · rfl
      have htrail : trailPoints A (L.getLast ho.ne_nil) = [] := by
        generalize L.getLast ho.ne_nil = v at hlast
        rcases v with y | z
        · simp [trailPoints, hlast.2]
        · rfl
      rw [hlead, htrail, List.nil_append, List.append_nil] at e
      refine ⟨false, false, L, ho.ne_nil, ho, htL, hc, ?_, fun _ => ⟨hfirst, hlast, e.symm⟩,
        by simp⟩
      have hne : L.flatMap (stackPoints A B) ≠ [] := e ▸ hj
      refine isOrbit_of_isChain hne (hnd _ ho.nodup) (hsub _) (e ▸ hch) ?_ fun _ => ?_
      · simp only [Bool.false_eq_true, if_false, ← e, hla]
        generalize L.getLast ho.ne_nil = v at hlast
        rcases v with y | z
        · obtain ⟨hy, hx⟩ := hlast
          have h0 := getLast_eq (A := A) y hy
          have hu := exitPlace_fst (A := A) y
          rw [hx] at h0 hu
          simp only [fullPoints, Sum.elim_inl]
          have hup : QTangle.isUp D.top D.levels ((A.walk y).getLast (A.walk_ne_nil y)) = true := by
            unfold QTangle.isUp
            rw [dirs_upper hl ht (by rw [h0]; simp)]
            exact hu.symm
          simp only [h0, if_true] at hup ⊢
          simp [QTangle.next?, hup]
        · obtain ⟨hz, hx⟩ := hlast
          have h0 := getLast_eq (A := B) z hz
          have hu := exitPlace_fst (A := B) z
          rw [hx] at h0 hu
          simp only [fullPoints, Sum.elim_inr, List.getLast_map]
          have hup := isUp_lower hl ht hm ((B.walk z).getLast (B.walk_ne_nil z))
          rw [← hu] at hup
          simp only [QTangleDecomposition.isUp] at hup
          simp only [h0, Bool.false_eq_true, if_false] at hup ⊢
          simp [QTangle.next?, hup,
            show D.levels.length = A.levels.length + B.levels.length by simp [hl]]
      · have hmem := hsub L _ (List.head_mem hne)
        refine (QTangle.enters_iff_no_predecessor D.joins (List.mem_toFinset.mp hmem)).mp ?_
        simp only [← e, hh]
        generalize L.head ho.ne_nil = v at hfirst
        rcases v with y | z
        · obtain ⟨hy, hx⟩ := hfirst
          have h0 := head_eq (A := A) y hy
          have hu := entryPlace_fst (A := A) y
          rw [hx] at h0 hu
          simp only [fullPoints, Sum.elim_inl]
          have hup : QTangle.isUp D.top D.levels ((A.walk y).head (A.walk_ne_nil y)) = false := by
            unfold QTangle.isUp
            rw [dirs_upper hl ht (by rw [h0]; simp)]
            simpa [QTangleDecomposition.isUp, QTangle.isUp] using hu
          simp only [h0, if_true] at hup ⊢
          simp [QTangle.enters, hup]
        · obtain ⟨hz, hx⟩ := hfirst
          have h0 := head_eq (A := B) z hz
          have hu := entryPlace_fst (A := B) z
          rw [hx] at h0 hu
          simp only [fullPoints, Sum.elim_inr, List.head_map]
          have hup := isUp_lower hl ht hm ((B.walk z).head (B.walk_ne_nil z))
          rw [show B.isUp ((B.walk z).head (B.walk_ne_nil z)) = true by simpa using hu] at hup
          simp only [QTangleDecomposition.isUp] at hup
          simp only [h0, Bool.false_eq_true, if_false] at hup ⊢
          simp [QTangle.enters, hup,
            show D.levels.length = A.levels.length + B.levels.length by simp [hl]]
  | true =>
    -- begin the cycle with a piece of the lower diagram
    obtain ⟨L', ho', hmem, z, l, hz⟩ : ∃ L', IsOrbit (linkNext A B) Finset.univ true L' ∧
        (∀ u ∈ L, u ∈ L') ∧ ∃ z l, L' = .inr z :: l := by
      rcases L with _ | ⟨u, l⟩
      · exact absurd rfl ho.ne_nil
      rcases u with y | z
      · have hw := (linkNext_eq_some A B).mp (by simpa using ho.map_getLast)
        have hr := ho.rotate ((Sum.inl y :: l).length - 1)
        refine ⟨_, hr, fun u hu => List.mem_rotate.mpr hu, ?_⟩
        generalize hu : (Sum.inl y :: l).getLast (List.cons_ne_nil _ _) = v at hw
        rcases v with y' | z'
        · exact hw.elim
        · refine ⟨z', ((Sum.inl y :: l).rotate ((Sum.inl y :: l).length - 1)).tail, ?_⟩
          conv_lhs => rw [← List.cons_head_tail hr.ne_nil]
          congr 1
          rw [← hu, List.getLast_eq_getElem, List.head_eq_getElem, List.getElem_rotate]
          simp
      · exact ⟨_, ho, fun _ h => h, z, l, rfl⟩
    subst hz
    have hc := hchainOf ho'
    have hw : Link A B ((Sum.inr z :: l).getLast (List.cons_ne_nil _ _)) (.inr z) :=
      (linkNext_eq_some A B).mp (by simpa using ho'.map_getLast)
    obtain ⟨e, hch, hj, hh, hla⟩ := joinPoints_spec hl ht hm (List.cons_ne_nil _ _) hc
    have hshare := hw.step.1
    rw [← hla] at hshare
    simp only [List.head_cons] at hh e
    refine ⟨true, true, Sum.inr z :: l, List.cons_ne_nil _ _, ho', hmem t htL, hc, ?_, by simp,
      fun _ => Or.inr (by simpa using hw)⟩
    have hne : (Sum.inr z :: l).flatMap (stackPoints A B) ≠ [] := by
      simp [stackPoints, B.walk_ne_nil]
    have htrail : trailPoints A ((Sum.inr z :: l).getLast (List.cons_ne_nil _ _)) =
        [((Sum.inr z :: l).flatMap (stackPoints A B)).head hne] := by
      have hfirst : ((Sum.inr z :: l).flatMap (stackPoints A B)).head hne =
          (fullPoints A B (.inr z)).head (fullPoints_ne_nil A B _) := by
        simp [stackPoints, fullPoints, B.walk_ne_nil]
      rw [hfirst]
      have hla' := hw.step.1
      generalize (Sum.inr z :: l).getLast (List.cons_ne_nil _ _) = v at hw hla'
      rcases v with y | z'
      · obtain ⟨hy, -, i, hi, -⟩ := hw
        simp only [trailPoints, hy, hi, and_self, if_true]
        exact congrArg (fun a => [a]) hla'
      · exact hw.elim
    rw [htrail, leadPoints, List.nil_append] at e
    refine isOrbit_of_isChain hne (hnd _ ho'.nodup) (hsub _) ?_ ?_ (by simp)
    · exact (e ▸ hch).left_of_append
    · have := List.isChain_append.mp (e ▸ hch)
      exact this.2.2 _ (List.getLast?_eq_getLast_of_ne_nil hne) _ rfl

/-- **A diagram cut at a cut is a linked stack.** -/
theorem exists_isLinkedStack (hb : D.bottom = B.bottom) : ∃ c, D.IsLinkedStack A B c := by
  classical
  have := A.finite_components
  have := B.finite_components
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite Z
  choose clX cl L hne ho htL hch hP harc hcirc using exists_linkedOrbit (A := A) (B := B) hl ht hm
  -- the piece through the first point of a component
  have hpiece : ∀ x, ∃ t, (D.walk x).headD (0, 0) ∈ stackPoints A B t := by
    intro x
    have hp := mem_points_iff.mp ((D.walk_nodup x).2 _ (D.walk_head_mem x))
    generalize (D.walk x).headD (0, 0) = s at hp
    rw [hl, List.length_append] at hp
    rcases Nat.lt_or_ge s.1 A.levels.length with h | h
    · obtain ⟨y, hy, -⟩ := A.covers s (mem_points_iff.mpr ⟨h.le, by
        rw [← dirs_upper hl ht h.le, hl]; exact hp.2⟩)
      exact ⟨.inl y, by simp [stackPoints, hy, h]⟩
    · obtain ⟨k, hk⟩ : ∃ k, s.1 = A.levels.length + k := ⟨s.1 - A.levels.length, by omega⟩
      obtain ⟨z, hz, -⟩ := B.covers (k, s.2) (mem_points_iff.mpr ⟨by omega, by
        rw [← dirs_lower hl ht hm, ← hk, hl]; exact hp.2⟩)
      exact ⟨.inr z, List.mem_map.mpr ⟨(k, s.2), hz, Prod.ext hk.symm rfl⟩⟩
  choose t₀ ht₀ using hpiece
  have key : ∀ x, D.closed x = clX (t₀ x) ∧ (D.closed x = false →
      D.walk x = (L (t₀ x)).flatMap (stackPoints A B)) ∧
      (D.walk x).IsRotated ((L (t₀ x)).flatMap (stackPoints A B)) := fun x =>
    (D.isOrbit_walk x).sameLegs (QTangle.isPartialInjection_next? D.joins) (hP (t₀ x))
      (D.walk_head_mem x) (List.mem_flatMap.mpr ⟨_, htL (t₀ x), ht₀ x⟩)
  let c : X → List (Y ⊕ Z) := fun x => L (t₀ x)
  have hint : ∀ x, ((∃ u, c x = [u] ∧ Sum.elim A.closed B.closed u = true) ∧ D.closed x = true) ∨
      ∀ u ∈ c x, Sum.elim A.closed B.closed u = false := by
    intro x
    by_cases h : ∃ u, c x = [u] ∧ Sum.elim A.closed B.closed u = true
    · refine Or.inl ⟨h, ?_⟩
      rw [(key x).1]
      obtain ⟨u, hu, huc⟩ := h
      by_contra hf
      rw [Bool.not_eq_true] at hf
      have hs := (harc (t₀ x) hf).1
      change StartsOutside A B ((c x).head (hne (t₀ x))) at hs
      simp only [hu, List.head_cons] at hs
      rcases u with y | z <;> simp only [Sum.elim_inl, Sum.elim_inr] at huc <;>
        simp [StartsOutside, huc] at hs
    · refine Or.inr fun u hu => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      have hch' := List.isChain_iff_getElem.mp (hch (t₀ x))
      rcases Nat.lt_or_ge (i + 1) (c x).length with h1 | h1
      · exact (hch' i h1).interval.1
      · rcases i with _ | i
        · rcases e : clX (t₀ x) with _ | _
          · have hs := (harc (t₀ x) e).1
            rw [List.head_eq_getElem] at hs
            change StartsOutside A B (c x)[0] at hs
            generalize (c x)[0] = v at hs
            rcases v with y | z <;> exact hs.1
          · rcases hcirc (t₀ x) e with h' | h'
            · exact absurd h' h
            · rw [List.head_eq_getElem] at h'
              exact h'.interval.2
        · exact (hch' i hi).interval.2
  have hjoin : IsJoining (skeletonKinds (Sum.elim A.closed B.closed)) (skeletonKinds D.closed) c := by
    refine ⟨⟨fun x => (ho _).nodup, fun x x' hne' u hu hu' => hne' ?_, fun u => ?_⟩, fun x => ?_⟩
    · have hperm := ((ho _).sameLegs (isPartialInjection_linkNext A B) (ho _) hu hu').2.2.perm
      have hmem : (D.walk x).headD (0, 0) ∈ (L (t₀ x')).flatMap (stackPoints A B) :=
        List.mem_flatMap.mpr ⟨_, hperm.mem_iff.mp (htL (t₀ x)), ht₀ x⟩
      exact (D.covers _ ((D.walk_nodup x).2 _ (D.walk_head_mem x))).unique (D.walk_head_mem x)
        ((key x').2.2.perm.mem_iff.mpr hmem)
    · have h0 := List.head_mem (hP u).ne_nil
      generalize ((L u).flatMap (stackPoints A B)).head _ = s at h0
      obtain ⟨x, hx, -⟩ := D.covers s (List.mem_toFinset.mp ((hP u).subset s h0))
      refine ⟨x, ?_⟩
      obtain ⟨a, ha, hsa⟩ := List.mem_flatMap.mp h0
      obtain ⟨a', ha', hsa'⟩ := List.mem_flatMap.mp ((key x).2.2.perm.mem_iff.mp hx)
      obtain rfl : a = a' := by
        by_contra hne'
        exact disjoint_stackPoints A B hne' hsa hsa'
      exact (((ho u).sameLegs (isPartialInjection_linkNext A B) (ho (t₀ x)) ha ha').2.2.perm
        ).mem_iff.mp (htL u)
    · rcases hint x with ⟨⟨u, hu, huc⟩, hx⟩ | h
      · exact Or.inl ⟨u, hu, by simp [skeletonKinds, huc], by simp [skeletonKinds, hx]⟩
      · exact Or.inr ⟨fun u hu => by simp [skeletonKinds, h u hu],
          skeletonKinds_interval_or_circle _ x⟩
  refine ⟨c, ⟨⟨hl, ht, hm, hb, hjoin, fun x => ?_⟩,
    ⟨hjoin, fun x => hne _, fun x => hch _, fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_,
    fun x hx => ?_⟩⟩
  · cases e : D.closed x
    · simpa [skeletonKinds, e, SiteKind.SameLegs] using (key x).2.1 e
    · simpa [skeletonKinds, e, SiteKind.SameLegs] using (key x).2.2
  · exact ⟨(harc _ ((key x).1 ▸ hx)).1, (harc _ ((key x).1 ▸ hx)).2.1⟩
  · exact hcirc _ ((key x).1 ▸ hx)
  · obtain ⟨hs, -, e⟩ := harc _ ((key x).1 ▸ hx)
    have hw := ((key x).2.1 hx).trans e
    obtain ⟨-, -, hj, hh, -⟩ := joinPoints_spec hl ht hm (hne _) (hch (t₀ x))
    have he : (D.walk x).head (D.walk_ne_nil x) =
        (fullPoints A B ((c x).head (hne _))).head (fullPoints_ne_nil A B _) := by
      rw [← hh]; simp [hw]
    change D.entryPlace x = Sum.elim A.entryPlace B.entryPlace ((c x).head (hne _))
    simp only [entryPlace, List.headD_eq_head?_getD, List.head?_eq_some_head (D.walk_ne_nil x), he]
    generalize (c x).head (hne _) = v
    rcases v with y | z
    · simp [fullPoints, entryPlace, List.head?_eq_some_head (A.walk_ne_nil y), QTangleDecomposition.isUp,
        QTangle.isUp, dirs_upper hl ht (mem_points_iff.mp ((A.walk_nodup y).2 _
          (List.head_mem (A.walk_ne_nil y)))).1, -List.getD_eq_getElem?_getD]
    · simp [fullPoints, entryPlace, List.head?_eq_some_head (B.walk_ne_nil z),
        isUp_lower hl ht hm]
  · obtain ⟨-, hle, e⟩ := harc _ ((key x).1 ▸ hx)
    have hw := ((key x).2.1 hx).trans e
    obtain ⟨-, -, hj, -, hla⟩ := joinPoints_spec hl ht hm (hne _) (hch (t₀ x))
    have he : (D.walk x).getLast (D.walk_ne_nil x) =
        (fullPoints A B ((c x).getLast (hne _))).getLast (fullPoints_ne_nil A B _) := by
      rw [← hla]; simp [hw]
    change D.exitPlace x = Sum.elim A.exitPlace B.exitPlace ((c x).getLast (hne _))
    simp only [exitPlace, List.getLastD_eq_getLast?,
      List.getLast?_eq_getLast_of_ne_nil (D.walk_ne_nil x), he]
    generalize (c x).getLast (hne _) = v
    rcases v with y | z
    · simp [fullPoints, exitPlace, List.getLast?_eq_getLast_of_ne_nil (A.walk_ne_nil y),
        QTangleDecomposition.isUp, QTangle.isUp, dirs_upper hl ht (mem_points_iff.mp
          ((A.walk_nodup y).2 _ (List.getLast_mem (A.walk_ne_nil y)))).1,
        -List.getD_eq_getElem?_getD]
    · simp [fullPoints, exitPlace, List.getLast?_eq_getLast_of_ne_nil (B.walk_ne_nil z),
        isUp_lower hl ht hm]

omit hl ht hm in
/-- The diagram of one diagram above another. -/
theorem exists_stack {Y Z : Type} (A : QTangleDecomposition Y) (B : QTangleDecomposition Z)
    (hm : A.bottom = B.top) : ∃ (n : ℕ) (E : QTangleDecomposition (Fin n))
      (c : Fin n → List (Y ⊕ Z)), E.IsLinkedStack A B c ∧
        E.slabWord = B.slabWord ++ A.slabWord ∧ E.top = A.top ∧ E.bottom = B.bottom := by
  obtain ⟨n, E, hl, ht, hb⟩ :=
    exists_of_levels A.top B.bottom (A.levels ++ B.levels) (by
      rw [List.map_append, List.map_append, List.append_assoc, B.joins, ← hm,
        ← List.singleton_append, ← List.append_assoc, A.joins, List.cons_append])
  obtain ⟨c, hc⟩ := exists_isLinkedStack (D := E) (A := A) (B := B) hl ht hm hb
  refine ⟨n, E, c, hc, ?_, ht, hb⟩
  simp [slabWord, hl]

end QTangleDecomposition

end FiniteTypeFoundations
