import Canon.AlgebraicTopology.TQFT.TCFT.Basic
import Canon.ChainFactorization.CellularGluing
import Canon.Lemmas.ChainFactorization.CellularUnion.Transport
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The disjoint union of cells is a cell

A disjoint union of two lists of items is a surface between the disjoint unions of the boundaries
exactly when both lists are surfaces; the degree is additive.

## Main statements

* `ChainFactorization.CellList.degree_disjointUnion`: degrees add.
-/

universe u

namespace ChainFactorization

/-- A mapped key is looked up as the key itself, the map being injective. -/
theorem lookup_map_of_injective {V : Type*} {f : ℕ → ℕ} (hf : Function.Injective f) (a : ℕ) :
    ∀ l : List (ℕ × V), (l.map (Prod.map f id)).lookup (f a) = l.lookup a
  | [] => rfl
  | (k, v) :: l => by
    by_cases h : a = k
    · subst h; simp
    · have h' : f a ≠ f k := hf.ne h
      simp [List.lookup_cons, beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 h',
        lookup_map_of_injective hf a l]

/-- A key outside the image of the map is not found. -/
theorem lookup_map_eq_none {V : Type*} {f : ℕ → ℕ} {a : ℕ} (h : ∀ b, f b ≠ a) :
    ∀ l : List (ℕ × V), (l.map (Prod.map f id)).lookup a = none
  | [] => rfl
  | (k, v) :: l => by
    simp [List.lookup_cons, beq_eq_false_iff_ne.2 (h k).symm, lookup_map_eq_none h l]

theorem two_mul_injective : Function.Injective fun a : ℕ => 2 * a := fun a b h => by
  simp only at h; omega

theorem two_mul_add_one_injective : Function.Injective fun a : ℕ => 2 * a + 1 := fun a b h => by
  simp only at h; omega

namespace CellList

variable {L : Type u} {α β α' β' : OpenClosedBoundary L}

/-- The disjoint union of two cells, between the disjoint unions of the boundaries. -/
abbrev disjointUnion (l : CellList α β) (r : CellList α' β') :
    CellList (α.union α') (β.union β') :=
  union ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ l r

/-- An item of the first summand inside a union. -/
abbrev leftItem (α β α' β' : OpenClosedBoundary L) :
    CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) →
      CellItem L (Fin (β.union β').numClosed) (Fin (α.union α').numClosed)
        (Fin (α.union α').numOpen) (Fin (β.union β').numOpen) :=
  CellItem.transport (2 * ·) (Fin.castAdd β'.numClosed) (Fin.castAdd α'.numClosed)
    (Fin.castAdd α'.numOpen) (Fin.castAdd β'.numOpen)

/-- An item of the second summand inside a union. -/
abbrev rightItem (α β α' β' : OpenClosedBoundary L) :
    CellItem L (Fin β'.numClosed) (Fin α'.numClosed) (Fin α'.numOpen) (Fin β'.numOpen) →
      CellItem L (Fin (β.union β').numClosed) (Fin (α.union α').numClosed)
        (Fin (α.union α').numOpen) (Fin (β.union β').numOpen) :=
  CellItem.transport (2 * · + 1) (Fin.natAdd β.numClosed) (Fin.natAdd α.numClosed)
    (Fin.natAdd α.numOpen) (Fin.natAdd β.numOpen)

theorem word_leftItem (x) : (leftItem α β α' β' x).word = x.word.map (Prod.map (2 * ·) id) :=
  CellItem.word_transport _ _ _ _ _ x

theorem word_rightItem (x) :
    (rightItem α β α' β' x).word = x.word.map (Prod.map (2 * · + 1) id) :=
  CellItem.word_transport _ _ _ _ _ x

theorem ends_leftItem (x) : (leftItem α β α' β' x).ends = x.ends.map (2 * ·) :=
  CellItem.ends_transport _ _ _ _ _ x

theorem ends_rightItem (x) : (rightItem α β α' β' x).ends = x.ends.map (2 * · + 1) :=
  CellItem.ends_transport _ _ _ _ _ x

theorem degree_leftItem (d : ℤ) (x) : (leftItem α β α' β' x).degree d = x.degree d :=
  CellItem.degree_transport _ _ _ _ _ x d

theorem degree_rightItem (d : ℤ) (x) : (rightItem α β α' β' x).degree d = x.degree d :=
  CellItem.degree_transport _ _ _ _ _ x d

variable (l : CellList α β) (r : CellList α' β')

theorem disjointUnion_eq :
    l.disjointUnion r = l.map (leftItem α β α' β') ++ r.map (rightItem α β α' β') := by
  simp only [disjointUnion, union]
  congr 1 <;> refine List.map_congr_left fun x _ => ?_ <;> cases x <;> rfl

theorem degree_disjointUnion (d : ℤ) :
    (l.disjointUnion r).degree d = l.degree d + r.degree d := by
  simp [disjointUnion_eq, degree, List.map_append, List.sum_append, Function.comp_def,
    degree_leftItem, degree_rightItem]

theorem flatMap_word_disjointUnion :
    (l.disjointUnion r).flatMap CellItem.word =
      (l.flatMap CellItem.word).map (Prod.map (2 * ·) id) ++
        (r.flatMap CellItem.word).map (Prod.map (2 * · + 1) id) := by
  simp [disjointUnion_eq, List.flatMap_append, List.flatMap_map, List.map_flatMap,
    word_leftItem, word_rightItem]

theorem slots_disjointUnion :
    (l.disjointUnion r).slots = l.slots.map (2 * ·) ++ r.slots.map (2 * · + 1) := by
  simp [slots, flatMap_word_disjointUnion, List.map_append, Function.comp_def]

theorem flatMap_ends_disjointUnion :
    (l.disjointUnion r).flatMap CellItem.ends =
      (l.flatMap CellItem.ends).map (2 * ·) ++ (r.flatMap CellItem.ends).map (2 * · + 1) := by
  simp [disjointUnion_eq, List.flatMap_append, List.flatMap_map, List.map_flatMap,
    ends_leftItem, ends_rightItem]

/-- An index map commutes with the reading of indices along a list. -/
theorem filterMap_index {A B C D : Type*} (φ : A → B) (p : A → Option C) (q : B → Option D)
    (k : C → D) (h : ∀ a, q (φ a) = (p a).map k) (l : List A) :
    (l.map φ).filterMap q = (l.filterMap p).map k := by
  simp [List.filterMap_map, List.map_filterMap, h]

theorem annulusIndex_disjointUnion :
    (l.disjointUnion r).filterMap CellItem.annulusIndex =
      (l.filterMap CellItem.annulusIndex).map (Fin.castAdd _) ++
        (r.filterMap CellItem.annulusIndex).map (Fin.natAdd _) := by
  rw [disjointUnion_eq, List.filterMap_append]
  congr 1 <;> exact filterMap_index _ _ _ _ (CellItem.annulusIndex_transport _ _ _ _ _) _

theorem closedInIndex_disjointUnion :
    (l.disjointUnion r).filterMap CellItem.closedInIndex =
      (l.filterMap CellItem.closedInIndex).map (Prod.map (Fin.castAdd _) (2 * ·)) ++
        (r.filterMap CellItem.closedInIndex).map (Prod.map (Fin.natAdd _) (2 * · + 1)) := by
  rw [disjointUnion_eq, List.filterMap_append]
  congr 1 <;> exact filterMap_index _ _ _ _ (CellItem.closedInIndex_transport _ _ _ _ _) _

theorem openInIndex_disjointUnion :
    (l.disjointUnion r).filterMap CellItem.openInIndex =
      (l.filterMap CellItem.openInIndex).map (Prod.map (Fin.castAdd _) (2 * ·)) ++
        (r.filterMap CellItem.openInIndex).map (Prod.map (Fin.natAdd _) (2 * · + 1)) := by
  rw [disjointUnion_eq, List.filterMap_append]
  congr 1 <;> exact filterMap_index _ _ _ _ (CellItem.openInIndex_transport _ _ _ _ _) _

theorem openOutIndex_disjointUnion :
    (l.disjointUnion r).filterMap CellItem.openOutIndex =
      (l.filterMap CellItem.openOutIndex).map (Prod.map (Fin.castAdd _) (2 * ·)) ++
        (r.filterMap CellItem.openOutIndex).map (Prod.map (Fin.natAdd _) (2 * · + 1)) := by
  rw [disjointUnion_eq, List.filterMap_append]
  congr 1 <;> exact filterMap_index _ _ _ _ (CellItem.openOutIndex_transport _ _ _ _ _) _

theorem closedInSlots_disjointUnion :
    (l.disjointUnion r).closedInSlots =
      l.closedInSlots.map (2 * ·) ++ r.closedInSlots.map (2 * · + 1) := by
  simp only [closedInSlots, closedInIndex_disjointUnion, List.map_map]
  erw [List.map_append, List.map_map, List.map_map]
  rfl

/-- A permutation built from renamed slots fixes the slots outside the image. -/
theorem intertwines_one_formPerm {f g : ℕ → ℕ} (hfg : ∀ a b, g b ≠ f a) (w : List ℕ) :
    PermIntertwines f 1 (w.map g).formPerm := fun a =>
  List.formPerm_apply_of_notMem (by simpa using fun b _ => hfg a b)

theorem intertwines_one_flip {W CI OI OO W' CI' OI' OO' : Type} {f g : ℕ → ℕ}
    (hfg : ∀ a b, g b ≠ f a) (fW : W → W') (fCI : CI → CI') (fOI : OI → OI') (fOO : OO → OO')
    (x : CellItem L W CI OI OO) :
    PermIntertwines f 1 (x.transport g fW fCI fOI fOO).flip := fun a => by
  cases x <;> try rfl
  exact Equiv.swap_apply_of_ne_of_ne (hfg a _).symm (hfg a _).symm

theorem intertwines_next_left :
    PermIntertwines (2 * ·) l.next (l.disjointUnion r).next := by
  rw [disjointUnion_eq, next, next, CellItem.nextSlot, CellItem.nextSlot,
    List.map_append, List.prod_append, List.map_map, List.map_map,
    ← mul_one (l.map _).prod]
  refine .mul (.prod fun x _ => CellItem.intertwines_formPerm _ _ _ _ _ x two_mul_injective) ?_
  have h : PermIntertwines (2 * ·) (r.map fun _ => (1 : Equiv.Perm ℕ)).prod _ :=
    PermIntertwines.prod (g' := ((fun x => (x.word.map Prod.fst).formPerm) ∘ rightItem α β α' β'))
      fun x _ => by
        simp only [Function.comp_apply, word_rightItem]
        rw [List.map_map,
          show (Prod.fst ∘ Prod.map (2 * · + 1) id : ℕ × Option L → ℕ) = (2 * · + 1) ∘ Prod.fst
            from rfl, ← List.map_map]
        exact intertwines_one_formPerm (fun a b => by omega) _
  simpa using h

theorem intertwines_next_right :
    PermIntertwines (2 * · + 1) r.next (l.disjointUnion r).next := by
  rw [disjointUnion_eq, next, next, CellItem.nextSlot, CellItem.nextSlot,
    List.map_append, List.prod_append, List.map_map, List.map_map,
    ← one_mul (r.map _).prod]
  refine .mul ?_ (.prod fun x _ => CellItem.intertwines_formPerm _ _ _ _ _ x
    two_mul_add_one_injective)
  have h : PermIntertwines (2 * · + 1) (l.map fun _ => (1 : Equiv.Perm ℕ)).prod _ :=
    PermIntertwines.prod (g' := ((fun x => (x.word.map Prod.fst).formPerm) ∘ leftItem α β α' β'))
      fun x _ => by
        simp only [Function.comp_apply, word_leftItem]
        rw [List.map_map,
          show (Prod.fst ∘ Prod.map (2 * ·) id : ℕ × Option L → ℕ) = (2 * ·) ∘ Prod.fst
            from rfl, ← List.map_map]
        exact intertwines_one_formPerm (fun a b => by omega) _
  simpa using h

theorem intertwines_opposite_left :
    PermIntertwines (2 * ·) l.opposite (l.disjointUnion r).opposite := by
  rw [disjointUnion_eq, opposite, opposite, CellItem.oppositeEnd, CellItem.oppositeEnd,
    List.map_append, List.prod_append, List.map_map,
    List.map_map, ← mul_one (l.map _).prod]
  refine .mul (.prod fun x _ => CellItem.intertwines_flip _ _ _ _ _ x two_mul_injective) ?_
  have h : PermIntertwines (2 * ·) (r.map fun _ => (1 : Equiv.Perm ℕ)).prod _ :=
    PermIntertwines.prod (g' := (CellItem.flip ∘ rightItem α β α' β'))
      fun x _ => intertwines_one_flip (fun a b => by omega) _ _ _ _ x
  simpa using h

theorem intertwines_opposite_right :
    PermIntertwines (2 * · + 1) r.opposite (l.disjointUnion r).opposite := by
  rw [disjointUnion_eq, opposite, opposite, CellItem.oppositeEnd, CellItem.oppositeEnd,
    List.map_append, List.prod_append, List.map_map,
    List.map_map, ← one_mul (r.map _).prod]
  refine .mul ?_ (.prod fun x _ => CellItem.intertwines_flip _ _ _ _ _ x
    two_mul_add_one_injective)
  have h : PermIntertwines (2 * · + 1) (l.map fun _ => (1 : Equiv.Perm ℕ)).prod _ :=
    PermIntertwines.prod (g' := (CellItem.flip ∘ leftItem α β α' β'))
      fun x _ => intertwines_one_flip (fun a b => by omega) _ _ _ _ x
  simpa using h

theorem labelAfter_left (a : ℕ) :
    (l.disjointUnion r).labelAfter (2 * a) = l.labelAfter a := by
  rw [labelAfter, labelAfter, flatMap_word_disjointUnion, List.lookup_append,
    lookup_map_of_injective two_mul_injective,
    lookup_map_eq_none (fun b => by omega), Option.or_none]

theorem labelAfter_right (a : ℕ) :
    (l.disjointUnion r).labelAfter (2 * a + 1) = r.labelAfter a := by
  rw [labelAfter, labelAfter, flatMap_word_disjointUnion, List.lookup_append,
    lookup_map_eq_none (f := (2 * ·)) (fun b => by omega),
    lookup_map_of_injective two_mul_add_one_injective, Option.none_or]

theorem labelBefore_left (a : ℕ) :
    (l.disjointUnion r).labelBefore (2 * a) = l.labelBefore a := by
  have h := (intertwines_next_left l r).inv a
  simp only [Equiv.Perm.inv_def] at h
  rw [labelBefore, labelBefore, h, labelAfter_left]

theorem labelBefore_right (a : ℕ) :
    (l.disjointUnion r).labelBefore (2 * a + 1) = r.labelBefore a := by
  have h := (intertwines_next_right l r).inv a
  simp only [Equiv.Perm.inv_def] at h
  rw [labelBefore, labelBefore, h, labelAfter_right]

/-- A list is a concatenation of tagged pieces in only one way. -/
theorem perm_of_perm_map_append {A B C : Type*} {i : A → C} {j : B → C} (k : C → Option A)
    (hi : ∀ a, k (i a) = some a) (hj : ∀ b, k (j b) = none) {a a' : List A} {b b' : List B}
    (h : (a.map i ++ b.map j).Perm (a'.map i ++ b'.map j)) : a.Perm a' := by
  simpa [List.filterMap_append, List.filterMap_map, Function.comp_def, hi, hj] using
    h.filterMap k

theorem perm_finRange_iff {n m : ℕ} (a : List (Fin n)) (b : List (Fin m)) :
    (a.map (Fin.castAdd m) ++ b.map (Fin.natAdd n)).Perm (List.finRange (n + m)) ↔
      a.Perm (List.finRange n) ∧ b.Perm (List.finRange m) := by
  have hall : ((List.finRange n).map (Fin.castAdd m) ++
      (List.finRange m).map (Fin.natAdd n)).Perm (List.finRange (n + m)) :=
    List.Perm.of_eq (by simp only [List.finRange, List.ofFn_add, List.map_ofFn]; rfl)
  refine ⟨fun h => ?_, fun h => ((h.1.map _).append (h.2.map _)).trans hall⟩
  have h' := h.trans hall.symm
  exact ⟨perm_of_perm_map_append (fun x => Fin.addCases some (fun _ => none) x) (by simp)
      (by simp) h',
    perm_of_perm_map_append (fun x => Fin.addCases (fun _ => none) some x) (by simp) (by simp)
      ((List.perm_append_comm.trans h').trans List.perm_append_comm)⟩

theorem perm_slots_iff (a a' b b' : List ℕ) :
    (a.map (2 * ·) ++ b.map (2 * · + 1)).Perm (a'.map (2 * ·) ++ b'.map (2 * · + 1)) ↔
      a.Perm a' ∧ b.Perm b' := by
  refine ⟨fun h => ?_, fun h => (h.1.map _).append (h.2.map _)⟩
  exact ⟨perm_of_perm_map_append (fun x => if x % 2 = 0 then some (x / 2) else none)
      (fun a => by simp [show 2 * a % 2 = 0 by omega]) (fun b => by simp) h,
    perm_of_perm_map_append (fun x => if x % 2 = 0 then none else some (x / 2))
      (fun b => by simp [show (2 * b + 1) / 2 = b by omega])
      (fun a => by simp [show 2 * a % 2 = 0 by omega])
      ((List.perm_append_comm.trans h).trans List.perm_append_comm)⟩

end CellList

end ChainFactorization
