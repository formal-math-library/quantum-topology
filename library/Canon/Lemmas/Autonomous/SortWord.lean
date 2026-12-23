/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.LayeredExpand
import Mathlib.Data.List.Nodup

/-!
# The word that sorts a row

The word that brings a row to another order of its factors ends at that order and crosses only the
pairs that change sides.  So it is layered as soon as the factors lie at different depths, and so is
its expansion when two neighbouring factors are read as one, provided that the two lie on one side
of every factor that they pass.

## Main results

* `Autonomous.braidList_sortWord`, `Autonomous.isLayered_sortWord`: the word of an order.
* `Autonomous.pairAct_sortWord_of_perm`: a morphism of a pair passes a change of order.
* `Autonomous.braidTo_square_of_perm`: two changes of order joined by short words.
-/

universe v u w

open CategoryTheory MonoidalCategory

noncomputable section

namespace Autonomous

variable {L : Type w} [DecidableEq L] {d : L → ℕ}

/-- The crossings that bring a factor to the front bring it there. -/
theorem braidList_pullWord (x : L) : ∀ l : List L, x ∈ l →
    braidList (pullWord d x l) l = x :: l.erase x
  | [], h => absurd h List.not_mem_nil
  | y :: l, h => by
    by_cases hy : y = x
    · rw [pullWord, if_pos hy, hy, List.erase_cons_head]
      rfl
    · rw [pullWord, if_neg hy, braidList_append, braidList_shiftWord,
        braidList_pullWord x l ((List.mem_cons.1 h).resolve_left (Ne.symm hy)),
        List.erase_cons_tail (by simpa using hy)]
      rfl

/-- They are layered for depths that place the factor as `d` does among those that it passes. -/
theorem isLayered_pullWord {δ : L → ℕ} (x : L) : ∀ l : List L, x ∈ l →
    (∀ y, [y, x].Sublist l → y ≠ x → δ y ≠ δ x ∧ (δ y < δ x ↔ d y < d x)) →
    IsLayered δ (pullWord d x l) l = true
  | [], h, _ => absurd h List.not_mem_nil
  | y :: l, h, hd => by
    by_cases hy : y = x
    · rw [pullWord, if_pos hy]
      rfl
    · have hx := (List.mem_cons.1 h).resolve_left (Ne.symm hy)
      obtain ⟨h₁, h₂⟩ := hd y ((List.singleton_sublist.2 hx).cons_cons y) hy
      rw [pullWord, if_neg hy, isLayered_append, isLayered_shiftWord, braidList_shiftWord,
        isLayered_pullWord x l hx fun z hz => hd z (hz.cons y), braidList_pullWord x l hx]
      simp [IsLayered, h₁, h₂]

/-- **The word of an order ends at that order.** -/
theorem braidList_sortWord : ∀ {l m : List L}, l.Perm m → braidList (sortWord d l m) l = m
  | l, [], h => by rw [h.eq_nil]; rfl
  | l, x :: m, h => by
    have hx : x ∈ l := h.symm.subset List.mem_cons_self
    rw [sortWord, braidList_append, braidList_pullWord x l hx, braidList_shiftWord,
      braidList_sortWord ((List.perm_cons_erase hx).symm.trans h).cons_inv]

/-- The word of an order is layered for depths that place every pair that changes sides as `d`
does. -/
theorem isLayered_sortWord_of_pairs {δ : L → ℕ} : ∀ {l m : List L}, l.Perm m →
    (∀ x y, [y, x].Sublist l → [x, y].Sublist m → y ≠ x → δ y ≠ δ x ∧ (δ y < δ x ↔ d y < d x)) →
    IsLayered δ (sortWord d l m) l = true
  | l, [], _, _ => rfl
  | l, x :: m, h, hd => by
    have hx : x ∈ l := h.symm.subset List.mem_cons_self
    rw [sortWord, isLayered_append, isLayered_pullWord x l hx, braidList_pullWord x l hx,
      isLayered_shiftWord, isLayered_sortWord_of_pairs
        ((List.perm_cons_erase hx).symm.trans h).cons_inv fun y z hz hy =>
          hd y z (hz.trans List.erase_sublist) (hy.cons x)]
    · rfl
    · intro y hy hyx
      have hm := (List.mem_cons.1 (h.subset (hy.subset List.mem_cons_self))).resolve_left hyx
      exact hd x y hy ((List.singleton_sublist.2 hm).cons_cons x) hyx

/-- **The word of an order is layered** for factors at different depths. -/
theorem isLayered_sortWord {l m : List L} (h : l.Perm m) (hd : (l.map d).Nodup) :
    IsLayered d (sortWord d l m) l = true :=
  isLayered_sortWord_of_pairs h fun x y hl _ hyx => ⟨fun e => hyx (List.inj_on_of_nodup_map hd
    (hl.subset List.mem_cons_self) (hl.subset (by simp)) e), Iff.rfl⟩

section

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] (o : L → D)
  {w w' : List (ℕ × Bool)} {l l₁ l₁' m : List L}

omit [DecidableEq L] in
/-- A layered word after a layered word is every layered word to the same order. -/
theorem braidTo_comp_of_isLayered (d : L → ℕ) {w₁ w₂ w : List (ℕ × Bool)} (h₁ : braidList w₁ l = l₁)
    (h₂ : braidList w₂ l₁ = m) (h : braidList w l = m) (hw₁ : IsLayered d w₁ l = true)
    (hw₂ : IsLayered d w₂ l₁ = true) (hw : IsLayered d w l = true) :
    braidTo o w₁ h₁ ≫ braidTo o w₂ h₂ = braidTo o w h := by
  have e : braidList (w₁ ++ w₂) l = m := by rw [braidList_append, h₁, h₂]
  rw [braidTo_comp o h₁ h₂ e]
  refine braidTo_congr o d ?_ hw e h
  rw [isLayered_append, hw₁, h₁, hw₂]
  rfl

omit [DecidableEq L] in
/-- Words between rows in one order lead to rows in one order. -/
theorem perm_of_braidList (h : braidList w l = l₁) (h' : braidList w' l₁' = m) (p : l.Perm l₁') :
    l₁.Perm m :=
  h ▸ h' ▸ (perm_braidList w l).trans (p.trans (perm_braidList w' l₁').symm)

/-- Two changes of order, for two depths, joined by layered words give one morphism if the direct
change of order is layered for both depths. -/
theorem braidTo_square_of_isLayered (d d' : L → ℕ) (h : braidList w l = l₁)
    (h' : braidList w' l₁' = m) (p : l.Perm l₁') (hd : (l.map d).Nodup) (hd' : (l₁.map d').Nodup)
    (hw : IsLayered d' w l = true) (hw' : IsLayered d w' l₁' = true)
    (hs : IsLayered d' (sortWord d l m) l = true) :
    braidTo o w h ≫ braidTo o (sortWord d' l₁ m) (braidList_sortWord (perm_of_braidList h h' p)) =
      braidTo o (sortWord d l l₁') (braidList_sortWord p) ≫ braidTo o w' h' := by
  have p₁ := perm_of_braidList h h' p
  have q := (h ▸ (perm_braidList w l).symm : l.Perm l₁).trans p₁
  exact (braidTo_comp_of_isLayered o d' h _ (braidList_sortWord q) hw
    (isLayered_sortWord p₁ hd') hs).trans
    (braidTo_comp_of_isLayered o d _ h' _ (isLayered_sortWord p hd) hw'
      (isLayered_sortWord q hd)).symm

/-- **Two changes of order joined by layered words** give one morphism. -/
theorem braidTo_square_of_perm (d : L → ℕ) (h : braidList w l = l₁) (h' : braidList w' l₁' = m)
    (p : l.Perm l₁') (hd : (l₁.map d).Nodup) (hw : IsLayered d w l = true)
    (hw' : IsLayered d w' l₁' = true) :
    braidTo o w h ≫ braidTo o (sortWord d l₁ m) (braidList_sortWord (perm_of_braidList h h' p)) =
      braidTo o (sortWord d l l₁') (braidList_sortWord p) ≫ braidTo o w' h' := by
  have q : l₁.Perm l := h ▸ perm_braidList w l
  have hl := (q.map d).nodup_iff.1 hd
  exact braidTo_square_of_isLayered o d d h h' p hl hd hw hw'
    (isLayered_sortWord (q.symm.trans (perm_of_braidList h h' p)) hl)

end

/-! ### Pairs -/

variable {a b a' b' : L}

omit [DecidableEq L] in
/-- A word on a row with a pair read as one factor is layered on the factors when it is layered for
the depths of both factors of the pair. -/
theorem isLayered_expandWord_pairE : ∀ (w : List (ℕ × Bool)) (l : List (Option L)),
    IsLayered (fun x => x.elim (d a) d) w l = true →
    IsLayered (fun x => x.elim (d b) d) w l = true →
      IsLayered d (expandWord (pairE a b) w l) (flatMap' (pairE a b) l) = true
  | [], _, _, _ => rfl
  | s :: w, l, ha, hb => by
    have cross : ∀ (i : ℕ) (l : List (Option L)),
        IsLayered (fun x => x.elim (d a) d) [(i, s.2)] l = true →
        IsLayered (fun x => x.elim (d b) d) [(i, s.2)] l = true →
          IsLayered d (expandCross (pairE a b) s.2 i l) (flatMap' (pairE a b) l) = true := by
      intro i
      induction i with
      | zero =>
        rintro (_ | ⟨x, _ | ⟨y, r⟩⟩) ha hb
        · simp [IsLayered] at ha
        · simp [IsLayered] at ha
        · refine (blockWord_layered s.2 (pairE a b x) (pairE a b y) (flatMap' _ r)).2 ?_
          simp only [IsLayered, List.drop_zero, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
            beq_iff_eq] at ha hb
          rcases x with _ | x <;> rcases y with _ | y <;> intro t ht u hu
          · exact absurd rfl ha.1
          · obtain rfl := List.mem_singleton.1 hu
            rcases List.mem_pair.1 ht with rfl | rfl
            exacts [ha, hb]
          · obtain rfl := List.mem_singleton.1 ht
            rcases List.mem_pair.1 hu with rfl | rfl
            exacts [ha, hb]
          · obtain rfl := List.mem_singleton.1 ht
            obtain rfl := List.mem_singleton.1 hu
            exact ha
      | succ i ih =>
        rintro (_ | ⟨x, r⟩) ha hb
        · simp [IsLayered] at ha
        · exact (isLayered_iterate_shiftWord (pairE a b x) _ _).trans
            (ih r (by simpa [IsLayered] using ha) (by simpa [IsLayered] using hb))
    simp only [IsLayered, Bool.and_eq_true] at ha hb
    rw [expandWord, isLayered_append, braidList_expandCross,
      cross s.1 l (by simp [IsLayered, ha.1]) (by simp [IsLayered, hb.1]), Bool.true_and]
    exact isLayered_expandWord_pairE w _ ha.2 hb.2

omit [DecidableEq L] in
/-- A row with a pair read as one factor, up to order. -/
theorem perm_pair (pre post : List L) :
    (pre.map some ++ none :: post.map some).Perm (none :: (pre ++ post).map some) := by
  rw [List.map_append]
  exact List.perm_middle

omit [DecidableEq L] in
/-- The factors of such a row, the pair first. -/
theorem perm_flatMap_pair (a b : L) (pre post : List L) :
    (flatMap' (pairE a b) (pre.map some ++ none :: post.map some)).Perm
      (a :: b :: (pre ++ post)) := by
  have hp : ∀ l : List L, (l.map some).flatMap (pairE a b) = l := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => exact congrArg (x :: ·) ih
  have := (perm_pair pre post).flatMap_right (pairE a b)
  rwa [List.flatMap_cons, hp] at this

omit [DecidableEq L] in
/-- A factor on one side of the pair. -/
theorem mem_of_sublist_pair {pre post : List L} {y : L} :
    ([some y, none].Sublist (pre.map some ++ none :: post.map some) → y ∈ pre) ∧
      ([none, some y].Sublist (pre.map some ++ none :: post.map some) → y ∈ post) := by
  have hn : ∀ {l : List L} {l' : List (Option L)}, none ∈ l' → ¬ l'.Sublist (l.map some) :=
    fun h h' => by simpa using h'.subset h
  constructor <;> intro h <;> obtain ⟨l₁, l₂, e, h₁, h₂⟩ := List.sublist_append_iff.1 h <;>
    rcases l₁ with _ | ⟨x, l₁⟩
  · obtain rfl : _ = l₂ := e
    rcases List.sublist_cons_iff.1 h₂ with h₂ | ⟨r, e, -⟩
    exacts [absurd h₂ (hn (by simp)), absurd (List.cons.inj e).1 (by simp)]
  · obtain ⟨rfl, -⟩ := List.cons.inj e
    simpa using h₁.subset List.mem_cons_self
  · obtain rfl : _ = l₂ := e
    rcases List.sublist_cons_iff.1 h₂ with h₂ | ⟨r, e, h₂⟩
    · exact absurd h₂ (hn (by simp))
    · obtain ⟨-, rfl⟩ := List.cons.inj e
      simpa using h₂
  · obtain ⟨rfl, -⟩ := List.cons.inj e
    exact absurd h₁ (hn List.mem_cons_self)

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] (o : L → D)

/-- **A morphism of a pair passes a change of order** when the factors lie at different depths, and
the two factors of the pair, before and after, on one side of every factor that they pass. -/
theorem pairAct_sortWord_of_perm (d : L → ℕ) (f : o a ⊗ o b ⟶ o a' ⊗ o b')
    {pre post pre' post' : List L} (h : (pre ++ post).Perm (pre' ++ post'))
    (hd : ((a :: b :: (pre ++ post)).map d).Nodup) (hd' : ((a' :: b' :: (pre ++ post)).map d).Nodup)
    (hs : ∀ y ∈ pre, y ∈ post' → ∀ z ∈ [b, a', b'], d z < d y ↔ d a < d y)
    (hs' : ∀ y ∈ post, y ∈ pre' → ∀ z ∈ [b, a', b'], d z < d y ↔ d a < d y)
    {l m : List (Option L)} (hl : l = pre.map some ++ none :: post.map some)
    (hm : m = pre'.map some ++ none :: post'.map some)
    (e : braidList (sortWord d (flatMap' (pairE a b) l) (flatMap' (pairE a b) m))
      (flatMap' (pairE a b) l) = flatMap' (pairE a b) m)
    (e' : braidList (sortWord d (flatMap' (pairE a' b') l) (flatMap' (pairE a' b') m))
      (flatMap' (pairE a' b') l) = flatMap' (pairE a' b') m) :
    pairAct o f l ≫ braidTo o (sortWord d _ _) e' =
      braidTo o (sortWord d _ _) e ≫ pairAct o f m := by
  have p : l.Perm m := by
    rw [hl, hm]
    exact (perm_pair _ _).trans (((h.map some).cons none).trans (perm_pair _ _).symm)
  have ne : ∀ {c : L} {r : List L}, ((c :: r).map d).Nodup → ∀ y ∈ r, d c ≠ d y :=
    fun hc y hy e => (List.nodup_cons.1 hc).1 (e ▸ List.mem_map_of_mem hy)
  have side : ∀ c : L, (∀ y ∈ pre ++ post, d c ≠ d y) →
      (∀ y ∈ pre, y ∈ post' → (d c < d y ↔ d a < d y)) →
      (∀ y ∈ post, y ∈ pre' → (d c < d y ↔ d a < d y)) →
      IsLayered (fun x => x.elim (d c) d) (sortWord (fun x => x.elim (d a) d) l m) l = true := by
    intro c hc h₁ h₂
    have ha : ∀ y ∈ pre ++ post, d a ≠ d y := fun y hy => ne hd y (List.mem_cons_of_mem b hy)
    refine isLayered_sortWord_of_pairs p ?_
    rintro (_ | x) (_ | y) hyx hxy hne
    · exact absurd rfl hne
    · have hy := (mem_of_sublist_pair.1 (hl ▸ hyx))
      have h₃ := hc y (List.mem_append_left _ hy)
      have h₄ := ha y (List.mem_append_left _ hy)
      have h₅ := h₁ y hy (mem_of_sublist_pair.2 (hm ▸ hxy))
      refine ⟨h₃.symm, ?_⟩
      show d y < d c ↔ d y < d a
      omega
    · have hx := (mem_of_sublist_pair.2 (hl ▸ hyx))
      exact ⟨hc x (List.mem_append_right _ hx), h₂ x hx (mem_of_sublist_pair.1 (hm ▸ hxy))⟩
    · have mem : ∀ {z : L}, some z ∈ l → z ∈ pre ++ post := fun hz => by
        simpa [hl] using hz
      exact ⟨fun e => hne (congrArg some (List.inj_on_of_nodup_map
        (List.nodup_cons.1 (List.nodup_cons.1 hd).2).2 (mem (hyx.subset List.mem_cons_self))
          (mem (hyx.subset (by simp))) e)), Iff.rfl⟩
  have he := braidList_sortWord (d := fun x : Option L => x.elim (d a) d) p
  have pair : ∀ c c' : L, ((c :: c' :: (pre ++ post)).map d).Nodup →
      (∀ y ∈ pre, y ∈ post' → ∀ z ∈ [c, c'], d z < d y ↔ d a < d y) →
      (∀ y ∈ post, y ∈ pre' → ∀ z ∈ [c, c'], d z < d y ↔ d a < d y) →
      IsLayered d (expandWord (pairE c c') (sortWord (fun x => x.elim (d a) d) l m) l)
        (flatMap' (pairE c c') l) = true := fun c c' hc h₁ h₂ =>
    isLayered_expandWord_pairE _ _
      (side c (fun y hy => ne hc y (List.mem_cons_of_mem c' hy))
        (fun y hy hy' => h₁ y hy hy' c (by simp)) fun y hy hy' => h₂ y hy hy' c (by simp))
      (side c' (fun y hy => ne (List.nodup_cons.1 hc).2 y hy)
        (fun y hy hy' => h₁ y hy hy' c' (by simp)) fun y hy hy' => h₂ y hy hy' c' (by simp))
  refine pairAct_sortWord o f d l m he (pair a b hd ?_ ?_) (pair a' b' hd' ?_ ?_)
    ((braidList_expandWord _ _ _).trans (congrArg _ he))
    ((braidList_expandWord _ _ _).trans (congrArg _ he))
    (isLayered_sortWord (p.flatMap_right _)
      ((((hl ▸ perm_flatMap_pair a b pre post).map d).nodup_iff).2 hd))
    (isLayered_sortWord (p.flatMap_right _)
      ((((hl ▸ perm_flatMap_pair a' b' pre post).map d).nodup_iff).2 hd')) e e'
  · exact fun y hy hy' => List.forall_mem_cons.2 ⟨Iff.rfl, fun z hz =>
      hs y hy hy' z (List.mem_append_left [a', b'] hz)⟩
  · exact fun y hy hy' => List.forall_mem_cons.2 ⟨Iff.rfl, fun z hz =>
      hs' y hy hy' z (List.mem_append_left [a', b'] hz)⟩
  · exact fun y hy hy' z hz => hs y hy hy' z (List.mem_cons_of_mem b hz)
  · exact fun y hy hy' z hz => hs' y hy hy' z (List.mem_cons_of_mem b hz)

end Autonomous

end
