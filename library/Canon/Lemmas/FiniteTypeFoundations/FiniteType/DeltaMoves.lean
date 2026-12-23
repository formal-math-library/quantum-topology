/-
Crossings, cups, caps and curls at positions on delta tangles, and their relations.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.DeltaTangle

/-!
# Moves at positions of delta tangles

The four operations put a crossing, a cup, a cap or a block of curls on top of a delta tangle at
a position, counted from `0` on the left; where it does not fit nothing happens.  The relations
of the ribbon category and the delta moves are equalities between these operations.

## Main definitions

* `FiniteTypeFoundations.DeltaTangle.cross`, `cup`, `cap`, `curl`.
-/

open TangleB TangleB.RibbonCat Autonomous.WordCat

noncomputable section

namespace FiniteTypeFoundations.DeltaTangle

/-- A crossing of the strands at the positions `i` and `i + 1`. -/
def cross (i : ℕ) (p : Bool) (x : DeltaTangle) : DeltaTangle :=
  push [⟨x.top.take i, .box (p, x.top.getD i false, x.top.getD (i + 1) false),
    x.top.drop (i + 2)⟩] x

/-- A cup between the first `i` strands and the others. -/
def cup (i : ℕ) (s : Bool) (x : DeltaTangle) : DeltaTangle :=
  push [⟨x.top.take i, .cup s, x.top.drop i⟩] x

/-- A cap on the strands at the positions `i` and `i + 1`. -/
def cap (i : ℕ) (x : DeltaTangle) : DeltaTangle :=
  push [⟨x.top.take i, .cap (x.top.getD (i + 1) false), x.top.drop (i + 2)⟩] x

/-- A block of `n` curls on the strand at the position `i`. -/
def curl (i : ℕ) (n : ℤ) (x : DeltaTangle) : DeltaTangle :=
  push (twistSlabs n (x.top.getD i false) (x.top.take i) (x.top.drop (i + 1))) x

variable {x : DeltaTangle} {l m r : List Bool} {s t u : Bool} {i j : ℕ} {n : ℤ}

theorem exists_split_one (h : i < x.top.length) :
    ∃ l s r, x.top = l ++ s :: r ∧ l.length = i :=
  ⟨x.top.take i, x.top[i], x.top.drop (i + 1),
    by rw [List.getElem_cons_drop, List.take_append_drop],
    by rw [List.length_take]; exact min_eq_left h.le⟩

theorem exists_split_two (h : i + 1 < x.top.length) :
    ∃ l s t r, x.top = l ++ s :: t :: r ∧ l.length = i :=
  ⟨x.top.take i, x.top[i], x.top[i + 1], x.top.drop (i + 2),
    by rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop],
    by rw [List.length_take]; exact min_eq_left (by omega)⟩

/-! ### The operations where they fit -/

theorem cross_eq (h : x.top = l ++ s :: t :: r) (hi : l.length = i) (p : Bool) :
    cross i p x = push [⟨l, .box (p, s, t), r⟩] x := by
  subst hi
  simp [cross, h, List.getD_eq_getElem?_getD, List.drop_append, List.drop_eq_nil_of_le]

theorem top_cross (h : x.top = l ++ s :: t :: r) (hi : l.length = i) (p : Bool) :
    (cross i p x).top = l ++ t :: s :: r := by
  rw [cross_eq h hi]
  exact top_push ⟨h, rfl⟩

theorem cross_of_le (h : x.top.length ≤ i + 1) (p : Bool) : cross i p x = x := by
  refine push_of_not fun w hw => ?_
  have := congrArg List.length (show x.top = _ from hw.1)
  simp [Slab.src, Gen.dom] at this
  omega

theorem length_cross (i : ℕ) (p : Bool) (x : DeltaTangle) :
    (cross i p x).top.length = x.top.length := by
  rcases le_or_gt x.top.length (i + 1) with h | h
  · rw [cross_of_le h]
  · obtain ⟨l, s, t, r, hx, hi⟩ := exists_split_two h
    simp [top_cross hx hi p, hx]

theorem cup_eq (h : x.top = l ++ r) (hi : l.length = i) (s : Bool) :
    cup i s x = push [⟨l, .cup s, r⟩] x := by
  subst hi
  simp [cup, h]

theorem top_cup (h : x.top = l ++ r) (hi : l.length = i) (s : Bool) :
    (cup i s x).top = l ++ s :: (!s) :: r := by
  rw [cup_eq h hi]
  exact top_push ⟨h, rfl⟩

theorem length_cup (i : ℕ) (s : Bool) (x : DeltaTangle) :
    (cup i s x).top.length = x.top.length + 2 := by
  have hp : IsPath (S := RibbonCat.sig) x.1 [⟨x.top.take i, .cup s, x.top.drop i⟩]
      (x.top.take i ++ s :: (!s) :: x.top.drop i) :=
    ⟨(List.take_append_drop i x.top).symm, rfl⟩
  rw [cup, top_push hp]
  simp only [top, List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

theorem cap_eq (h : x.top = l ++ (!s) :: s :: r) (hi : l.length = i) :
    cap i x = push [⟨l, .cap s, r⟩] x := by
  subst hi
  simp [cap, h, List.getD_eq_getElem?_getD, List.drop_append, List.drop_eq_nil_of_le]

theorem top_cap (h : x.top = l ++ (!s) :: s :: r) (hi : l.length = i) :
    (cap i x).top = l ++ r := by
  rw [cap_eq h hi]
  exact top_push ⟨h, rfl⟩

theorem curl_eq (h : x.top = l ++ s :: r) (hi : l.length = i) (n : ℤ) :
    curl i n x = push (twistSlabs n s l r) x := by
  subst hi
  simp [curl, h, List.getD_eq_getElem?_getD, List.drop_append, List.drop_eq_nil_of_le]

theorem top_curl (i : ℕ) (n : ℤ) (x : DeltaTangle) : (curl i n x).top = x.top := by
  rcases lt_or_ge i x.top.length with h | h
  · obtain ⟨l, s, r, hx, hi⟩ := exists_split_one h
    rw [curl_eq hx hi]
    exact top_push (isPath_twistSlabs_iff.2 ⟨rfl, fun _ => hx⟩)
  · by_cases hn : n = 0
    · subst hn
      rw [show curl i 0 x = x from push_nil x]
    · rw [show curl i n x = x from push_of_not fun w hw => by
        have := congrArg List.length ((isPath_twistSlabs_iff.1 hw).2 hn)
        simp only [top, List.length_append, List.length_cons, List.length_take,
          List.length_drop] at this h
        omega]

/-! ### Crossings -/

theorem cross_cross_cancel (i : ℕ) (p : Bool) (x : DeltaTangle) :
    cross i (!p) (cross i p x) = x := by
  rcases le_or_gt x.top.length (i + 1) with h | h
  · rw [cross_of_le h, cross_of_le h]
  · obtain ⟨l, s, t, r, hx, hi⟩ := exists_split_two h
    rw [cross_eq (top_cross hx hi p) hi, cross_eq hx hi]
    have h1 : IsPath x.1 [(⟨l, .box (p, s, t), r⟩ : Slab RibbonCat.sig)] (l ++ t :: s :: r) := ⟨hx, rfl⟩
    have h2 : IsPath (l ++ t :: s :: r)
        [(⟨l, .box (!p, t, s), r⟩ : Slab RibbonCat.sig)] x.1 := ⟨rfl, hx.symm⟩
    rw [push_push h1 h2]
    exact (push_congr (h1.append h2) (X' := []) rfl
      (ofWord_cross_cancel p l s t r _ _)).trans (push_nil x)

theorem cross_comm (h : i + 2 ≤ j) (p q : Bool) (x : DeltaTangle) :
    cross j q (cross i p x) = cross i p (cross j q x) := by
  rcases le_or_gt x.top.length (j + 1) with hj | hj
  · rw [cross_of_le hj, cross_of_le (by rwa [length_cross])]
  · obtain ⟨l', s', t', r, hx, hl⟩ := exists_split_two hj
    obtain ⟨l, m', e, hi⟩ : ∃ l m', l' = l ++ m' ∧ l.length = i :=
      ⟨l'.take i, l'.drop i, (List.take_append_drop i l').symm, by simp; omega⟩
    match m', e with
    | [], e => subst e; simp at hl; omega
    | [_], e => subst e; simp at hl; omega
    | s :: t :: m, e =>
      subst e
      have hx' : x.top = l ++ s :: t :: (m ++ s' :: t' :: r) := by simp [hx]
      have hl' : (l ++ s :: t :: m).length = j := hl
      have hl'' : (l ++ t :: s :: m).length = j := by simpa using hl'
      rw [cross_eq (l := l ++ t :: s :: m) (s := s') (t := t') (r := r)
          (by simp [top_cross hx' hi p]) hl'' q,
        cross_eq hx' hi, cross_eq hx hl',
        cross_eq (l := l) (s := s) (t := t) (r := m ++ t' :: s' :: r)
          (by rw [← cross_eq hx hl' q, top_cross hx hl' q]; simp) hi p]
      exact push_interchange l m r (.box (p, s, t)) (.box (q, s', t')) hx'

theorem cross_braid (hi : i + 2 < x.top.length) :
    cross i true (cross (i + 1) true (cross i true x)) =
      cross (i + 1) true (cross i true (cross (i + 1) true x)) := by
  obtain ⟨l, s, t, r', hx, hl⟩ := exists_split_two (show i + 1 < x.top.length by omega)
  obtain ⟨u, r, rfl⟩ : ∃ u r, r' = u :: r := by
    cases r' with
    | nil => simp [hx] at hi; omega
    | cons u r => exact ⟨u, r, rfl⟩
  have e1 := top_cross hx hl true
  have e1' : (cross i true x).top = (l ++ [t]) ++ s :: u :: r := by simp [e1]
  have e2 := top_cross e1' (i := i + 1) (by simp [hl]) true
  have e2' : (cross (i + 1) true (cross i true x)).top = l ++ t :: u :: s :: r := by simp [e2]
  have f0 : x.top = (l ++ [s]) ++ t :: u :: r := by simp [hx]
  have f1 := top_cross f0 (i := i + 1) (by simp [hl]) true
  have f1' : (cross (i + 1) true x).top = l ++ s :: u :: t :: r := by simp [f1]
  have f2 : (cross i true (cross (i + 1) true x)).top = (l ++ [u]) ++ s :: t :: r := by
    simp [top_cross f1' hl true]
  rw [cross_eq e2' hl, cross_eq e1' (by simp [hl]), cross_eq hx hl,
    cross_eq f2 (by simp [hl]), cross_eq f1' hl, cross_eq f0 (by simp [hl])]
  have p1 : IsPath x.1 [(⟨l, .box (true, s, t), u :: r⟩ : Slab RibbonCat.sig)] (l ++ t :: s :: u :: r) := ⟨hx, rfl⟩
  have p2 : IsPath (l ++ t :: s :: u :: r)
      [(⟨l ++ [t], .box (true, s, u), r⟩ : Slab RibbonCat.sig)] (l ++ t :: u :: s :: r) :=
    ⟨by simp [Slab.src, Gen.dom], by simp [IsPath, Slab.tgt, Gen.cod]⟩
  have p3 : IsPath (l ++ t :: u :: s :: r)
      [(⟨l, .box (true, t, u), s :: r⟩ : Slab RibbonCat.sig)] (l ++ u :: t :: s :: r) := ⟨rfl, rfl⟩
  have q1 : IsPath x.1 [(⟨l ++ [s], .box (true, t, u), r⟩ : Slab RibbonCat.sig)] (l ++ s :: u :: t :: r) :=
    ⟨by simp [Slab.src, Gen.dom, show x.1 = _ from hx], by simp [IsPath, Slab.tgt, Gen.cod]⟩
  have q2 : IsPath (l ++ s :: u :: t :: r)
      [(⟨l, .box (true, s, u), t :: r⟩ : Slab RibbonCat.sig)] (l ++ u :: s :: t :: r) := ⟨rfl, rfl⟩
  have q3 : IsPath (l ++ u :: s :: t :: r)
      [(⟨l ++ [u], .box (true, s, t), r⟩ : Slab RibbonCat.sig)] (l ++ u :: t :: s :: r) :=
    ⟨by simp [Slab.src, Gen.dom], by simp [IsPath, Slab.tgt, Gen.cod]⟩
  rw [push_push p1 p2, push_push (p1.append p2) p3, push_push q1 q2, push_push (q1.append q2) q3]
  exact push_congr _ _ (ofWord_yangBaxter l s t u r ((p1.append p2).append p3)
    ((q1.append q2).append q3))

/-! ### Cups and caps -/

theorem cross_cup (h : j ≤ i) (p s : Bool) (x : DeltaTangle) :
    cross (i + 2) p (cup j s x) = cup j s (cross i p x) := by
  rcases le_or_gt x.top.length (i + 1) with hi | hi
  · rw [cross_of_le hi]
    refine cross_of_le ?_ p
    rw [length_cup]
    omega
  · obtain ⟨l', a, b, r, hx, hl⟩ := exists_split_two hi
    obtain ⟨l, m, rfl, hj⟩ : ∃ l m, l' = l ++ m ∧ l.length = j :=
      ⟨l'.take j, l'.drop j, (List.take_append_drop j l').symm, by simp; omega⟩
    have hx' : x.top = l ++ (m ++ a :: b :: r) := by simp [hx]
    rw [cross_eq (l := l ++ s :: (!s) :: m) (s := a) (t := b) (r := r)
        (by simp [top_cup hx' hj s]) (by simp at hl ⊢; omega) p, cup_eq hx' hj,
      cup_eq (l := l) (r := m ++ b :: a :: r) (by simp [top_cross hx hl p]) hj,
      cross_eq hx hl]
    exact push_interchange l m r (.cup s) (.box (p, a, b)) hx'

theorem cup_cup_zero (h : i ≤ x.top.length) (s s' : Bool) :
    cup (i + 2) s (cup 0 s' x) = cup 0 s' (cup i s x) := by
  obtain ⟨l, r, hx, hl⟩ : ∃ l r, x.top = l ++ r ∧ l.length = i :=
    ⟨_, _, (List.take_append_drop i x.top).symm, by simp [h]⟩
  rw [cup_eq (l := s' :: (!s') :: l) (r := r)
      (by simp [top_cup (l := []) (r := x.top) (i := 0) rfl rfl s', hx]) (by simp [hl]) s,
    cup_eq (l := []) (r := l ++ r) (i := 0) hx rfl,
    cup_eq (l := []) (r := l ++ s :: (!s) :: r) (i := 0) (by simp [top_cup hx hl s]) rfl, cup_eq hx hl]
  exact push_interchange [] l r (.cup s') (.cup s) hx

theorem cross_cap (h : i + 2 ≤ j) (hx : x.top = l ++ (!s) :: s :: r) (hl : l.length = j)
    (p : Bool) : cross i p (cap j x) = cap j (cross i p x) := by
  obtain ⟨l₀, m', rfl, hi⟩ : ∃ l₀ m', l = l₀ ++ m' ∧ l₀.length = i :=
    ⟨l.take i, l.drop i, (List.take_append_drop i l).symm, by simp; omega⟩
  match m' with
  | [] => simp at hl; omega
  | [_] => simp at hl; omega
  | a :: b :: m =>
    have hx' : x.top = l₀ ++ a :: b :: (m ++ (!s) :: s :: r) := by simp [hx]
    have h1 : (cap j x).top = l₀ ++ a :: b :: (m ++ r) := by simp [top_cap hx hl]
    rw [cross_eq h1 hi, cap_eq hx hl,
      cap_eq (l := l₀ ++ b :: a :: m) (s := s) (r := r)
        (by simp [top_cross hx' hi p]) (by simpa using hl),
      cross_eq hx' hi]
    exact (push_interchange l₀ m r (.box (p, a, b)) (.cap s) hx').symm

theorem cap_cap {k : ℕ} (hx : x.top = l ++ (!s) :: s :: r) (hl : l.length = i)
    (hr : ∃ a m r', r = m ++ (!a) :: a :: r' ∧ i + m.length = k) :
    cap i (cap (k + 2) x) = cap k (cap i x) := by
  obtain ⟨a, m, r', rfl, hk⟩ := hr
  have hx' : x.top = (l ++ (!s) :: s :: m) ++ (!a) :: a :: r' := by simp [hx]
  rw [cap_eq (l := l) (s := s) (r := m ++ r')
      (by simp [top_cap hx' (i := k + 2) (by simp; omega)]) hl,
    cap_eq hx' (i := k + 2) (by simp; omega),
    cap_eq (l := l ++ m) (s := a) (r := r') (by simp [top_cap hx hl]) (by simp; omega),
    cap_eq hx hl]
  exact (push_interchange l m r' (.cap s) (.cap a) hx).symm

theorem cup_cap (h : i ≤ j) (hx : x.top = l ++ (!s) :: s :: r) (hl : l.length = j) (t : Bool) :
    cup i t (cap j x) = cap (j + 2) (cup i t x) := by
  obtain ⟨l₀, m, rfl, hi⟩ : ∃ l₀ m, l = l₀ ++ m ∧ l₀.length = i :=
    ⟨l.take i, l.drop i, (List.take_append_drop i l).symm, by simp; omega⟩
  have hx' : x.top = l₀ ++ (m ++ (!s) :: s :: r) := by simp [hx]
  rw [cup_eq (l := l₀) (r := m ++ r) (by simp [top_cap hx hl]) hi, cap_eq hx hl,
    cap_eq (l := l₀ ++ t :: (!t) :: m) (s := s) (r := r) (by simp [top_cup hx' hi t])
      (by simp at hl ⊢; omega), cup_eq hx' hi]
  exact (push_interchange l₀ m r (.cup t) (.cap s) hx').symm

/-- A strand on the left of a cup passes to its right. -/
theorem cup_right (h : i < x.top.length) (s : Bool) :
    cross (i + 1) true (cross i true (cup (i + 1) s x)) = cup i s x := by
  obtain ⟨l, t, r, hx, hl⟩ := exists_split_one h
  have h0 : x.top = (l ++ [t]) ++ r := by simp [hx]
  have h1 : (cup (i + 1) s x).top = l ++ t :: s :: (!s) :: r := by
    simp [top_cup h0 (i := i + 1) (by simp [hl]) s]
  have h2 : (cross i true (cup (i + 1) s x)).top = (l ++ [s]) ++ t :: (!s) :: r := by
    simp [top_cross h1 hl true]
  rw [cross_eq h2 (by simp [hl]), cross_eq h1 hl, cup_eq h0 (by simp [hl]), cup_eq hx hl]
  have p1 : IsPath x.1 [(⟨l ++ [t], .cup s, r⟩ : Slab RibbonCat.sig)]
      (l ++ t :: s :: (!s) :: r) :=
    ⟨h0, by simp [IsPath, Slab.tgt, Gen.cod]⟩
  have p2 : IsPath (l ++ t :: s :: (!s) :: r)
      [(⟨l, .box (true, t, s), (!s) :: r⟩ : Slab RibbonCat.sig)]
      (l ++ s :: t :: (!s) :: r) := ⟨rfl, rfl⟩
  have p3 : IsPath (l ++ s :: t :: (!s) :: r)
      [(⟨l ++ [s], .box (true, t, !s), r⟩ : Slab RibbonCat.sig)]
      (l ++ s :: (!s) :: t :: r) :=
    ⟨by simp [Slab.src, Gen.dom], by simp [IsPath, Slab.tgt, Gen.cod]⟩
  have q : IsPath x.1 [(⟨l, .cup s, t :: r⟩ : Slab RibbonCat.sig)]
      (l ++ s :: (!s) :: t :: r) := ⟨hx, rfl⟩
  rw [push_push p1 p2, push_push (p1.append p2) p3]
  exact push_congr _ q (ofWord_cupRight l s t r ((p1.append p2).append p3) q)

/-- A strand on the right of a cup passes to its left. -/
theorem cup_left (h : i < x.top.length) (s : Bool) :
    cross i true (cross (i + 1) true (cup i s x)) = cup (i + 1) s x := by
  obtain ⟨l, t, r, hx, hl⟩ := exists_split_one h
  have h0 : x.top = (l ++ [t]) ++ r := by simp [hx]
  have h1 : (cup i s x).top = (l ++ [s]) ++ (!s) :: t :: r := by simp [top_cup hx hl s]
  have h2 : (cross (i + 1) true (cup i s x)).top = l ++ s :: t :: (!s) :: r := by
    simp [top_cross h1 (i := i + 1) (by simp [hl]) true]
  rw [cross_eq h2 hl, cross_eq h1 (by simp [hl]), cup_eq hx hl, cup_eq h0 (by simp [hl])]
  have p1 : IsPath x.1 [(⟨l, .cup s, t :: r⟩ : Slab RibbonCat.sig)]
      (l ++ s :: (!s) :: t :: r) := ⟨hx, rfl⟩
  have p2 : IsPath (l ++ s :: (!s) :: t :: r)
      [(⟨l ++ [s], .box (true, !s, t), r⟩ : Slab RibbonCat.sig)]
      (l ++ s :: t :: (!s) :: r) :=
    ⟨by simp [Slab.src, Gen.dom], by simp [IsPath, Slab.tgt, Gen.cod]⟩
  have p3 : IsPath (l ++ s :: t :: (!s) :: r)
      [(⟨l, .box (true, s, t), (!s) :: r⟩ : Slab RibbonCat.sig)]
      (l ++ t :: s :: (!s) :: r) := ⟨rfl, rfl⟩
  have q : IsPath x.1 [(⟨l ++ [t], .cup s, r⟩ : Slab RibbonCat.sig)]
      (l ++ t :: s :: (!s) :: r) :=
    ⟨h0, by simp [IsPath, Slab.tgt, Gen.cod]⟩
  rw [push_push p1 p2, push_push (p1.append p2) p3]
  exact push_congr _ q (ofWord_cupLeft l s t r ((p1.append p2).append p3) q)

/-- A strand on the left of a cap passes to its right. -/
theorem cap_right (hx : x.top = l ++ t :: (!s) :: s :: r) (hl : l.length = i) :
    cap i (cross (i + 1) true (cross i true x)) = cap (i + 1) x := by
  have h0 : x.top = (l ++ [t]) ++ (!s) :: s :: r := by simp [hx]
  have h1 : (cross i true x).top = (l ++ [!s]) ++ t :: s :: r := by simp [top_cross hx hl true]
  have h2 : (cross (i + 1) true (cross i true x)).top = l ++ (!s) :: s :: t :: r := by
    simp [top_cross h1 (i := i + 1) (by simp [hl]) true]
  rw [cap_eq h2 hl, cross_eq h1 (by simp [hl]), cross_eq hx hl, cap_eq h0 (by simp [hl])]
  have p1 : IsPath x.1 [(⟨l, .box (true, t, !s), s :: r⟩ : Slab RibbonCat.sig)]
      (l ++ (!s) :: t :: s :: r) := ⟨hx, rfl⟩
  have p2 : IsPath (l ++ (!s) :: t :: s :: r)
      [(⟨l ++ [!s], .box (true, t, s), r⟩ : Slab RibbonCat.sig)]
      (l ++ (!s) :: s :: t :: r) :=
    ⟨by simp [Slab.src, Gen.dom], by simp [IsPath, Slab.tgt, Gen.cod]⟩
  have p3 : IsPath (l ++ (!s) :: s :: t :: r)
      [(⟨l, .cap s, t :: r⟩ : Slab RibbonCat.sig)] (l ++ t :: r) := ⟨rfl, rfl⟩
  have q : IsPath x.1 [(⟨l ++ [t], .cap s, r⟩ : Slab RibbonCat.sig)] (l ++ t :: r) :=
    ⟨h0, by simp [IsPath, Slab.tgt, Gen.cod]⟩
  rw [push_push p1 p2, push_push (p1.append p2) p3]
  exact push_congr _ q (ofWord_capRight l s t r ((p1.append p2).append p3) q)

/-- A strand on the right of a cap passes to its left. -/
theorem cap_left (hx : x.top = l ++ (!s) :: s :: t :: r) (hl : l.length = i) :
    cap (i + 1) (cross i true (cross (i + 1) true x)) = cap i x := by
  have h0 : x.top = (l ++ [!s]) ++ s :: t :: r := by simp [hx]
  have h1 : (cross (i + 1) true x).top = l ++ (!s) :: t :: s :: r := by
    simp [top_cross h0 (i := i + 1) (by simp [hl]) true]
  have h2 : (cross i true (cross (i + 1) true x)).top = (l ++ [t]) ++ (!s) :: s :: r := by
    simp [top_cross h1 hl true]
  rw [cap_eq h2 (by simp [hl]), cross_eq h1 hl, cross_eq h0 (by simp [hl]), cap_eq hx hl]
  have p1 : IsPath x.1 [(⟨l ++ [!s], .box (true, s, t), r⟩ : Slab RibbonCat.sig)]
      (l ++ (!s) :: t :: s :: r) :=
    ⟨h0, by simp [IsPath, Slab.tgt, Gen.cod]⟩
  have p2 : IsPath (l ++ (!s) :: t :: s :: r)
      [(⟨l, .box (true, !s, t), s :: r⟩ : Slab RibbonCat.sig)]
      (l ++ t :: (!s) :: s :: r) := ⟨rfl, rfl⟩
  have p3 : IsPath (l ++ t :: (!s) :: s :: r)
      [(⟨l ++ [t], .cap s, r⟩ : Slab RibbonCat.sig)] (l ++ t :: r) :=
    ⟨by simp [Slab.src, Gen.dom], by simp [IsPath, Slab.tgt, Gen.cod]⟩
  have q : IsPath x.1 [(⟨l, .cap s, t :: r⟩ : Slab RibbonCat.sig)] (l ++ t :: r) := ⟨hx, rfl⟩
  rw [push_push p1 p2, push_push (p1.append p2) p3]
  exact push_congr _ q (ofWord_capLeft l s t r ((p1.append p2).append p3) q)

/-- The zigzag with the cap on the right. -/
theorem cap_cup_right (hx : x.top = l ++ s :: r) (hl : l.length = i) :
    cap (i + 1) (cup i s x) = x := by
  have h1 : (cup i s x).top = (l ++ [s]) ++ (!s) :: s :: r := by simp [top_cup hx hl s]
  rw [cap_eq h1 (by simp [hl]), cup_eq hx hl]
  have p1 : IsPath x.1 [(⟨l, .cup s, s :: r⟩ : Slab RibbonCat.sig)]
      (l ++ s :: (!s) :: s :: r) := ⟨hx, rfl⟩
  have p2 : IsPath (l ++ s :: (!s) :: s :: r)
      [(⟨l ++ [s], .cap s, r⟩ : Slab RibbonCat.sig)] x.1 :=
    ⟨by simp [Slab.src, Gen.dom],
      by simp [IsPath, Slab.tgt, Gen.cod, show x.1 = _ from hx]⟩
  rw [push_push p1 p2]
  refine (push_congr (p1.append p2) (X' := []) rfl (congrArg proj.map ?_)).trans (push_nil x)
  exact homMk_eq_of_steps (.single (Step.mk [] [] (Basic.zig l r s))) (X := (Obj.mk x.1 : Obj RibbonCat.sig))
    (Y := (Obj.mk x.1 : Obj RibbonCat.sig)) _ _

/-- The zigzag with the cap on the left. -/
theorem cap_cup_left (hx : x.top = l ++ (!s) :: r) (hl : l.length = i) :
    cap i (cup (i + 1) s x) = x := by
  have h0 : x.top = (l ++ [!s]) ++ r := by simp [hx]
  have h1 : (cup (i + 1) s x).top = l ++ (!s) :: s :: (!s) :: r := by
    simp [top_cup h0 (i := i + 1) (by simp [hl]) s]
  rw [cap_eq h1 hl, cup_eq h0 (by simp [hl])]
  have p1 : IsPath x.1 [(⟨l ++ [!s], .cup s, r⟩ : Slab RibbonCat.sig)]
      (l ++ (!s) :: s :: (!s) :: r) :=
    ⟨h0, by simp [IsPath, Slab.tgt, Gen.cod]⟩
  have p2 : IsPath (l ++ (!s) :: s :: (!s) :: r)
      [(⟨l, .cap s, (!s) :: r⟩ : Slab RibbonCat.sig)] x.1 := ⟨rfl, hx.symm⟩
  rw [push_push p1 p2]
  refine (push_congr (p1.append p2) (X' := []) rfl (congrArg proj.map ?_)).trans (push_nil x)
  exact homMk_eq_of_steps (.single (Step.mk [] [] (Basic.zag l r s))) (X := (Obj.mk x.1 : Obj RibbonCat.sig))
    (Y := (Obj.mk x.1 : Obj RibbonCat.sig)) _ _

/-! ### Curls -/

theorem isPath_curl (hx : x.top = l ++ s :: r) (n : ℤ) :
    IsPath x.1 (twistSlabs n s l r) x.1 :=
  isPath_twistSlabs_iff.2 ⟨rfl, fun _ => hx⟩

theorem curl_of_le (h : x.top.length ≤ i) : curl i n x = x := by
  by_cases hn : n = 0
  · subst hn
    exact push_nil x
  · refine push_of_not fun w hw => ?_
    have := congrArg List.length ((isPath_twistSlabs_iff.1 hw).2 hn)
    simp only [top, List.length_append, List.length_cons, List.length_take, List.length_drop]
      at this h
    omega

theorem curl_curl (i : ℕ) (n n' : ℤ) (x : DeltaTangle) :
    curl i n' (curl i n x) = curl i (n + n') x := by
  rcases le_or_gt x.top.length i with h | h
  · rw [curl_of_le h, curl_of_le h, curl_of_le h]
  · obtain ⟨l, s, r, hx, hl⟩ := exists_split_one h
    rw [curl_eq (by rw [top_curl]; exact hx) hl, curl_eq hx hl, curl_eq hx hl,
      push_push (isPath_curl hx n) (isPath_curl hx n')]
    exact push_congr ((isPath_curl hx n).append (isPath_curl hx n')) (isPath_curl hx _)
      (ofWord_twist_add n n' s l r _ _)

theorem curl_zero (i : ℕ) (x : DeltaTangle) : curl i 0 x = x := push_nil x

theorem curl_comm (i j : ℕ) (n n' : ℤ) (x : DeltaTangle) :
    curl i n (curl j n' x) = curl j n' (curl i n x) := by
  wlog h : i < j generalizing i j n n'
  · rcases eq_or_lt_of_le (not_lt.1 h) with rfl | h'
    · rw [curl_curl, curl_curl, add_comm]
    · exact (this j i n' n h').symm
  rcases le_or_gt x.top.length j with hj | hj
  · rw [curl_of_le hj, curl_of_le (x := curl i n x) (by rwa [top_curl])]
  · obtain ⟨l', t, r, hx, hl⟩ := exists_split_one hj
    obtain ⟨l, m', e, hi⟩ : ∃ l m', l' = l ++ m' ∧ l.length = i :=
      ⟨l'.take i, l'.drop i, (List.take_append_drop i l').symm, by simp; omega⟩
    match m', e with
    | [], e => subst e; simp at hl; omega
    | s :: m, e =>
      subst e
      have hx' : x.top = l ++ s :: (m ++ t :: r) := by simp [hx]
      rw [curl_eq (x := curl j n' x) (by rw [top_curl]; exact hx') hi,
        curl_eq (x := curl i n x) (by rw [top_curl]; exact hx) hl, curl_eq hx hl, curl_eq hx' hi,
        push_push (isPath_curl hx n') (isPath_curl hx' n),
        push_push (isPath_curl hx' n) (isPath_curl hx n')]
      exact (push_congr ((isPath_curl hx' n).append (isPath_curl hx n'))
        ((isPath_curl hx n').append (isPath_curl hx' n))
        (ofWord_twist_twist n n' s t l m r _ _)).symm

/-- Curls pass a crossing along their strand. -/
theorem cross_curl (h : i + 1 < x.top.length) (j : ℕ) (p : Bool) (n : ℤ) :
    cross i p (curl (Equiv.swap i (i + 1) j) n x) = curl j n (cross i p x) := by
  obtain ⟨l, s, t, r, hx, hi⟩ := exists_split_two h
  have hc : (cross i p x).top = l ++ t :: s :: r := top_cross hx hi p
  have p1 : IsPath x.1 [(⟨l, .box (p, s, t), r⟩ : Slab RibbonCat.sig)] (l ++ t :: s :: r) :=
    ⟨hx, rfl⟩
  rcases le_or_gt x.top.length j with hj | hj
  · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), curl_of_le hj,
      curl_of_le (by rwa [length_cross])]
  rcases lt_trichotomy j i with hji | rfl | hji
  · obtain ⟨l₀, m', e, hl₀⟩ : ∃ l₀ m', l = l₀ ++ m' ∧ l₀.length = j :=
      ⟨l.take j, l.drop j, (List.take_append_drop j l).symm, by simp; omega⟩
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    match m', e with
    | [], e => subst e; simp at hi; omega
    | u :: m, e =>
      subst e
      have hx' : x.top = l₀ ++ u :: (m ++ s :: t :: r) := by simp [hx]
      have hc' : (cross i p x).top = l₀ ++ u :: (m ++ t :: s :: r) := by simp [hc]
      have p2 : IsPath (l₀ ++ u :: m ++ t :: s :: r) (twistSlabs n u l₀ (m ++ t :: s :: r))
          (l₀ ++ u :: m ++ t :: s :: r) :=
        isPath_twistSlabs_iff.2 ⟨rfl, fun _ => by simp⟩
      rw [cross_eq (x := curl j n x) (by rw [top_curl]; exact hx) hi, curl_eq hx' hl₀,
        curl_eq hc' hl₀, cross_eq hx hi, push_push (isPath_curl hx' n) p1, push_push p1 p2]
      exact push_congr ((isPath_curl hx' n).append p1) (p1.append p2)
        (ofWord_twist_left n u l₀ m r (.box (p, s, t)) _ _)
  · rw [Equiv.swap_apply_left]
    have hx' : x.top = (l ++ [s]) ++ t :: r := by simp [hx]
    have p2 : IsPath (l ++ t :: s :: r) (twistSlabs n t l (s :: r)) (l ++ t :: s :: r) :=
      isPath_twistSlabs_iff.2 ⟨rfl, fun _ => rfl⟩
    rw [cross_eq (x := curl (j + 1) n x) (by rw [top_curl]; exact hx) hi,
      curl_eq hx' (i := j + 1) (by simp [hi]), curl_eq hc hi, cross_eq hx hi,
      push_push (isPath_curl hx' n) p1, push_push p1 p2]
    exact push_congr ((isPath_curl hx' n).append p1) (p1.append p2)
      (ofWord_twist_cross_snd n p s t l r _ _)
  rcases eq_or_lt_of_le (show i + 1 ≤ j from hji) with rfl | hji'
  · rw [Equiv.swap_apply_right]
    have hc' : (cross i p x).top = (l ++ [t]) ++ s :: r := by simp [hc]
    have p2 : IsPath (l ++ t :: s :: r) (twistSlabs n s (l ++ [t]) r) (l ++ t :: s :: r) :=
      isPath_twistSlabs_iff.2 ⟨rfl, fun _ => by simp⟩
    rw [cross_eq (x := curl i n x) (by rw [top_curl]; exact hx) hi, curl_eq hx hi,
      curl_eq hc' (by simp [hi]), cross_eq hx hi, push_push (isPath_curl hx n) p1, push_push p1 p2]
    exact push_congr ((isPath_curl hx n).append p1) (p1.append p2)
      (ofWord_twist_cross_fst n p s t l r _ _)
  · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    have hjr : j - (i + 2) < r.length := by simp [hx] at hj; omega
    obtain ⟨m, u, r', rfl, hm⟩ : ∃ m u r', r = m ++ u :: r' ∧ m.length = j - (i + 2) :=
      ⟨r.take (j - (i + 2)), r[j - (i + 2)], r.drop (j - (i + 2) + 1),
        by rw [List.getElem_cons_drop, List.take_append_drop], by simp; omega⟩
    have hx' : x.top = (l ++ s :: t :: m) ++ u :: r' := by simp [hx]
    have hc' : (cross i p x).top = (l ++ t :: s :: m) ++ u :: r' := by simp [hc]
    have hlj : (l ++ s :: t :: m).length = j := by simp; omega
    have hlj' : (l ++ t :: s :: m).length = j := by simp; omega
    have p2 : IsPath (l ++ t :: s :: (m ++ u :: r')) (twistSlabs n u (l ++ t :: s :: m) r')
        (l ++ t :: s :: (m ++ u :: r')) :=
      isPath_twistSlabs_iff.2 ⟨rfl, fun _ => by simp⟩
    rw [cross_eq (x := curl j n x) (by rw [top_curl]; exact hx) hi, curl_eq hx' hlj,
      curl_eq hc' hlj', cross_eq hx hi, push_push (isPath_curl hx' n) p1, push_push p1 p2]
    exact push_congr ((isPath_curl hx' n).append p1) (p1.append p2)
      (ofWord_twist_right n u l m r' (.box (p, s, t)) _ _)

theorem curl_cup_zero (h : i < x.top.length) (n : ℤ) (s : Bool) :
    curl (i + 2) n (cup 0 s x) = cup 0 s (curl i n x) := by
  obtain ⟨l, t, r, hx, hl⟩ := exists_split_one h
  have h1 : (cup 0 s x).top = (s :: (!s) :: l) ++ t :: r := by
    simp [top_cup (x := x) (l := []) (r := x.top) (i := 0) rfl rfl s, hx]
  have p1 : IsPath x.1 [(⟨[], .cup s, l ++ t :: r⟩ : Slab RibbonCat.sig)]
      (s :: (!s) :: (l ++ t :: r)) := ⟨hx, rfl⟩
  have p2 : IsPath (s :: (!s) :: (l ++ t :: r)) (twistSlabs n t (s :: (!s) :: l) r)
      (s :: (!s) :: (l ++ t :: r)) :=
    isPath_twistSlabs_iff.2 ⟨rfl, fun _ => by simp⟩
  rw [curl_eq h1 (by simp [hl]),
    cup_eq (x := curl i n x) (l := []) (r := l ++ t :: r) (i := 0) (by rw [top_curl]; exact hx) rfl,
    curl_eq hx hl, cup_eq (l := []) (r := l ++ t :: r) (i := 0) hx rfl, push_push p1 p2,
    push_push (isPath_curl hx n) p1]
  exact (push_congr ((isPath_curl hx n).append p1) (p1.append p2)
    (ofWord_twist_right n t [] l r (.cup s) _ _)).symm

theorem curl_cap (h : i < j) (hx : x.top = l ++ (!s) :: s :: r) (hl : l.length = j) (n : ℤ) :
    curl i n (cap j x) = cap j (curl i n x) := by
  obtain ⟨l₀, m', e, hi⟩ : ∃ l₀ m', l = l₀ ++ m' ∧ l₀.length = i :=
    ⟨l.take i, l.drop i, (List.take_append_drop i l).symm, by simp; omega⟩
  match m', e with
  | [], e => subst e; simp at hl; omega
  | t :: m, e =>
    subst e
    have hx' : x.top = l₀ ++ t :: (m ++ (!s) :: s :: r) := by simp [hx]
    have hc : (cap j x).top = l₀ ++ t :: (m ++ r) := by simp [top_cap hx hl]
    have p1 : IsPath x.1 [(⟨l₀ ++ t :: m, .cap s, r⟩ : Slab RibbonCat.sig)]
        (l₀ ++ t :: (m ++ r)) := ⟨hx, by simp [IsPath, Slab.tgt, Gen.cod]⟩
    have p2 : IsPath (l₀ ++ t :: (m ++ r)) (twistSlabs n t l₀ (m ++ r)) (l₀ ++ t :: (m ++ r)) :=
      isPath_twistSlabs_iff.2 ⟨rfl, fun _ => rfl⟩
    rw [curl_eq hc hi, cap_eq hx hl,
      cap_eq (x := curl i n x) (by rw [top_curl]; exact hx) hl, curl_eq hx' hi,
      push_push p1 p2, push_push (isPath_curl hx' n) p1]
    exact (push_congr ((isPath_curl hx' n).append p1) (p1.append p2)
      (ofWord_twist_left n t l₀ m r (.cap s) _ _)).symm

/-- Curls slide along a cup. -/
theorem curl_cup (h : i ≤ x.top.length) (n : ℤ) (s : Bool) :
    curl i n (cup i s x) = curl (i + 1) n (cup i s x) := by
  obtain ⟨l, r, hx, hl⟩ : ∃ l r, x.top = l ++ r ∧ l.length = i :=
    ⟨_, _, (List.take_append_drop i x.top).symm, by simp [h]⟩
  have h1 : (cup i s x).top = (l ++ [s]) ++ (!s) :: r := by simp [top_cup hx hl s]
  have p1 : IsPath x.1 [(⟨l, .cup s, r⟩ : Slab RibbonCat.sig)] (l ++ s :: (!s) :: r) := ⟨hx, rfl⟩
  have p2 : IsPath (l ++ s :: (!s) :: r) (twistSlabs n s l ((!s) :: r))
      (l ++ s :: (!s) :: r) := isPath_twistSlabs_iff.2 ⟨rfl, fun _ => rfl⟩
  have p3 : IsPath (l ++ s :: (!s) :: r) (twistSlabs n (!s) (l ++ [s]) r)
      (l ++ s :: (!s) :: r) := isPath_twistSlabs_iff.2 ⟨rfl, fun _ => by simp⟩
  rw [curl_eq (top_cup hx hl s) hl, curl_eq h1 (by simp [hl]), cup_eq hx hl, push_push p1 p2,
    push_push p1 p3]
  exact push_congr (p1.append p2) (p1.append p3) (ofWord_cup_twist n s l r _ _)

/-- The cup of the other sign. -/
theorem cup_flip (h : i ≤ x.top.length) (s : Bool) :
    cup i (!s) x = cross i true (curl i 1 (cup i s x)) := by
  obtain ⟨l, r, hx, hl⟩ : ∃ l r, x.top = l ++ r ∧ l.length = i :=
    ⟨_, _, (List.take_append_drop i x.top).symm, by simp [h]⟩
  have h1 := top_cup hx hl s
  have p1 : IsPath x.1 [(⟨l, .cup s, r⟩ : Slab RibbonCat.sig)] (l ++ s :: (!s) :: r) := ⟨hx, rfl⟩
  have p2 : IsPath (l ++ s :: (!s) :: r) (twistSlabs 1 s l ((!s) :: r))
      (l ++ s :: (!s) :: r) := isPath_twistSlabs_iff.2 ⟨rfl, fun _ => rfl⟩
  have p3 : IsPath (l ++ s :: (!s) :: r) [(⟨l, .box (true, s, !s), r⟩ : Slab RibbonCat.sig)]
      (l ++ (!s) :: s :: r) := ⟨rfl, rfl⟩
  have q : IsPath x.1 [(⟨l, .cup (!s), r⟩ : Slab RibbonCat.sig)] (l ++ (!s) :: s :: r) :=
    ⟨hx, by simp [IsPath, Slab.tgt, Gen.cod]⟩
  rw [cross_eq (x := curl i 1 (cup i s x)) (by rw [top_curl]; exact h1) hl, curl_eq h1 hl,
    cup_eq hx hl, cup_eq hx hl, push_push p1 p2, push_push (p1.append p2) p3]
  exact (push_congr _ q
    (ofWord_cup_flip l s r ((p1.append p2).append p3) q)).symm

/-- The cap of the other sign. -/
theorem cap_flip (hx : x.top = l ++ s :: (!s) :: r) (hl : l.length = i) :
    cap i x = cap i (cross i true (curl i 1 x)) := by
  have hy : (curl i 1 x).top = l ++ s :: (!s) :: r := by rw [top_curl]; exact hx
  have p1 : IsPath x.1 (twistSlabs 1 s l ((!s) :: r)) x.1 := isPath_curl hx 1
  have p2 : IsPath x.1 [(⟨l, .box (true, s, !s), r⟩ : Slab RibbonCat.sig)]
      (l ++ (!s) :: s :: r) := ⟨hx, rfl⟩
  have p3 : IsPath (l ++ (!s) :: s :: r) [(⟨l, .cap s, r⟩ : Slab RibbonCat.sig)] (l ++ r) :=
    ⟨rfl, rfl⟩
  have q : IsPath x.1 [(⟨l, .cap (!s), r⟩ : Slab RibbonCat.sig)] (l ++ r) :=
    ⟨by simp [Slab.src, Gen.dom, show x.1 = _ from hx], rfl⟩
  rw [cap_eq (s := !s) (r := r) (by simpa using hx) hl, cap_eq (top_cross hy hl true) hl,
    cross_eq hy hl, curl_eq hx hl, push_push p1 p2, push_push (p1.append p2) p3]
  exact (push_congr ((p1.append p2).append p3) q (by
    simpa [List.append_assoc] using ofWord_cap_flip l s r (by
      simpa [List.append_assoc] using (p1.append p2).append p3) q)).symm

/-! ### The delta move -/

/-- Double crossings of neighbouring pairs commute. -/
theorem cross_sq_comm (h : i + 2 < x.top.length) :
    cross (i + 1) true (cross (i + 1) true (cross i true (cross i true x))) =
      cross i true (cross i true (cross (i + 1) true (cross (i + 1) true x))) := by
  have key : ∀ y : DeltaTangle, i + 2 < y.top.length →
      cross (i + 1) false (cross (i + 1) false (cross i false (cross i false
        (cross (i + 1) true (cross (i + 1) true (cross i true (cross i true y))))))) = y := by
    intro y hy
    obtain ⟨l, a, b, r', hy', hl⟩ := exists_split_two (show i + 1 < y.top.length by omega)
    obtain ⟨c, r, rfl⟩ : ∃ c r, r' = c :: r := by
      cases r' with
      | nil => simp [hy'] at hy; omega
      | cons c r => exact ⟨c, r, rfl⟩
    obtain ⟨u, W, hW, rfl⟩ := y.exists_eq_mk
    obtain rfl : u = l ++ a :: b :: c :: r := hy'
    have step : ∀ (z : DeltaTangle) (p a b : Bool) (l r : List Bool) (i : ℕ),
        z.top = l ++ a :: b :: r → l.length = i →
        cross i p (cross i p z) = push (doubleCrossing p l a b r) z := by
      intro z p a b l r i hz hl
      rw [cross_eq (top_cross hz hl p) hl, cross_eq hz hl]
      exact push_push (u := l ++ b :: a :: r) ⟨hz, rfl⟩ (w := l ++ a :: b :: r) ⟨rfl, rfl⟩
    have P : ∀ (p a b : Bool) (l r : List Bool), IsPath (l ++ a :: b :: r)
        (doubleCrossing p l a b r) (l ++ a :: b :: r) := fun p a b l r => ⟨rfl, rfl, rfl⟩
    have P2 : ∀ p, IsPath (l ++ a :: b :: c :: r) (doubleCrossing p (l ++ [a]) b c r)
        (l ++ a :: b :: c :: r) := fun p => by simpa using P p b c (l ++ [a]) r
    rw [step _ true a b l (c :: r) i rfl hl, push_mk hW (P true a b l (c :: r)),
      step _ true b c (l ++ [a]) r (i + 1) (show l ++ a :: b :: c :: r = _ by simp) (by simp [hl]),
      push_mk _ (P2 true),
      step _ false a b l (c :: r) i rfl hl, push_mk _ (P false a b l (c :: r)),
      step _ false b c (l ++ [a]) r (i + 1) (show l ++ a :: b :: c :: r = _ by simp) (by simp [hl]),
      push_mk _ (P2 false)]
    symm
    refine mk_eq_of_step ?_
    have := DeltaStep.insert (v := []) W [] l a b c r (w := l ++ a :: b :: c :: r)
      (by simpa using hW) (by simp [IsPath])
    simpa [borromeanSlabs, List.append_assoc] using this
  have hlen : i + 2 < (cross i true (cross i true
      (cross (i + 1) true (cross (i + 1) true x)))).top.length := by
    simpa [length_cross] using h
  have hxy := key x h
  generalize cross (i + 1) true (cross (i + 1) true (cross i true (cross i true x))) = y at hxy ⊢
  conv_rhs => rw [← hxy]
  have c1 := fun (j : ℕ) (z : DeltaTangle) => cross_cross_cancel j false z
  simp only [Bool.not_false] at c1
  rw [c1, c1, c1, c1]

end FiniteTypeFoundations.DeltaTangle

end
