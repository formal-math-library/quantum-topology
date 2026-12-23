/-
Lists of points along a pairing, with closed lists, and the cut of a pair.
-/
import Canon.Lemmas.Diagram.DetachSmooth
import Mathlib.Data.List.Basic

/-!
# Threads

A pairing whose pairs are joined by lists of points, read backwards from the other end, together
with closed lists, the loops.  Cutting out two ends and joining their first points by a new list
gives threads of the pairing with the pair cut out, and one more loop when the two ends were
partners.

## Main definitions

* `Diagram.Consec`, `Diagram.Threads`, `Diagram.Threads.IsThreaded`, `Diagram.Threads.cut`.

## Main results

* `Diagram.Threads.IsThreaded.cut`, `Diagram.Threads.IsThreaded.adj_cut`.
-/

namespace Diagram

variable {α V : Type*}

/-- The points `p` and `q` are neighbours in the list, in either order. -/
def Consec : List V → V → V → Prop
  | a :: b :: l, p, q => (p = a ∧ q = b ∨ p = b ∧ q = a) ∨ Consec (b :: l) p q
  | _, _, _ => False

variable {p q A B : V} {l l₁ l₂ : List V}

theorem consec_cons_cons {a b : V} :
    Consec (a :: b :: l) p q ↔ (p = a ∧ q = b ∨ p = b ∧ q = a) ∨ Consec (b :: l) p q :=
  Iff.rfl

theorem Consec.symm : ∀ {l : List V}, Consec l p q → Consec l q p
  | _ :: _ :: _, h => h.imp (fun h => h.symm.imp And.symm And.symm) Consec.symm
  | [], h => h.elim
  | [_], h => h.elim

theorem Consec.mem : ∀ {l : List V}, Consec l p q → p ∈ l ∧ q ∈ l
  | a :: b :: l, h => by
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨List.mem_cons_of_mem _ h.mem.1, List.mem_cons_of_mem _ h.mem.2⟩
  | [], h => h.elim
  | [_], h => h.elim

theorem consec_append : ∀ {l₁ l₂ : List V},
    Consec (l₁ ++ l₂) p q ↔ Consec l₁ p q ∨ Consec l₂ p q ∨
      ∃ a ∈ l₁.getLast?, ∃ b ∈ l₂.head?, p = a ∧ q = b ∨ p = b ∧ q = a
  | [], l₂ => by simp [Consec]
  | [a], [] => by simp [Consec]
  | [a], b :: l => by
    simp only [List.singleton_append, consec_cons_cons, List.getLast?_singleton, List.head?_cons,
      Option.mem_def, Option.some.injEq, exists_eq_left', Consec, false_or]
    exact or_comm
  | a :: b :: l, l₂ => by
    rw [List.cons_append, List.cons_append, consec_cons_cons, ← List.cons_append,
      consec_append (l₁ := b :: l), consec_cons_cons, List.getLast?_cons_cons]
    simp only [or_assoc]

theorem consec_reverse : ∀ {l : List V}, Consec l.reverse p q ↔ Consec l p q
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a :: b :: l => by
    rw [List.reverse_cons, consec_append, consec_reverse, List.getLast?_reverse, consec_cons_cons]
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq, exists_eq_left', Consec,
      false_or]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (h.symm.imp (fun h => h) fun h => h)
    · rintro (h | h)
      · exact Or.inr (h.symm.imp (fun h => h) fun h => h)
      · exact Or.inl h

/-- Two lists glued by a list between the last point of the first and the first point of the
second. -/
theorem consec_glue {J : List V} (h₁ : l₁.getLast? = some A) (h₂ : l₂.head? = some B) :
    Consec (l₁ ++ J ++ l₂) p q ↔
      Consec l₁ p q ∨ Consec l₂ p q ∨ Consec (A :: (J ++ [B])) p q := by
  have hA : A :: (J ++ [B]) = [A] ++ (J ++ [B]) := rfl
  have hh : (J ++ l₂).head? = (J ++ [B]).head? := by
    cases J with
    | nil => simpa using h₂
    | cons a J => rfl
  have hs : ∀ x, ¬ Consec [x] p q := fun _ h => h
  rw [hA, List.append_assoc, consec_append (l₁ := l₁), consec_append (l₁ := [A]),
    consec_append (l₁ := J), consec_append (l₁ := J), h₁, h₂, hh, List.getLast?_singleton,
    List.head?_cons, iff_false_intro (hs A), iff_false_intro (hs B)]
  simp only [false_or, or_assoc, or_left_comm]

/-- Neighbours in a list, by their places. -/
theorem consec_iff_getElem : ∀ {l : List V}, Consec l p q ↔
    ∃ r, ∃ hr : r + 1 < l.length, p = l[r] ∧ q = l[r + 1] ∨ p = l[r + 1] ∧ q = l[r]
  | [] => by simp [Consec]
  | [a] => by simp [Consec]
  | a :: b :: l => by
    rw [consec_cons_cons, consec_iff_getElem]
    constructor
    · rintro (h | ⟨r, hr, h⟩)
      · exact ⟨0, by simp, h⟩
      · exact ⟨r + 1, by simp at hr ⊢; omega, h⟩
    · rintro ⟨_ | r, hr, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨r, by simp at hr ⊢; omega, h⟩

/-- A pairing with lists of points along the pairs, and loops. -/
structure Threads (α V : Type*) where
  /-- The pairing. -/
  edge : α → α
  /-- The list of points from an end to its partner. -/
  path : α → List V
  /-- The ends that are present. -/
  live : Set α
  /-- The closed lists. -/
  loops : List (List V)

namespace Threads

variable (T : Threads α V)

/-- A point of the threads. -/
def IsPoint (p : V) : Prop :=
  (∃ x ∈ T.live, p ∈ T.path x) ∨ ∃ l ∈ T.loops, p ∈ l

/-- Two points joined by a step of the threads. -/
def Adj (p q : V) : Prop :=
  (∃ x ∈ T.live, Consec (T.path x) p q) ∨ ∃ l ∈ T.loops, Consec (l ++ l.take 1) p q

/-- The threads are lists with distinct points, apart from each other. -/
structure IsThreaded : Prop where
  /-- The pairing is an involution. -/
  edge_edge : ∀ x, T.edge (T.edge x) = x
  /-- The pairing has no fixed points. -/
  edge_ne : ∀ x, T.edge x ≠ x
  /-- Partners are present together. -/
  live_edge : ∀ x ∈ T.live, T.edge x ∈ T.live
  /-- A list has three points at least. -/
  three_le : ∀ x ∈ T.live, 3 ≤ (T.path x).length
  /-- The list of the partner is read backwards. -/
  path_edge : ∀ x ∈ T.live, T.path (T.edge x) = (T.path x).reverse
  /-- No list repeats a point. -/
  nodup : ∀ x ∈ T.live, (T.path x).Nodup
  /-- Only the lists of partners share points. -/
  disjoint : ∀ x ∈ T.live, ∀ y ∈ T.live, ∀ p ∈ T.path x, p ∈ T.path y → y = x ∨ y = T.edge x
  /-- A loop has three distinct points at least. -/
  loop_three : ∀ l ∈ T.loops, 3 ≤ l.length ∧ l.Nodup
  /-- Loops share no point with lists. -/
  loop_path : ∀ l ∈ T.loops, ∀ x ∈ T.live, ∀ p ∈ l, p ∉ T.path x
  /-- Loops share no point with each other. -/
  loop_loop : T.loops.Pairwise List.Disjoint

variable [DecidableEq α]

/-- The ends `a`, `b` are cut out and their first points joined through the new points `J`. -/
def cut (a b : α) (J : List V) : Threads α V where
  edge := detach T.edge a b
  path x := if T.edge x = a then T.path x ++ J ++ T.path b
    else if T.edge x = b then T.path x ++ J.reverse ++ T.path a else T.path x
  live := T.live \ {a, b}
  loops := if T.edge a = b then (T.path a ++ J.reverse) :: T.loops else T.loops

variable {T} {a b : α} {J : List V}

theorem path_cut_prefix (x : α) : T.path x <+: (T.cut a b J).path x := by
  simp only [cut]
  split_ifs
  · exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  · exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  · exact List.prefix_rfl

theorem length_loops_cut :
    (T.cut a b J).loops.length = T.loops.length + if T.edge a = b then 1 else 0 := by
  simp only [cut]
  split_ifs <;> simp

theorem live_cut {x : α} : x ∈ (T.cut a b J).live ↔ x ∈ T.live ∧ x ≠ a ∧ x ≠ b := by
  simp [cut, not_or]

namespace IsThreaded

omit [DecidableEq α] in
theorem edge_injective (h : T.IsThreaded) : Function.Injective T.edge :=
  Function.Involutive.injective h.edge_edge

omit [DecidableEq α] in
theorem getLast_path (h : T.IsThreaded) {x : α} (hx : x ∈ T.live) :
    (T.path x).getLast? = (T.path (T.edge x)).head? := by
  rw [h.path_edge x hx, List.head?_reverse]

variable (h : T.IsThreaded) (ha : a ∈ T.live) (hb : b ∈ T.live) (hab : a ≠ b)
  (hJ : J.Nodup) (hJp : ∀ p ∈ J, ¬ T.IsPoint p)

include h ha hb hJp in
/-- Cutting out a pair gives threads. -/
theorem cut (hab : a ≠ b) (hJ : J.Nodup) : (T.cut a b J).IsThreaded := by
  have hinj := h.edge_injective
  have hJ' : ∀ {p x}, p ∈ J → x ∈ T.live → p ∉ T.path x := fun hp hx hpx =>
    hJp _ hp (Or.inl ⟨_, hx, hpx⟩)
  -- the ends whose lists are lengthened, and where their points come from
  set sp : α → Prop := fun x => T.edge x = a ∨ T.edge x = b with hsp
  have hspl : ∀ {x}, x ∈ (T.cut a b J).live → ∀ {p}, p ∈ (T.cut a b J).path x → sp x →
      p ∈ J ∨ ∃ z ∈ T.live, p ∈ T.path z ∧ (z = a ∨ z = b ∨ z = T.edge a ∨ z = T.edge b) := by
    intro x hx p hp hs
    obtain ⟨hxl, -, -⟩ := live_cut.1 hx
    simp only [Threads.cut] at hp
    rcases hs with e | e
    · rw [if_pos e] at hp
      simp only [List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      exacts [Or.inr ⟨x, hxl, hp, Or.inr (Or.inr (Or.inl (by rw [← e, h.edge_edge])))⟩, Or.inl hp,
        Or.inr ⟨b, hb, hp, Or.inr (Or.inl rfl)⟩]
    · rw [if_neg (by rw [e]; exact hab.symm), if_pos e] at hp
      simp only [List.mem_append, List.mem_reverse] at hp
      rcases hp with (hp | hp) | hp
      exacts [Or.inr ⟨x, hxl, hp, Or.inr (Or.inr (Or.inr (by rw [← e, h.edge_edge])))⟩, Or.inl hp,
        Or.inr ⟨a, ha, hp, Or.inl rfl⟩]
  have hord : ∀ {x}, ¬ sp x → (T.cut a b J).path x = T.path x := fun {x} hs => by
    simp only [hsp, not_or] at hs
    simp [Threads.cut, hs.1, hs.2]
  have mixed : ∀ {x y p}, x ∈ (T.cut a b J).live → y ∈ (T.cut a b J).live → sp x → ¬ sp y →
      p ∈ (T.cut a b J).path x → p ∉ (T.cut a b J).path y := by
    intro x y p hx hy hsx hsy hpx hpy
    obtain ⟨hyl, hya, hyb⟩ := live_cut.1 hy
    rw [hord hsy] at hpy
    simp only [hsp, not_or] at hsy
    rcases hspl hx hpx hsx with hpJ | ⟨z, hz, hpz, hzc⟩
    · exact hJ' hpJ hyl hpy
    · rcases h.disjoint z hz y hyl p hpz hpy with rfl | rfl
      · rcases hzc with e | e | e | e
        exacts [hya e, hyb e, hsy.1 (by rw [e, h.edge_edge]), hsy.2 (by rw [e, h.edge_edge])]
      · rcases hzc with e | e | e | e
        exacts [hsy.1 (by rw [h.edge_edge, e]), hsy.2 (by rw [h.edge_edge, e]),
          hya (by rw [e, h.edge_edge]), hyb (by rw [e, h.edge_edge])]
  have hea : T.edge a = b ↔ T.edge b = a :=
    ⟨fun e => by rw [← e, h.edge_edge], fun e => by rw [← e, h.edge_edge]⟩
  refine ⟨detach_detach h.edge_edge a b, detach_ne h.edge_ne a b, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx y hy p hpx hpy => ?_, fun l hl => ?_,
    fun l hl x hx p hpl hpx => ?_, ?_⟩
  · obtain ⟨hxl, hxa, hxb⟩ := live_cut.1 hx
    refine live_cut.2 ?_
    show detach T.edge a b x ∈ T.live ∧ detach T.edge a b x ≠ a ∧ detach T.edge a b x ≠ b
    by_cases e1 : T.edge x = a
    · rw [detach_apply_of_eq_left h.edge_edge h.edge_ne hab e1]
      exact ⟨h.live_edge b hb, fun e => hxb (hinj (e1.trans e.symm)), h.edge_ne b⟩
    by_cases e2 : T.edge x = b
    · rw [detach_apply_of_eq_right h.edge_edge h.edge_ne hab e2]
      exact ⟨h.live_edge a ha, h.edge_ne a, fun e => hxa (hinj (e2.trans e.symm))⟩
    rw [detach_apply_of_ne_of_ne h.edge_edge hxa hxb e1 e2]
    exact ⟨h.live_edge x hxl, e1, e2⟩
  · exact (h.three_le x (live_cut.1 hx).1).trans (path_cut_prefix x).length_le
  · obtain ⟨hxl, hxa, hxb⟩ := live_cut.1 hx
    simp only [Threads.cut]
    by_cases e1 : T.edge x = a
    · have ex : T.edge (T.edge b) = b := h.edge_edge b
      simp only [detach_apply_of_eq_left h.edge_edge h.edge_ne hab e1, ex, hab.symm, e1, if_true,
        if_false, List.reverse_append, h.path_edge b hb]
      rw [← h.path_edge x hxl, e1, List.append_assoc]
    by_cases e2 : T.edge x = b
    · have ex : T.edge (T.edge a) = a := h.edge_edge a
      simp only [detach_apply_of_eq_right h.edge_edge h.edge_ne hab e2, ex, e2, hab.symm, if_true,
        if_false, List.reverse_append, List.reverse_reverse, h.path_edge a ha]
      rw [← h.path_edge x hxl, e2, List.append_assoc]
    simp only [detach_apply_of_ne_of_ne h.edge_edge hxa hxb e1 e2, h.edge_edge, hxa, hxb, e1, e2,
      if_false, h.path_edge x hxl]
  · obtain ⟨hxl, hxa, hxb⟩ := live_cut.1 hx
    simp only [Threads.cut]
    have two : ∀ {u : α}, u ∈ T.live → u ≠ x → u ≠ T.edge x → ∀ {K : List V}, K.Nodup →
        (∀ p ∈ K, ¬ T.IsPoint p) → (T.path x ++ K ++ T.path u).Nodup := by
      intro u hu hux hue K hK hKp
      refine List.nodup_append'.2 ⟨List.nodup_append'.2 ⟨h.nodup x hxl, hK, ?_⟩, h.nodup u hu, ?_⟩
      · exact fun p hp hp' => hKp p hp' (Or.inl ⟨x, hxl, hp⟩)
      · intro p hp hp'
        rcases List.mem_append.1 hp with hp | hp
        · rcases h.disjoint x hxl u hu p hp hp' with e | e
          exacts [hux e, hue e]
        · exact hKp p hp (Or.inl ⟨u, hu, hp'⟩)
    by_cases e1 : T.edge x = a
    · rw [if_pos e1]
      exact two hb hxb.symm (fun e => hab (e1.symm.trans e.symm)) hJ hJp
    by_cases e2 : T.edge x = b
    · rw [if_neg e1, if_pos e2]
      exact two ha hxa.symm (fun e => hab (e.trans e2)) (List.nodup_reverse.2 hJ)
        fun p hp => hJp p (List.mem_reverse.1 hp)
    rw [if_neg e1, if_neg e2]
    exact h.nodup x hxl
  · show y = x ∨ y = detach T.edge a b x
    by_cases hsx : sp x <;> by_cases hsy : sp y
    · rcases hsx with e | e <;> rcases hsy with e' | e'
      · exact Or.inl (hinj (e'.trans e.symm))
      · exact Or.inr (by
          rw [detach_apply_of_eq_left h.edge_edge h.edge_ne hab e, ← e', h.edge_edge])
      · exact Or.inr (by
          rw [detach_apply_of_eq_right h.edge_edge h.edge_ne hab e, ← e', h.edge_edge])
      · exact Or.inl (hinj (e'.trans e.symm))
    · exact absurd hpy (mixed hx hy hsx hsy hpx)
    · exact absurd hpx (mixed hy hx hsy hsx hpy)
    · rw [hord hsx] at hpx
      rw [hord hsy] at hpy
      obtain ⟨hxl, hxa, hxb⟩ := live_cut.1 hx
      simp only [hsp, not_or] at hsx
      refine (h.disjoint x hxl y (live_cut.1 hy).1 p hpx hpy).imp_right fun e => ?_
      rw [e, detach_apply_of_ne_of_ne h.edge_edge hxa hxb hsx.1 hsx.2]
  · simp only [Threads.cut] at hl
    split_ifs at hl with e
    · rcases List.mem_cons.1 hl with rfl | hl
      · refine ⟨(h.three_le a ha).trans (by simp), List.nodup_append'.2
          ⟨h.nodup a ha, List.nodup_reverse.2 hJ, fun p hp hp' =>
            hJp p (List.mem_reverse.1 hp') (Or.inl ⟨a, ha, hp⟩)⟩⟩
      · exact h.loop_three l hl
    · exact h.loop_three l hl
  · by_cases hs : sp x
    · simp only [Threads.cut] at hl
      obtain ⟨hxl, hxa, hxb⟩ := live_cut.1 hx
      split_ifs at hl with e
      · rcases hs with e' | e'
        · exact hxb (hinj (e'.trans (hea.1 e).symm))
        · exact hxa (hinj (e'.trans e.symm))
      · rcases hspl hx hpx hs with hp | ⟨z, hz, hpz, -⟩
        · exact hJp p hp (Or.inr ⟨l, hl, hpl⟩)
        · exact h.loop_path l hl z hz p hpl hpz
    · rw [hord hs] at hpx
      obtain ⟨hxl, hxa, hxb⟩ := live_cut.1 hx
      simp only [Threads.cut] at hl
      split_ifs at hl with e
      · rcases List.mem_cons.1 hl with rfl | hl
        · rcases List.mem_append.1 hpl with hp | hp
          · rcases h.disjoint a ha x hxl p hp hpx with e' | e'
            exacts [hxa e', hxb (e'.trans e)]
          · exact hJ' (List.mem_reverse.1 hp) hxl hpx
        · exact h.loop_path l hl x hxl p hpl hpx
      · exact h.loop_path l hl x hxl p hpl hpx
  · simp only [Threads.cut]
    split_ifs with e
    · refine List.pairwise_cons.2 ⟨fun l hl p hp hp' => ?_, h.loop_loop⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact h.loop_path l hl a ha p hp' hp
      · exact hJp p (List.mem_reverse.1 hp) (Or.inr ⟨l, hl, hp'⟩)
    · exact h.loop_loop

include h ha hb hab in
/-- The steps after a cut are the old ones and those of the new list between the first points. -/
theorem adj_cut (hA : (T.path a).head? = some A) (hB : (T.path b).head? = some B) (p q : V) :
    (T.cut a b J).Adj p q ↔ T.Adj p q ∨ Consec (A :: (J ++ [B])) p q := by
  have hinj := h.edge_injective
  have hrev : Consec (B :: (J.reverse ++ [A])) p q ↔ Consec (A :: (J ++ [B])) p q := by
    rw [← consec_reverse]
    simp
  have glue_a : ∀ {x}, x ∈ T.live → T.edge x = a →
      (Consec ((T.cut a b J).path x) p q ↔
        Consec (T.path x) p q ∨ Consec (T.path b) p q ∨ Consec (A :: (J ++ [B])) p q) := by
    intro x hx e
    simp only [Threads.cut, if_pos e]
    exact consec_glue (by rw [h.getLast_path hx, e, hA]) hB
  have glue_b : ∀ {x}, x ∈ T.live → T.edge x = b →
      (Consec ((T.cut a b J).path x) p q ↔
        Consec (T.path x) p q ∨ Consec (T.path a) p q ∨ Consec (A :: (J ++ [B])) p q) := by
    intro x hx e
    simp only [Threads.cut, if_neg (show ¬ T.edge x = a from e ▸ hab.symm), if_pos e]
    exact (consec_glue (by rw [h.getLast_path hx, e, hB]) hA).trans
      (or_congr Iff.rfl (or_congr Iff.rfl hrev))
  have hloop : T.edge a = b → (Consec ((T.path a ++ J.reverse) ++
      (T.path a ++ J.reverse).take 1) p q ↔
        Consec (T.path a) p q ∨ Consec (A :: (J ++ [B])) p q) := by
    intro e
    have ht : (T.path a ++ J.reverse).take 1 = [A] := by
      cases hp : T.path a with
      | nil => simp [hp] at hA
      | cons x l => simp [hp] at hA; simp [hA]
    rw [ht, consec_glue (by rw [h.getLast_path ha, e, hB]) (by simp : ([A] : List V).head? = some A),
      show Consec [A] p q ↔ False from Iff.rfl, false_or, hrev]
  have hea : T.edge a ≠ b → T.edge a ∈ (T.cut a b J).live := fun e =>
    live_cut.2 ⟨h.live_edge a ha, h.edge_ne a, e⟩
  constructor
  · rintro (⟨x, hx, hc⟩ | ⟨l, hl, hc⟩)
    · obtain ⟨hxl, -, -⟩ := live_cut.1 hx
      by_cases e1 : T.edge x = a
      · rcases (glue_a hxl e1).1 hc with hc | hc | hc
        exacts [Or.inl (Or.inl ⟨x, hxl, hc⟩), Or.inl (Or.inl ⟨b, hb, hc⟩), Or.inr hc]
      by_cases e2 : T.edge x = b
      · rcases (glue_b hxl e2).1 hc with hc | hc | hc
        exacts [Or.inl (Or.inl ⟨x, hxl, hc⟩), Or.inl (Or.inl ⟨a, ha, hc⟩), Or.inr hc]
      simp only [Threads.cut, if_neg e1, if_neg e2] at hc
      exact Or.inl (Or.inl ⟨x, hxl, hc⟩)
    · simp only [Threads.cut] at hl
      split_ifs at hl with e
      · rcases List.mem_cons.1 hl with rfl | hl
        · exact ((hloop e).1 hc).imp (fun hc => Or.inl ⟨a, ha, hc⟩) id
        · exact Or.inl (Or.inr ⟨l, hl, hc⟩)
      · exact Or.inl (Or.inr ⟨l, hl, hc⟩)
  · intro hc
    by_cases e : T.edge a = b
    · have newloop : Consec (T.path a) p q ∨ Consec (A :: (J ++ [B])) p q →
          (T.cut a b J).Adj p q := fun hc =>
        Or.inr ⟨_, by simp only [Threads.cut, if_pos e]; exact List.mem_cons_self,
          (hloop e).2 hc⟩
      rcases hc with (⟨x, hx, hc⟩ | ⟨l, hl, hc⟩) | hc
      · by_cases hxa : x = a
        · exact newloop (Or.inl (hxa ▸ hc))
        by_cases hxb : x = b
        · subst hxb
          rw [← e, h.path_edge a ha, consec_reverse] at hc
          exact newloop (Or.inl hc)
        refine Or.inl ⟨x, live_cut.2 ⟨hx, hxa, hxb⟩, ?_⟩
        have e1 : T.edge x ≠ a := fun e' => hxb (by rw [← e, ← e', h.edge_edge])
        have e2 : T.edge x ≠ b := fun e' => hxa (hinj (e'.trans e.symm))
        simpa [Threads.cut, e1, e2] using hc
      · exact Or.inr ⟨l, by simp [Threads.cut, e, hl], hc⟩
      · exact newloop (Or.inr hc)
    · have hx0 := hea e
      have through : Consec (T.path (T.edge a)) p q ∨ Consec (T.path b) p q ∨
          Consec (A :: (J ++ [B])) p q → (T.cut a b J).Adj p q := fun hc =>
        Or.inl ⟨_, hx0, (glue_a (h.live_edge a ha) (h.edge_edge a)).2 hc⟩
      rcases hc with (⟨x, hx, hc⟩ | ⟨l, hl, hc⟩) | hc
      · by_cases hxb : x = b
        · exact through (Or.inr (Or.inl (hxb ▸ hc)))
        by_cases hxa : x = a
        · subst hxa
          rw [← consec_reverse, ← h.path_edge x hx] at hc
          exact through (Or.inl hc)
        refine Or.inl ⟨x, live_cut.2 ⟨hx, hxa, hxb⟩, ?_⟩
        by_cases e1 : T.edge x = a
        · exact (glue_a hx e1).2 (Or.inl hc)
        by_cases e2 : T.edge x = b
        · exact (glue_b hx e2).2 (Or.inl hc)
        simpa [Threads.cut, e1, e2] using hc
      · exact Or.inr ⟨l, by simp [Threads.cut, e, hl], hc⟩
      · exact through (Or.inr (Or.inr hc))

include ha hb in
/-- The points after a cut are the old ones and the new ones. -/
theorem isPoint_cut {p : V} (hp : (T.cut a b J).IsPoint p) : T.IsPoint p ∨ p ∈ J := by
  rcases hp with ⟨x, hx, hp⟩ | ⟨l, hl, hp⟩
  · obtain ⟨hxl, -, -⟩ := live_cut.1 hx
    simp only [Threads.cut] at hp
    split_ifs at hp
    · simp only [List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      exacts [Or.inl (Or.inl ⟨x, hxl, hp⟩), Or.inr hp, Or.inl (Or.inl ⟨b, hb, hp⟩)]
    · simp only [List.mem_append, List.mem_reverse] at hp
      rcases hp with (hp | hp) | hp
      exacts [Or.inl (Or.inl ⟨x, hxl, hp⟩), Or.inr hp, Or.inl (Or.inl ⟨a, ha, hp⟩)]
    · exact Or.inl (Or.inl ⟨x, hxl, hp⟩)
  · simp only [Threads.cut] at hl
    split_ifs at hl
    · rcases List.mem_cons.1 hl with rfl | hl
      · rcases List.mem_append.1 hp with hp | hp
        exacts [Or.inl (Or.inl ⟨a, ha, hp⟩), Or.inr (List.mem_reverse.1 hp)]
      · exact Or.inl (Or.inr ⟨l, hl, hp⟩)
    · exact Or.inl (Or.inr ⟨l, hl, hp⟩)

end IsThreaded

end Threads

end Diagram
