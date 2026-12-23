import Canon.CobordismLow.DimensionOne.Proofs.Lists.Turns
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Words of components and their pieces

Every zigzag of inner slabs is the turn sequence of exactly one component without names.  Seen by
new levels a component keeps its word, mapped by the map of slabs, or it is cut after the first
turn into a straight piece and one with the other turns, or all its pieces turn less.

## Main results

* `Lists.word_spec`: the component of a word.
* `Lists.pieces_cases`: the three possibilities for the pieces of a component.
-/

namespace CobordismLow.DimensionOne.Lists

variable {α : Type*} {k k' : ℕ}

/-- The slabs strictly alternate, outer slabs allowed, up to the final outer slab. -/
def Alternates (k : ℕ) : Bool → ℕ → List ℕ → Prop
  | up, u, [] => if up then u < k + 1 else 0 < u
  | up, u, x :: t => x ≤ k + 1 ∧ (if up then u < x else x < u) ∧ Alternates k (!up) x t

/-- A zigzag from a possible slab alternates. -/
theorem Zigzag.alternates {up : Bool} {u : ℕ} {t : List ℕ} (h : Zigzag k up u t)
    (hu : if up then u ≤ k else 1 ≤ u) : Alternates k up u t := by
  induction t generalizing up u with
  | nil => cases up <;> simp [Alternates] at hu ⊢ <;> omega
  | cons x t ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    exact ⟨by omega, h₃, ih h₄ (by cases up <;> simp <;> omega)⟩

/-- Zigzags lie in the inner slabs. -/
theorem Zigzag.mem_bounds {up : Bool} {u : ℕ} {t : List ℕ} (h : Zigzag k up u t) {s : ℕ}
    (hs : s ∈ t) : 1 ≤ s ∧ s ≤ k := by
  induction t generalizing up u with
  | nil => simp at hs
  | cons x t ih =>
    obtain ⟨hx₁, hx₂, -, ht⟩ := h
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨hx₁, hx₂⟩
    · exact ih ht hs

/-- Walks through given slabs are walks. -/
theorem walk_expand {u : ℕ} {P : List ℕ} {b : ℕ} (hu : u ≤ k + 1) (hP : ∀ x ∈ P, x ≤ k + 1)
    (hb : b ≤ k + 1) : Walk u (expand k (u :: P ++ [b])) b := by
  induction P generalizing u with
  | nil => simpa [expand] using walk_straight () hu hb
  | cons x P ih =>
    exact walk_append.2 ⟨x, walk_straight () hu (hP x (by simp)),
      ih (hP x (by simp)) fun y hy => hP y (List.mem_cons_of_mem _ hy)⟩

/-- The outer slab of the end is a slab. -/
theorem finish_le (k : ℕ) (up : Bool) (t : List ℕ) : finish k up t ≤ k + 1 := by
  rcases finish_isEnd k up t with h | h <;> omega

/-- The signs of a straight walk to a higher or lower slab. -/
theorem sign_straight {u v : ℕ} {up : Bool} (hu : u ≤ k + 1) (hv : v ≤ k + 1)
    (h : if up then u < v else v < u) {p : Crossing k Unit}
    (hp : p ∈ (straight k u v).map (·, ())) : p.1.2 = up := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
  rw [sign_of_mem_straight hu hv hj]
  cases up <;> simp at h ⊢ <;> omega

/-- The turns of an alternating walk are the given slabs. -/
theorem turns_expand {up : Bool} {u : ℕ} {t : List ℕ} (hu : u ≤ k + 1)
    (h : Alternates k up u t) :
    expand k (u :: t ++ [finish k up t]) ≠ [] ∧
      startsUp (expand k (u :: t ++ [finish k up t])) = up ∧
      turns (expand k (u :: t ++ [finish k up t])) = t := by
  induction t generalizing up u with
  | nil =>
    have hb := finish_le k up []
    have hne : u ≠ finish k up [] := by cases up <;> simp [Alternates, finish] at h ⊢ <;> omega
    have hs : ∀ p ∈ (straight k u (finish k up [])).map (·, ()), p.1.2 = up := fun p hp =>
      sign_straight hu hb (by cases up <;> simp [Alternates, finish] at h ⊢ <;> omega) hp
    have hne' := straight_ne_nil hu hb hne
    simp only [List.nil_append, List.cons_append, expand, List.append_nil]
    refine ⟨by simpa using hne', ?_, turns_eq_nil hs⟩
    cases e : straight k u (finish k up []) with
    | nil => exact absurd e hne'
    | cons p l => exact hs (p, ()) (by simp [e])
  | cons x t ih =>
    obtain ⟨hx, hux, ht⟩ := h
    obtain ⟨hne, hstart, hturns⟩ := ih hx ht
    simp only [List.cons_append, expand, finish] at hne hstart hturns ⊢
    set A : List (Crossing k Unit) := (straight k u x).map (·, ()) with hA
    have hs : ∀ p ∈ A, p.1.2 = up := fun p hp => sign_straight hu hx hux hp
    have hAne : A ≠ [] := by
      simpa [hA] using straight_ne_nil hu hx (by cases up <;> simp at hux <;> omega)
    cases hR : expand k (x :: (t ++ [finish k (!up) t])) with
    | nil => exact absurd hR hne
    | cons q R =>
      rw [hR] at hstart hturns
      have hq : q.1.2 = !up := hstart
      have hlast : (A.getLast hAne).1.2 = up := hs _ (List.getLast_mem _)
      have hout : (A.getLast hAne).1.out = x :=
        (walk_straight () hu hx).out_getLast hAne
      refine ⟨by simp [hAne], ?_, ?_⟩
      · cases e : A with
        | nil => exact absurd e hAne
        | cons p l => exact hs p (by simp [e])
      · rw [← List.dropLast_append_getLast hAne, List.append_assoc, List.singleton_append,
          turns_append, List.dropLast_append_getLast hAne, turns_eq_nil hs, hlast, hq, hout,
          hturns]
        simp

/-- Crossings into inner slabs lengthen the first part of what follows them. -/
theorem split_append_inner {A l h : List (Crossing k α)} {t : List (List (Crossing k α))}
    (hA : ∀ p ∈ A, ¬IsEnd k p.1.out) (e : split l = h :: t) :
    split (A ++ l) = (A ++ h) :: t := by
  induction A with
  | nil => exact e
  | cons p A ih =>
    exact split_cons (hA p (by simp)) (ih fun q hq => hA q (List.mem_cons_of_mem _ hq))

/-- A straight walk to an outer slab is one component. -/
theorem split_straight_end {u : ℕ} {up : Bool} (hu : if up then u ≤ k else 1 ≤ u ∧ u ≤ k + 1) :
    split ((straight k u (finish k up [])).map (·, ())) =
      [(straight k u (finish k up [])).map (·, ())] := by
  cases up with
  | true =>
    simp only [finish, if_true] at hu ⊢
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
    clear hu
    induction n generalizing u with
    | zero =>
      simp [straight_cons_up (Nat.lt_succ_self u) (le_refl (u + 1)), split,
        cutAfter, IsEnd, Mark.out]
    | succ n ih =>
      rw [straight_cons_up (k := u + (n + 1)) (u := u) (by omega) le_rfl, List.map_cons]
      have := ih (u := u + 1)
      rw [show u + 1 + n = u + (n + 1) by omega] at this
      exact split_cons (by simp [IsEnd, Mark.out]) this
  | false =>
    simp only [finish, Bool.false_eq_true, if_false] at hu ⊢
    obtain ⟨hu₁, hu₂⟩ := hu
    induction u with
    | zero => omega
    | succ n ih =>
      rw [straight_cons_down (k := k) (u := n + 1) (v := 0) (by omega) hu₂, List.map_cons]
      simp only [add_tsub_cancel_right]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [split, cutAfter, IsEnd, Mark.out]
      · exact split_cons (by simp [IsEnd, Mark.out]; omega) (ih hn (by omega))

/-- A zigzag gives one component. -/
theorem split_expand {up : Bool} {u : ℕ} {t : List ℕ}
    (hu : if up then u ≤ k else 1 ≤ u ∧ u ≤ k + 1) (h : Zigzag k up u t) :
    split (expand k (u :: t ++ [finish k up t])) = [expand k (u :: t ++ [finish k up t])] := by
  induction t generalizing up u with
  | nil => simpa [expand] using split_straight_end hu
  | cons x t ih =>
    obtain ⟨hx₁, hx₂, hux, ht⟩ := h
    have ih := ih (up := !up) (u := x) (by cases up <;> simp <;> omega) ht
    simp only [List.cons_append, expand, finish] at ih ⊢
    refine split_append_inner (fun p hp => ?_) ih
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    have hle : u ≤ k + 1 := by cases up <;> simp at hu <;> omega
    have hj' := mem_straight hle (by omega : x ≤ k + 1) hj
    obtain ⟨⟨i, hi⟩, s⟩ := j
    simp only at hj'
    rcases hj' with ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ <;>
      simp only [IsEnd, Mark.out, if_true, if_false, Bool.false_eq_true, not_or] <;> omega

/-- The component of a word. -/
theorem word_spec {up : Bool} {t : List ℕ} (h : Zigzag k up (startSlab k up) t) :
    IsList (word k up t) ∧ startsUp (word k up t) = up ∧ turns (word k up t) = t := by
  have hu : if up then startSlab k up ≤ k else 1 ≤ startSlab k up ∧ startSlab k up ≤ k + 1 := by
    cases up <;> simp [startSlab]
  have ht : ∀ x ∈ t, x ≤ k + 1 := fun x hx => (h.mem_bounds hx).2.trans (Nat.le_succ k)
  have hs : startSlab k up ≤ k + 1 := by cases up <;> simp [startSlab]
  obtain ⟨-, h₁, h₂⟩ :=
    turns_expand hs (h.alternates (by cases up <;> simp [startSlab]))
  exact ⟨⟨⟨_, _, startSlab_isEnd k up, finish_isEnd k up t,
    walk_expand hs ht (finish_le k up t)⟩, split_expand hu h⟩, h₁, h₂⟩

/-- The walk through given slabs seen by new levels. -/
theorem pullSeq_expand (θ : Fin (k' + 1) →o Fin (k + 1)) {P : List ℕ}
    (hP : ∀ x ∈ P, x ≤ k + 1) : pullSeq θ (expand k P) = expand k' (P.map (slabMap θ)) := by
  induction P with
  | nil => rfl
  | cons u P ih =>
    cases P with
    | nil => rfl
    | cons v P =>
      have ih := ih fun x hx => hP x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, expand, pullSeq, List.flatMap_append] at ih ⊢
      rw [ih]
      congr 1
      rw [← flatMap_run_straight θ (hP u (by simp)) (hP v (by simp))]
      simp [runCrossing, List.flatMap_map, List.map_flatMap]

/-- The image of the end of a word. -/
theorem slabMap_finish (θ : Fin (k' + 1) →o Fin (k + 1)) (up : Bool) (t : List ℕ) :
    slabMap θ (finish k up t) = finish k' up (t.map (slabMap θ)) := by
  induction t generalizing up with
  | nil => cases up <;> simp [finish]
  | cons x t ih => exact ih _

/-- The image of the start of a word. -/
theorem slabMap_startSlab (θ : Fin (k' + 1) →o Fin (k + 1)) (up : Bool) :
    slabMap θ (startSlab k up) = startSlab k' up := by
  cases up <;> simp [startSlab]

/-- The image of a zigzag alternates, or fewer moves are left than there were turns. -/
theorem alternates_or_moves_le (θ : Fin (k' + 1) →o Fin (k + 1)) {up : Bool} {u : ℕ}
    {t : List ℕ} (h : Zigzag k up u t) (hu : if up then u ≤ k + 1 else 0 ≤ u) :
    Alternates k' up (slabMap θ u) (t.map (slabMap θ)) ∨
      moves (slabMap θ u :: t.map (slabMap θ) ++ [finish k' up (t.map (slabMap θ))]) ≤
        t.length := by
  have hmoves : ∀ P : List ℕ, ∀ x y : ℕ, moves (x :: P ++ [y]) ≤ P.length + 1 := by
    intro P
    induction P with
    | nil => intro x y; by_cases hxy : x = y <;> simp [moves, hxy]
    | cons z P ih =>
      intro x y
      have := ih z y
      simp only [List.cons_append, moves, List.length_cons] at this ⊢
      split_ifs <;> omega
  induction t generalizing up u with
  | nil =>
    have := slabMap_le θ u
    cases up with
    | true =>
      by_cases e : slabMap θ u = k' + 1
      · simp [moves, finish, e]
      · simp [Alternates, moves, finish, e]
        omega
    | false =>
      by_cases e : slabMap θ u = 0
      · simp [moves, finish, e]
      · simp [Alternates, moves, finish, e]
        omega
  | cons x t ih =>
    obtain ⟨hx₁, hx₂, hux, ht⟩ := h
    simp only [List.map_cons, List.cons_append, finish, moves, List.length_cons, Alternates]
    by_cases e : slabMap θ u = slabMap θ x
    · right
      rw [if_pos e, zero_add]
      exact (hmoves _ _ _).trans (by simp)
    · rcases ih ht (by cases up <;> simp; omega) with ha | hm
      · left
        refine ⟨slabMap_le θ x, ?_, ha⟩
        cases up <;> simp at hux ⊢
        · exact lt_of_le_of_ne (slabMap_mono θ hux.le) (Ne.symm e)
        · exact lt_of_le_of_ne (slabMap_mono θ hux.le) e
      · right
        rw [if_neg e]
        simp only [List.cons_append] at hm
        omega

/-- The word of a zigzag seen by new levels is the word of the mapped slabs. -/
theorem pullSeq_word (θ : Fin (k' + 1) →o Fin (k + 1)) {up : Bool} {t : List ℕ}
    (hz : Zigzag k up (startSlab k up) t) :
    pullSeq θ (word k up t) = word k' up (t.map (slabMap θ)) := by
  rw [word, pullSeq_expand θ]
  · simp [word, path, slabMap_startSlab, slabMap_finish]
  · intro x hx
    simp only [path, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | hx | rfl
    · cases up <;> simp [startSlab]
    · exact (hz.mem_bounds hx).2.trans (Nat.le_succ k)
    · exact finish_le k up t

/-- The word of mapped slabs is a walk. -/
theorem walk_word (θ : Fin (k' + 1) →o Fin (k + 1)) (up : Bool) (t : List ℕ) :
    Walk (startSlab k' up) (word k' up (t.map (slabMap θ)))
      (finish k' up (t.map (slabMap θ))) :=
  walk_expand (by cases up <;> simp [startSlab]) (fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact slabMap_le θ y) (finish_le k' up _)

/-- The shapes of the pieces of a component split its word seen by new levels. -/
theorem map_shape_pieces {l : List (Crossing k α)} (hl : IsList l)
    (θ : Fin (k' + 1) →o Fin (k + 1)) :
    (pieces θ l).map shape =
      split (word k' (startsUp l) ((turns l).map (slabMap θ))) := by
  obtain ⟨hz, hshape⟩ := shape_eq_word hl
  rw [← pieces_shape, hshape, pieces, pullSeq_word θ hz]

/-- The first piece of a component starts as it does. -/
theorem startsUp_head_pieces {l : List (Crossing k α)} (hl : IsList l)
    (θ : Fin (k' + 1) →o Fin (k + 1)) {c : List (Crossing k' α)} {cs : List (List (Crossing k' α))}
    (e : pieces θ l = c :: cs) : startsUp c = startsUp l := by
  have hc : IsList c := isList_of_mem_pieces hl (e ▸ List.mem_cons_self ..)
  cases hcc : c with
  | nil => exact absurd hcc hc.ne_nil
  | cons p c' =>
    obtain ⟨hz, hshape⟩ := shape_eq_word hl
    have hw : Walk (startSlab k' (startsUp l)) (pullSeq θ (shape l))
        (finish k' (startsUp l) ((turns l).map (slabMap θ))) := by
      rw [hshape, pullSeq_word θ hz]
      exact walk_word θ _ _
    have hflat : (pieces θ (shape l)).flatten = pullSeq θ (shape l) := flatten_cutAfter _ _
    rw [← hflat, pieces_shape, e, hcc] at hw
    have hinn : p.1.inn = startSlab k' (startsUp l) := hw.1
    change p.1.2 = startsUp l
    cases hup : startsUp l
    · rw [hup] at hinn
      exact sign_of_inn_top hinn
    · rw [hup] at hinn
      exact sign_of_inn_zero hinn

/-- When the word of two components, the first straight up and the second starting down, has
given turns, the first turn is at the top and the others are those of the second. -/
theorem turns_cut {c c' : List (Crossing k α)} (hcl : IsList c) (hcl' : IsList c')
    (hup : startsUp c = true) (hc : turns c = []) (hc' : startsUp c' = false) {s : List ℕ}
    (h : turns (shape c ++ shape c') = s) : s = (k + 1) :: turns c' := by
  obtain ⟨-, hcw⟩ := shape_eq_word hcl
  rw [hup, hc] at hcw
  have hne₁ : shape c ≠ [] := by simpa [shape] using hcl.ne_nil
  cases e : shape c' with
  | nil => simp [shape] at e; exact absurd e hcl'.ne_nil
  | cons q R =>
    rw [e, ← List.dropLast_append_getLast hne₁, List.append_assoc, List.singleton_append,
      turns_append, List.dropLast_append_getLast hne₁, turns_shape, hc, ← e, turns_shape] at h
    have hlast : ((shape c).getLast hne₁).1.out = k + 1 := by
      have hwc : Walk (k := k) (α := Unit) 0 (shape c) (k + 1) := by
        rw [hcw]
        exact walk_expand (by simp) (by simp) (le_refl _)
      exact hwc.out_getLast hne₁
    have hsign : ((shape c).getLast hne₁).1.2 ≠ q.1.2 := by
      have hq : q.1.2 = false := by
        have := congrArg startsUp e
        rw [startsUp_shape, hc'] at this
        exact this.symm
      rw [hq, sign_of_out_top hlast]
      simp
    rw [if_neg hsign, hlast] at h
    simpa using h.symm

/-- The three possibilities for the pieces of a component: the word is kept; the first turn
becomes a cut at the top and the other turns are kept; or every piece turns less, and less by two
if it starts downwards and the component upwards. -/
theorem pieces_cases {l : List (Crossing k α)} (hl : IsList l)
    (θ : Fin (k' + 1) →o Fin (k + 1)) :
    (Zigzag k' (startsUp l) (startSlab k' (startsUp l)) ((turns l).map (slabMap θ)) ∧
        ∃ c, pieces θ l = [c] ∧ startsUp c = startsUp l ∧
          turns c = (turns l).map (slabMap θ)) ∨
      (startsUp l = true ∧ ∃ x r, turns l = x :: r ∧ slabMap θ x = k' + 1 ∧
        Zigzag k' false (k' + 1) (r.map (slabMap θ)) ∧
        ∃ c c', pieces θ l = [c, c'] ∧ startsUp c = true ∧ turns c = [] ∧
          startsUp c' = false ∧ turns c' = r.map (slabMap θ)) ∨
      ∀ c ∈ pieces θ l, (turns c).length < (turns l).length ∧
        (startsUp l = true → startsUp c = false → (turns c).length + 1 < (turns l).length) := by
  obtain ⟨hz, hshape⟩ := shape_eq_word hl
  set up := startsUp l
  set t := turns l
  set t' := t.map (slabMap θ) with ht'
  have hsplit : (pieces θ l).map shape = split (word k' up t') := map_shape_pieces hl θ
  have hturns : ∀ c ∈ pieces θ l, shape c ∈ split (word k' up t') := fun c hc =>
    hsplit ▸ List.mem_map_of_mem hc
  have hsum : word k' up t' ≠ [] → ((pieces θ l).map fun c => (turns c).length + 1).sum =
      (turns (word k' up t')).length + 1 := fun hne => by
    have hh := sum_turns_split (walk_word θ up t) hne
    rw [← hsplit, List.map_map] at hh
    simpa [Function.comp_def, turns_shape] using hh
  have hfirst : ∀ c cs, pieces θ l = c :: cs → startsUp c = up := fun c cs e =>
    startsUp_head_pieces hl θ e
  rcases alternates_or_moves_le θ hz
      (by cases up <;> simp [startSlab]) with halt | hflat
  · rw [slabMap_startSlab] at halt
    obtain ⟨hne, -, hturn⟩ := turns_expand (by cases up <;> simp [startSlab]) halt
    have htot := hsum hne
    rw [show (turns (word k' up t')) = t' from hturn] at htot
    have hlen : t'.length = t.length := List.length_map _
    rcases hp : pieces θ l with - | ⟨c, _ | ⟨c', cs⟩⟩
    · simp [hp] at htot
    · left
      have hs : shape c = word k' up t' := by
        have := congrArg List.flatten hsplit
        rw [hp, split, flatten_cutAfter] at this
        simpa using this
      have hc : turns c = t' := by rw [← turns_shape, hs]; exact hturn
      have hcl : IsList c := isList_of_mem_pieces hl (by rw [hp]; exact List.mem_singleton_self _)
      have hcz := (shape_eq_word hcl).1
      have hcs := hfirst c [] hp
      rw [hcs, hc] at hcz
      exact ⟨hcz, c, rfl, hcs, hc⟩
    · rw [hp] at htot
      simp only [List.map_cons, List.sum_cons, hlen] at htot
      by_cases hout : up = true ∧ cs = [] ∧ startsUp c' = false ∧ (turns c).length = 0
      · obtain ⟨hup, rfl, hc', hc0⟩ := hout
        right; left
        have hc : turns c = [] := List.length_eq_zero_iff.1 hc0
        have hs : shape c ++ shape c' = word k' up t' := by
          have := congrArg List.flatten hsplit
          rw [hp, split, flatten_cutAfter] at this
          simpa using this
        have hcl' : IsList c' := isList_of_mem_pieces hl (by rw [hp]; simp)
        have hcu := (hfirst c _ hp).trans hup
        have ht₁ : t' = (k' + 1) :: turns c' :=
          turns_cut (isList_of_mem_pieces hl (by rw [hp]; simp)) hcl' hcu hc hc'
            ((congrArg turns hs).trans hturn)
        have hcz' := (shape_eq_word hcl').1
        rw [hc'] at hcz'
        obtain ⟨x, r, hxr, hx, hr⟩ := List.map_eq_cons_iff.1 (ht'.symm.trans ht₁)
        rw [← hr] at hcz'
        exact ⟨hup, x, r, hxr, hx, hcz', c, c', rfl, hcu, hc, hc', hr.symm⟩
      · right; right
        intro d hd
        have hrest : ∀ d ∈ cs, (turns d).length + 1 ≤
            (cs.map fun c => (turns c).length + 1).sum := fun d hd =>
          List.le_sum_of_mem (List.mem_map_of_mem hd)
        rcases List.mem_cons.1 hd with rfl | hd
        · refine ⟨by omega, fun hup hdn => ?_⟩
          rw [hfirst d _ hp, hup] at hdn
          simp at hdn
        rcases List.mem_cons.1 hd with rfl | hd
        · refine ⟨by omega, fun hup hdn => ?_⟩
          by_contra hlt
          refine hout ⟨hup, ?_, hdn, by omega⟩
          cases cs with
          | nil => rfl
          | cons e cs => simp at htot; omega
        · have := hrest d hd
          refine ⟨by omega, fun _ _ => by omega⟩
  · rw [slabMap_startSlab] at hflat
    right; right
    intro d hd
    have hne : word k' up t' ≠ [] := by
      intro e
      have := hturns d hd
      rw [e] at this
      simp [split, cutAfter] at this
    have htot := hsum hne
    rcases length_turns_expand (k := k') (P := path k' up t') (fun x hx => by
        simp only [path, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | hx | rfl
        · cases up <;> simp [startSlab]
        · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
          exact slabMap_le θ y
        · exact finish_le k' up t') with e | hb
    · exact absurd e hne
    have hb' : (turns (word k' up t')).length + 1 ≤ t.length := hb.trans hflat
    have hd' := List.le_sum_of_mem (List.mem_map_of_mem (f := fun c => (turns c).length + 1) hd)
    refine ⟨by omega, fun hup hdn => ?_⟩
    cases hp : pieces θ l with
    | nil => simp [hp] at hd
    | cons c cs =>
      rw [hp] at hd htot
      simp only [List.map_cons, List.sum_cons] at htot
      rcases List.mem_cons.1 hd with rfl | hd
      · rw [hfirst d _ hp, hup] at hdn
        simp at hdn
      · have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun c => (turns c).length + 1) hd)
        omega

end CobordismLow.DimensionOne.Lists
