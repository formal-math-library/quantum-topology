/-
The end with which the numbering of a rim begins.
-/
import Canon.Lemmas.Diagram.Sketches
import Canon.Lemmas.FastDecide

/-!
# Where the rim of a part begins

A rim may be read from any of its darts.  Two arcs that follow each other on the rim of a part may
lead to two crossings that are joined by an arc next to them, so that a triangle lies between them.
Unless this is so all the way round or nowhere, the rim may be read from the start of a row of such
triangles.  When a diagram is explored from this part, only one of the ways that differ by a turn
has to be followed: for the other ones the known arcs show at some moment that the numbering begins
at a wrong place.

## Main definitions

* `RefinedNotions.StartsRow`: the ends of a part are numbered from the start of a row of triangles.
* `RefinedNotions.Sketch.isTurned`: whether the known arcs of a sketch show that they are not.

## Main results

* `RefinedNotions.exists_startsRow`: a rim may be read from the start of a row of triangles.
* `RefinedNotions.Sketch.IsDrawn.isTurned_eq_false`: then no sketch shows the contrary.
-/

open Diagram

namespace RefinedNotions

/-- **The start of a closed row.**  Neighbours are in a relation or not.  Unless this is the same
all the way round, the row may be read from a place where the relation begins to hold. -/
theorem exists_isRotated_map_range {α : Type*} (r : α → α → Prop) {l : List α} {n : ℕ}
    (hl : l.length = n + 1) :
    ∃ φ : ℕ → α, l ~r (List.range (n + 1)).map φ ∧ φ (n + 1) = φ 0 ∧
      (r (φ 0) (φ 1) ∧ ¬ r (φ n) (φ 0) ∨ (∀ i, r (φ i) (φ (i + 1))) ∨
        ∀ i, ¬ r (φ i) (φ (i + 1))) := by
  set f : ℕ → α := fun i => l[i % l.length]'(Nat.mod_lt _ (by omega)) with hf
  have hf' : ∀ i k, f (i + (n + 1) * k) = f i := fun i k => by simp [hf, ← hl]
  have key : ∀ m, l ~r (List.range (n + 1)).map fun i => f (m + i) := fun m => by
    refine ⟨m, List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_⟩
    rw [List.getElem_rotate, List.getElem_map, List.getElem_range]
    simp only [hf, add_comm]
  by_cases h1 : ∀ i, r (f i) (f (i + 1))
  · exact ⟨f, by simpa using key 0, by simpa using hf' 0 1, Or.inr (Or.inl h1)⟩
  by_cases h2 : ∀ i, ¬ r (f i) (f (i + 1))
  · exact ⟨f, by simpa using key 0, by simpa using hf' 0 1, Or.inr (Or.inr h2)⟩
  push Not at h1 h2
  obtain ⟨j, hj⟩ := h1
  obtain ⟨i, hi⟩ := h2
  obtain ⟨m, hm, hm'⟩ : ∃ m, ¬ r (f m) (f (m + 1)) ∧ r (f (m + 1)) (f (m + 1 + 1)) := by
    by_contra! h
    have h3 : ∀ m ≥ j, ¬ r (f m) (f (m + 1)) := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => exact hj
      | succ m _ ih => exact h m ih
    refine h3 (i + (n + 1) * j) (by nlinarith) ?_
    rwa [add_right_comm, hf', hf']
  refine ⟨fun i => f (m + 1 + i), key _, by simpa using hf' (m + 1) 1, Or.inl ⟨hm', ?_⟩⟩
  have h3 : m + 1 + n = m + (n + 1) * 1 := by ring
  simpa only [h3, hf'] using hm

/-- A triangle lies between the arcs at two neighbouring ends `x` and `y` of a part. -/
def IsTriangle (D : PD) (x y : D.Dart) : Prop := D.nextCorner (D.nextCorner y) = D.edge x

/-- The ends `φ 0`, …, `φ n` of a part are numbered from the start of a row of triangles, or there
is a triangle between all neighbours or between none. -/
def StartsRow (D : PD) (n : ℕ) (φ : ℕ → D.Dart) : Prop :=
  IsTriangle D (φ 0) (φ 1) ∧ ¬ IsTriangle D (φ n) (φ 0) ∨
    (∀ i < n, IsTriangle D (φ i) (φ (i + 1))) ∧ IsTriangle D (φ n) (φ 0) ∨
      (∀ i < n, ¬ IsTriangle D (φ i) (φ (i + 1))) ∧ ¬ IsTriangle D (φ n) (φ 0)

variable {D : PD} {n : ℕ}

/-- **A rim may be read from the start of a row of triangles.** -/
theorem exists_startsRow {X : Set D.Crossing} {u : List D.Dart} (hu : D.IsRim X u)
    (hn : u.length = n + 1) :
    ∃ φ : ℕ → D.Dart, D.IsRim X ((List.range (n + 1)).map φ) ∧ StartsRow D n φ := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_isRotated_map_range (IsTriangle D) hn
  refine ⟨φ, hu.of_isRotated h1, ?_⟩
  rcases h3 with h3 | h3 | h3
  · exact Or.inl h3
  · exact Or.inr (Or.inl ⟨fun i _ => h3 i, h2 ▸ h3 n⟩)
  · exact Or.inr (Or.inr ⟨fun i _ => h3 i, h2 ▸ h3 n⟩)

/-- Only the first ends matter. -/
theorem StartsRow.congr {φ φ' : ℕ → D.Dart} (h : StartsRow D n φ) (hn : n ≠ 0)
    (hφ : ∀ i ≤ n, φ' i = φ i) : StartsRow D n φ' := by
  have h1 : ∀ i < n, φ' (i + 1) = φ (i + 1) := fun i hi => hφ _ hi
  have h2 : ∀ i < n, φ' i = φ i := fun i hi => hφ _ hi.le
  unfold StartsRow
  rw [hφ 0 (Nat.zero_le n), hφ 1 (Nat.one_le_iff_ne_zero.2 hn), hφ n le_rfl]
  exact h.imp_right (Or.imp (And.imp_left fun h3 i hi => by rw [h1 i hi, h2 i hi]; exact h3 i hi)
    (And.imp_left fun h3 i hi => by rw [h1 i hi, h2 i hi]; exact h3 i hi))

namespace Sketch

/-- The end to which the end `q` is joined, counted from `1`, or `0` if no arc is known there. -/
def mate (A : List (ℕ × ℕ)) (q : ℕ) : ℕ :=
  A.rec 0 fun e _ r => (Nat.beq e.1 q).rec ((Nat.beq e.2 q).rec r (Nat.succ e.1)) (Nat.succ e.2)

/-- The end of a single crossing that is `j` places further round it than the end `x`. -/
def furtherEnd (j x : ℕ) : ℕ := Nat.add (Nat.mul 16 (Nat.div x 16)) (Nat.mod (Nat.add x j) 4)

/-- From an end along a known arc, and on to the end that is `j` places further round the single
crossing there.  Both ends are counted from `1`, and `0` means that nothing is known. -/
def step (A : List (ℕ × ℕ)) (j m : ℕ) : ℕ :=
  m.rec 0 fun q _ => (Nat.ble 17 (mate A q)).rec 0 (Nat.succ (furtherEnd j (Nat.pred (mate A q))))

/-- Two steps from the end `q`. -/
def twoSteps (A : List (ℕ × ℕ)) (j q : ℕ) : ℕ := step A j (step A j (Nat.succ q))

/-- Whether the known arcs show that a triangle lies between the neighbouring ends `a` and `b` of
the first piece. -/
def isTriangle (A : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  and (Nat.ble 1 (mate A a)) (Nat.beq (twoSteps A 1 b) (mate A a))

/-- Whether the known arcs show that the end `b` is not joined to the end that two steps from `a`
lead to. -/
def isApart (A : List (ℕ × ℕ)) (j a b : ℕ) : Bool :=
  (twoSteps A j a).rec false fun c _ => and (not (Nat.beq (mate A b) (Nat.succ c)))
    (Nat.ble 1 (Nat.add (mate A b) (mate A c)))

/-- Whether the known arcs show that no triangle lies between the neighbouring ends `a` and `b` of
the first piece. -/
def isNoTriangle (A : List (ℕ × ℕ)) (a b : ℕ) : Bool := or (isApart A 1 b a) (isApart A 3 a b)

/-- Whether the known arcs show that the ends `0`, …, `n` of the first piece are not numbered from
the start of a row of triangles. -/
def isTurned (n : ℕ) (A : List (ℕ × ℕ)) : Bool :=
  and (or (isNoTriangle A 0 1) (isTriangle A n 0)) (and
    (or (isTriangle A n 0) (FastDecide.anyBelow n fun i => isTriangle A i (Nat.succ i)))
    (or (isNoTriangle A n 0) (FastDecide.anyBelow n fun i => isNoTriangle A i (Nat.succ i))))

variable {s : Sketch} {V : ℕ → Set D.Crossing} {φ : ℕ → D.Dart} {A : List (ℕ × ℕ)}
  {a b c j k q w x : ℕ}

theorem mate_cons (e : ℕ × ℕ) : mate (e :: A) q =
    if e.1 = q then e.2 + 1 else if e.2 = q then e.1 + 1 else mate A q := by
  change ((Nat.beq e.1 q).rec ((Nat.beq e.2 q).rec (mate A q) (Nat.succ e.1))
    (Nat.succ e.2) : ℕ) = _
  cases h1 : Nat.beq e.1 q with
  | true => rw [if_pos (Nat.eq_of_beq_eq_true h1)]
  | false =>
    rw [if_neg (Nat.ne_of_beq_eq_false h1)]
    cases h2 : Nat.beq e.2 q with
    | true => rw [if_pos (Nat.eq_of_beq_eq_true h2)]
    | false => rw [if_neg (Nat.ne_of_beq_eq_false h2)]

theorem mem_of_mate (h : mate A q = x + 1) : (q, x) ∈ A ∨ (x, q) ∈ A := by
  induction A with
  | nil => simp [mate] at h
  | cons e A ih =>
    rw [mate_cons] at h
    split_ifs at h with h1 h2
    · rw [← h1, ← Nat.succ.inj h]
      exact Or.inl List.mem_cons_self
    · rw [← h2, ← Nat.succ.inj h]
      exact Or.inr List.mem_cons_self
    · exact (ih h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem mate_ne_zero (h : (q, x) ∈ A ∨ (x, q) ∈ A) : mate A q ≠ 0 := by
  induction A with
  | nil => simp at h
  | cons e A ih =>
    rw [mate_cons]
    split_ifs with h1 h2
    · exact Nat.succ_ne_zero _
    · exact Nat.succ_ne_zero _
    · refine ih (h.imp (fun h => ?_) fun h => ?_) <;> refine (List.mem_cons.1 h).resolve_left ?_ <;>
        rintro rfl
      · exact h1 rfl
      · exact h2 rfl

/-- A known arc. -/
theorem IsDrawn.edge_of_mate (h : s.IsDrawn D V φ) (hm : mate s.arcs q = x + 1) :
    D.edge (φ q) = φ x := by
  rcases mem_of_mate hm with h1 | h1
  · exact h.edge_eq _ h1
  · rw [← h.edge_eq _ h1, D.edge_edge]

theorem IsDrawn.isCode_of_mate (h : s.IsDrawn D V φ) (hm : mate s.arcs q = x + 1) :
    s.IsCode x := by
  refine h.isCode x ?_
  rcases mem_of_mate hm with h1 | h1
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h1))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h1))

/-- All pieces but the first one are single crossings. -/
theorem eq_of_getElem? (hs : s.pieces = ⟨n, w, false⟩ :: List.replicate k ⟨4, 1, true⟩) {v : ℕ}
    {p : Piece} (hv : v ≠ 0) (hp : s.pieces[v]? = some p) : p = ⟨4, 1, true⟩ := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
  rw [hs, Nat.succ_eq_add_one, List.getElem?_cons_succ] at hp
  exact List.eq_of_mem_replicate (List.mem_of_getElem? hp)

/-- The ends of a single crossing. -/
theorem IsDrawn.furtherEnd_eq (h : s.IsDrawn D V φ)
    (hs : s.pieces = ⟨n, w, false⟩ :: List.replicate k ⟨4, 1, true⟩) (hx : s.IsCode x)
    (hx' : 16 ≤ x) :
    s.IsCode (furtherEnd j x) ∧ φ (furtherEnd j x) = ((φ x).1, (φ x).2 + j) := by
  obtain ⟨p, hp, hp'⟩ := hx
  obtain rfl := eq_of_getElem? hs (by omega) hp
  have h1 : furtherEnd j x = 16 * (x / 16) + (x % 16 + j) % 4 := by
    change 16 * (x / 16) + (x + j) % 4 = _
    omega
  have h2 : furtherEnd j x / 16 = x / 16 := by omega
  refine ⟨⟨_, h2 ▸ hp, by dsimp only; omega⟩, ?_⟩
  have h3 := h.turn (x / 16) _ hp rfl
  have h4 := h3 (x % 16) hp'
  rw [Nat.div_add_mod] at h4
  rw [h1, h3 _ (Nat.mod_lt _ (by decide)), h4, ZMod.natCast_mod, Nat.cast_add, add_assoc]

/-- Every end belongs to a crossing of its piece. -/
theorem IsDrawn.fst_mem_of_isCode (h : s.IsDrawn D V φ) (hP : D.IsPrime)
    (hs : s.pieces = ⟨n, w, false⟩ :: List.replicate k ⟨4, 1, true⟩)
    (hX : D.IsRim (V 0) ((List.range n).map φ)) (hn : n ≠ 0) (hq : s.IsCode q) :
    (φ q).1 ∈ V (q / 16) := by
  obtain ⟨p, hp, hp'⟩ := hq
  have hX' : ∀ i < n, (φ i).1 ∈ V 0 := fun i hi =>
    ((hX.mem_iff (φ i)).1 (List.mem_map_of_mem (by simpa using hi))).1
  have hlt := (List.getElem?_eq_some_iff.1 hp).1
  by_cases hv : q / 16 = 0
  · rw [hv, hs, List.getElem?_cons_zero, Option.some_inj] at hp
    rw [hv]
    subst hp
    exact hX' q (by dsimp only at hp'; omega)
  obtain rfl := eq_of_getElem? hs hv hp
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 (h.ncard_eq _ _ hp)
  have h0 : (φ 0).1 ∉ V (q / 16) := fun h1 =>
    hv (h.eq_of_mem _ hlt 0 (by omega) _ h1 (hX' 0 (by omega)))
  have h1 := hP.four_le_numOut (S := V (q / 16)) (hc ▸ Set.singleton_nonempty c) ⟨_, h0⟩
  obtain ⟨d, hd, hd'⟩ := (Set.ncard_pos (Set.toFinite _)).1 (Nat.lt_of_lt_of_le (by decide) h1)
  have hU : unionOf s.pieces.length V (2 ^ (q / 16)) = V (q / 16) := by
    ext a
    constructor
    · rintro ⟨v, -, hv, ha⟩
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hv
      rwa [hv]
    · exact fun ha => ⟨_, hlt, by simp, ha⟩
  obtain ⟨q', ⟨p, hp1, hp2⟩, hq', rfl, -⟩ := h.exists_code (2 ^ (q / 16)) d (hU ▸ hd) (hU ▸ hd')
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hq'
  rw [← hq'] at hp1
  obtain rfl := Option.some_inj.1 (hp1.symm.trans hp)
  have h3 := h.turn (q / 16) _ hp rfl
  have h4 := h3 (q % 16) hp'
  have h5 := h3 (q' % 16) hp2
  rw [Nat.div_add_mod] at h4
  rw [hq', Nat.div_add_mod] at h5
  rw [h4]
  rwa [h5, ← hq'] at hd

/-- Different ends have different places. -/
theorem IsDrawn.eq_of_eq (h : s.IsDrawn D V φ) (hP : D.IsPrime)
    (hs : s.pieces = ⟨n, w, false⟩ :: List.replicate k ⟨4, 1, true⟩)
    (hX : D.IsRim (V 0) ((List.range n).map φ)) (hn : n ≠ 0) (hq : s.IsCode q) (hx : s.IsCode x)
    (hqx : φ q = φ x) : q = x := by
  have h1 := h.fst_mem_of_isCode hP hs hX hn hq
  have h2 := h.fst_mem_of_isCode hP hs hX hn hx
  obtain ⟨p, hp, hp'⟩ := hq
  obtain ⟨p', hp1, hp1'⟩ := hx
  have h3 : q / 16 = x / 16 := h.eq_of_mem _ (List.getElem?_eq_some_iff.1 hp).1 _
    (List.getElem?_eq_some_iff.1 hp1).1 _ h1 (hqx ▸ h2)
  rw [← h3] at hp1
  obtain rfl := Option.some_inj.1 (hp1.symm.trans hp)
  by_cases hv : q / 16 = 0
  · rw [hv, hs, List.getElem?_cons_zero, Option.some_inj] at hp
    subst hp
    dsimp only at hp' hp1'
    exact List.inj_on_of_nodup_map hX.nodup (by simp; omega) (by simp; omega) hqx
  · obtain rfl := eq_of_getElem? hs hv hp
    have h4 := h.turn (q / 16) _ hp rfl
    have h5 := h4 (q % 16) hp'
    have h6 := h4 (x % 16) hp1'
    rw [Nat.div_add_mod] at h5
    rw [h3, Nat.div_add_mod, ← h3] at h6
    rw [h5, h6] at hqx
    have h7 := (ZMod.natCast_eq_natCast_iff _ _ _).1 (add_left_cancel (Prod.ext_iff.1 hqx).2)
    have h8 := Nat.ModEq.eq_of_lt_of_lt h7 hp' hp1'
    omega

/-- From a dart along its arc, and on to the dart that is `j` places further round the crossing
there. -/
def dartStep (D : PD) (j : ℕ) (d : D.Dart) : D.Dart := ((D.edge d).1, (D.edge d).2 + j)

theorem IsDrawn.step_eq (h : s.IsDrawn D V φ)
    (hs : s.pieces = ⟨n, w, false⟩ :: List.replicate k ⟨4, 1, true⟩)
    (hc : step s.arcs j (q + 1) = c + 1) : s.IsCode c ∧ φ c = dartStep D j (φ q) := by
  change ((Nat.ble 17 (mate s.arcs q)).rec 0
    (Nat.succ (furtherEnd j (Nat.pred (mate s.arcs q)))) : ℕ) = c + 1 at hc
  cases h1 : Nat.ble 17 (mate s.arcs q) with
  | false =>
    rw [h1] at hc
    exact absurd hc.symm (Nat.succ_ne_zero c)
  | true =>
    rw [h1] at hc
    have h2 := Nat.le_of_ble_eq_true h1
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero (n := mate s.arcs q) (by omega)
    rw [hx] at hc h2
    rw [← Nat.succ.inj hc, dartStep, h.edge_of_mate hx]
    exact h.furtherEnd_eq hs (h.isCode_of_mate hx) (Nat.le_of_succ_le_succ h2)

theorem IsDrawn.twoSteps_eq (h : s.IsDrawn D V φ)
    (hs : s.pieces = ⟨n, w, false⟩ :: List.replicate k ⟨4, 1, true⟩)
    (hc : twoSteps s.arcs j q = c + 1) :
    s.IsCode c ∧ φ c = dartStep D j (dartStep D j (φ q)) := by
  change step s.arcs j (step s.arcs j (q + 1)) = c + 1 at hc
  cases h1 : step s.arcs j (q + 1) with
  | zero =>
    rw [h1] at hc
    exact absurd hc.symm (Nat.succ_ne_zero c)
  | succ x =>
    rw [h1] at hc
    rw [← (h.step_eq hs h1).2]
    exact h.step_eq hs hc

theorem IsDrawn.ne_of_isApart (h : s.IsDrawn D V φ) (hP : D.IsPrime)
    (hs : s.pieces = ⟨n, w, false⟩ :: List.replicate k ⟨4, 1, true⟩) (hn : n ≤ 16)
    (hX : D.IsRim (V 0) ((List.range n).map φ)) (hb : b < n) (hab : isApart s.arcs j a b = true) :
    dartStep D j (dartStep D j (φ a)) ≠ D.edge (φ b) := by
  have hbc : s.IsCode b := ⟨⟨n, w, false⟩, by rw [hs, show b / 16 = 0 by omega]; rfl, by
    dsimp only; omega⟩
  cases hc : twoSteps s.arcs j a with
  | zero =>
    rw [isApart, hc] at hab
    exact absurd hab (by simp)
  | succ c =>
    rw [isApart, hc] at hab
    replace hab : (!(Nat.beq (mate s.arcs b) (c + 1)) &&
      Nat.ble 1 (mate s.arcs b + mate s.arcs c)) = true := hab
    rw [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at hab
    have h1 := Nat.ne_of_beq_eq_false hab.1
    obtain ⟨h2, h3⟩ := h.twoSteps_eq hs hc
    rw [← h3]
    intro h4
    cases h5 : mate s.arcs b with
    | succ x =>
      rw [h.edge_of_mate h5] at h4
      rw [h5, h.eq_of_eq hP hs hX (by omega) h2 (h.isCode_of_mate h5) h4] at h1
      exact h1 rfl
    | zero =>
      obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero (n := mate s.arcs c) (by omega)
      have h6 := h.eq_of_eq hP hs hX (by omega) hbc (h.isCode_of_mate hx) (by
        rw [← h.edge_of_mate hx, h4, D.edge_edge])
      exact mate_ne_zero (h6 ▸ (mem_of_mate hx).symm) h5

theorem dartStep_one (d : D.Dart) : dartStep D 1 d = D.nextCorner d := by
  rw [dartStep, Nat.cast_one]
  rfl

/-- A triangle seen from its other arc. -/
theorem isTriangle_iff (x y : D.Dart) :
    IsTriangle D x y ↔ dartStep D 3 (dartStep D 3 x) = D.edge y := by
  have h1 : ∀ i : ZMod 4, i + ((3 : ℕ) : ZMod 4) = i - 1 := by decide
  have h2 : ∀ a b : D.Dart, D.nextCorner a = D.edge b ↔ dartStep D 3 b = D.edge a := by
    intro a b
    change D.rotPerm (D.edge a) = D.edge b ↔ _
    rw [← Equiv.eq_symm_apply, eq_comm, dartStep, h1]
    rfl
  have h3 : ∀ a b : D.Dart, a = D.edge b ↔ b = D.edge a := fun a b =>
    ⟨fun h => by rw [h, D.edge_edge], fun h => by rw [h, D.edge_edge]⟩
  rw [IsTriangle, h2, h3, h2]

/-- **The numbering of the ends of the first piece.**  If it begins at the start of a row of
triangles, then the known arcs do not show the contrary. -/
theorem IsDrawn.isTurned_eq_false (h : s.IsDrawn D V φ) (hP : D.IsPrime)
    (hs : s.pieces = ⟨n + 1, w, false⟩ :: List.replicate k ⟨4, 1, true⟩) (hn : n < 16)
    (hn0 : n ≠ 0) (hX : D.IsRim (V 0) ((List.range (n + 1)).map φ)) (hφ : StartsRow D n φ) :
    isTurned n s.arcs = false := by
  have h1 : ∀ i j, isTriangle s.arcs i j = true → IsTriangle D (φ i) (φ j) := fun i j hij => by
    rw [isTriangle, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hij
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero (n := mate s.arcs i) (by omega)
    rw [IsTriangle, h.edge_of_mate hx, (h.twoSteps_eq hs (hij.2.trans hx)).2, dartStep_one,
      dartStep_one]
  have h2 : ∀ i j, i < n + 1 → j < n + 1 → isNoTriangle s.arcs i j = true →
      ¬ IsTriangle D (φ i) (φ j) := fun i j hi hj hij => by
    rw [isNoTriangle, Bool.or_eq_true] at hij
    rcases hij with hij | hij
    · rw [IsTriangle, ← dartStep_one, ← dartStep_one]
      exact h.ne_of_isApart hP hs (by omega) hX hi hij
    · rw [isTriangle_iff]
      exact h.ne_of_isApart hP hs (by omega) hX hj hij
  rw [Bool.eq_false_iff]
  intro h3
  rw [isTurned, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true,
    Bool.or_eq_true, FastDecide.anyBelow_iff, FastDecide.anyBelow_iff] at h3
  obtain ⟨h4, h5, h6⟩ := h3
  rcases hφ with ⟨h7, h8⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩
  · exact h4.elim (fun h9 => h2 _ _ (by omega) (by omega) h9 h7) fun h9 => h8 (h1 _ _ h9)
  · rcases h6 with h9 | ⟨i, hi, h9⟩
    · exact h2 _ _ (by omega) (by omega) h9 h8
    · exact h2 _ _ (by omega) (by omega) h9 (h7 i hi)
  · rcases h5 with h9 | ⟨i, hi, h9⟩
    · exact h8 (h1 _ _ h9)
    · exact h7 i hi (h1 _ _ h9)

end Sketch

end RefinedNotions
