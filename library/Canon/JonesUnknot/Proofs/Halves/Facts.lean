/-
What words of letters make of the discs of a table.
-/
import Canon.JonesUnknot.Proofs.Halves.LeastArrows

/-!
# Facts about a table of discs

A fact tells the state that a word of letters makes of the disc of a class.  New facts follow from
known ones and from relations between words, so a table can be checked line by line: each line names
the facts that it follows from.

## Main definitions

* `RefinedNotions.JonesUnknot.IsRule`: a relation between words that holds on every disc with a given
  number of arcs on its rim.
* `RefinedNotions.JonesUnknot.turnSteps`: a word on a picture of a disc.
* `RefinedNotions.JonesUnknot.DiscTable.Reaches`: a fact.

## Main results

* `RefinedNotions.JonesUnknot.IsRule.turn`: a relation may be read on a picture.
* `RefinedNotions.JonesUnknot.DiscTable.Reaches.snoc`: one letter more.
* `RefinedNotions.JonesUnknot.DiscTable.Reaches.of_equates`: what a relation tells about one letter.
* `RefinedNotions.JonesUnknot.DiscTable.Reaches.isArrow_of_equates`: what it tells about arrows.
-/

namespace RefinedNotions.JonesUnknot

open Disc

/-- One more letter can be read. -/
theorem CanReadAll.append_singleton {i : ℕ} : ∀ {w : List ℕ} {A : Disc},
    CanReadAll A.rim.length w → CanRead (w.foldl step A).rim.length i →
      CanReadAll A.rim.length (w ++ [i])
  | [], _, _, h => ⟨h, trivial⟩
  | j :: w, A, hw, h => ⟨hw.1, by
      have h1 := hw.2
      rw [← length_rim_step hw.1] at h1 ⊢
      exact CanReadAll.append_singleton h1 h⟩

/-- The number of arcs on the rim after a word. -/
theorem length_rim_foldl_step : ∀ {w : List ℕ} {A : Disc}, CanReadAll A.rim.length w →
    (w.foldl step A).rim.length = w.foldl endsAfter A.rim.length
  | [], _, _ => rfl
  | i :: w, A, h => by
    have h1 := h.2
    rw [← length_rim_step h.1] at h1
    rw [List.foldl_cons, List.foldl_cons, length_rim_foldl_step h1, length_rim_step h.1]

/-- Some arcs are left on the rim after a letter. -/
theorem CanRead.endsAfter_pos {m i : ℕ} (h : CanRead m i) : 0 < endsAfter m i := by
  unfold endsAfter
  rcases h with ⟨h, h3⟩ | ⟨h, -, rfl⟩
  · rw [if_pos h]
    omega
  · rw [if_neg (not_lt.2 h)]
    norm_num

/-- Equivalent discs stay so when the same word is read on them. -/
theorem foldl_step_equiv : ∀ (w : List ℕ) {A B : Disc}, A.IsWellFormed → B.IsWellFormed → A ≈ B →
    CanReadAll A.rim.length w → w.foldl step A ≈ w.foldl step B
  | [], _, _, _, _, h, _ => h
  | i :: w, _, _, hA, hB, h, hw => foldl_step_equiv w (hA.step i) (hB.step i)
      (step_equiv hA hB h hw.1) (by rw [length_rim_step hw.1]; exact hw.2)

/-- Relations hold for equivalent discs at the same time. -/
theorem Equates.congr {A B : Disc} {u v : List ℕ} {g s : ℕ} (h : Equates B u g v s)
    (hA : A.IsWellFormed) (hB : B.IsWellFormed) (hAB : A ≈ B) : Equates A u g v s := by
  have hl : CanReadAll A.rim.length (u ++ [g]) := by rw [hAB.1]; exact h.reads_left
  have hr : CanReadAll A.rim.length v := by rw [hAB.1]; exact h.reads_right
  have h1 := foldl_step_equiv _ hA hB hAB hl
  rw [List.foldl_append, List.foldl_append] at h1
  exact ⟨hl, hr, fun hs => Setoid.trans h1 (Setoid.trans (h.equiv hs)
    (Setoid.symm ((turn_equiv_turn_iff s).2 (foldl_step_equiv _ hA hB hAB hr)))),
    fun hs => (h.shrinks hs).congr (Setoid.symm h1)⟩

/-- A relation between words that holds on every disc with `m` arcs on its rim.  Letters may stand
for clasps. -/
def IsRule (m : ℕ) (u : List ℕ) (g : ℕ) (v : List ℕ) (s : ℕ) : Prop :=
  ∀ A : Disc, A.IsGrown 10 → A.rim.length = m → Equates A u g v s

/-- Relations between words of single crossings are rules for the clasps that they spell. -/
theorem IsRelation.isRule {m g s g' : ℕ} {u v u' : List ℕ}
    (h : IsRelation m u' g' (v.flatMap spell) s) (e : (u ++ [g]).flatMap spell = u' ++ [g'])
    (hl : CanReadAll m (u ++ [g])) (hr : CanReadAll m v) : IsRule m u g v s :=
  fun A hA hm => (h A 10 hA hm).equates e (hm ▸ hl) (hm ▸ hr)

/-- The word on a disc with `m` arcs on its rim that a word on its picture `s` stands for, and the
picture that is left when it has been read. -/
def turnSteps : ℕ → ℕ → List ℕ → List ℕ × ℕ
  | _, s, [] => ([], s)
  | m, s, i :: w =>
    let v := turnSteps (endsAfter m i) (afterStep m s i) w
    (turnedStep m s i :: v.1, v.2)

/-- The word can be read on a disc with `m` arcs on its rim, and there are from `4` to `8` arcs
before each letter. -/
def StaysInTable : ℕ → List ℕ → Prop
  | _, [] => True
  | m, i :: w => (4 ≤ m ∧ m ≤ 8 ∧ CanRead m i) ∧ StaysInTable (endsAfter m i) w

instance decidableStaysInTable : ∀ (m : ℕ) (w : List ℕ), Decidable (StaysInTable m w)
  | _, [] => .isTrue trivial
  | m, i :: w => @instDecidableAnd _ _ _ (decidableStaysInTable (endsAfter m i) w)

/-- A word that stays in the table can be read. -/
theorem StaysInTable.canReadAll : ∀ {w : List ℕ} {m : ℕ}, StaysInTable m w → CanReadAll m w
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1.2.2, h.2.canReadAll⟩

/-- **A word on a picture of a disc is a word on the disc.**  It leads to a picture of the disc that
arises. -/
theorem foldl_step_turn : ∀ (w : List ℕ) {A : Disc} {s : ℕ}, A.IsGrown 10 → s < 32 →
    StaysInTable A.rim.length w → CanReadAll A.rim.length (turnSteps A.rim.length s w).1 ∧
      w.foldl step (A.turn s) ≈
        ((turnSteps A.rim.length s w).1.foldl step A).turn (turnSteps A.rim.length s w).2
  | [], _, _, _, _, _ => ⟨trivial, Setoid.refl _⟩
  | i :: w, A, s, hA, hs, ⟨⟨h4, h8, hi⟩, hw⟩ => by
    obtain ⟨h1, h2, h3⟩ := turnedStep_spec h8 hi s
    have hr := h2.canRead (by lia)
    have hl := length_rim_step hr
    rw [h3] at hl
    have h5 : afterStep A.rim.length s i < 32 := by
      unfold afterStep turnAfter
      split_ifs
      · cases s / 2 % 2 == 1 <;> simp only [cond_true, cond_false] <;> lia
      · omega
    obtain ⟨h6, h7⟩ := foldl_step_turn w (hA.step h4 h8 hr) h5 (by rw [hl]; exact hw)
    rw [hl] at h6 h7
    refine ⟨⟨hr, by rw [h3]; exact h6⟩, Setoid.trans (foldl_step_equiv w ?_ ?_
      (turn_step hA h8 hi hs) ?_) h7⟩
    · exact (hA.isWellFormed.turn s).step i
    · exact (hA.isWellFormed.step _).turn _
    · rw [length_rim_step (by rwa [length_rim_turn]), length_rim_turn]
      exact hw.canReadAll

/-- **A relation on a picture of a disc is a relation on the disc.** -/
theorem IsRule.turn {m : ℕ} {u v u' v' : List ℕ} {g s t a b g' s' : ℕ} (h : IsRule m u g v s)
    (ht : t < 32) (hu : StaysInTable m (u ++ [g])) (hv : StaysInTable m v)
    (eu : turnSteps m t (u ++ [g]) = (u' ++ [g'], a)) (ev : turnSteps m t v = (v', b))
    (hs : if s < 32 then
      s' < 32 ∧ turnMul (v.foldl endsAfter m) s' a = turnMul (v.foldl endsAfter m) b s
      else 32 ≤ s') : IsRule m u' g' v' s' := by
  rintro A hA rfl
  obtain ⟨B, hB, h1⟩ := hA.exists_equiv_turn t
  have h2 := (h B hB (by rw [← h1.1, length_rim_turn])).congr (hA.isWellFormed.turn t)
    hB.isWellFormed h1
  obtain ⟨h3, h4⟩ := foldl_step_turn _ hA ht hu
  obtain ⟨h5, h6⟩ := foldl_step_turn _ hA ht hv
  rw [eu] at h3 h4
  rw [ev] at h5 h6
  rw [List.foldl_append, List.foldl_append] at h4
  refine ⟨h3, h5, fun hs' => ?_, fun hs' => ?_⟩ <;> split_ifs at hs with h7 <;> try lia
  · have h8 := length_rim_foldl_step h2.reads_right
    rw [h6.1, length_rim_turn, length_rim_turn] at h8
    have h9 := Setoid.trans (Setoid.symm h4) (Setoid.trans (h2.equiv h7)
      ((turn_equiv_turn_iff s).2 h6))
    rw [turn_turn, h8, ← hs.2, ← h8, ← turn_turn] at h9
    exact (turn_equiv_turn_iff a).1 h9
  · exact (shrinks_turn_iff a).1 ((h2.shrinks (not_lt.1 h7)).congr h4)

namespace DiscTable

variable (T : DiscTable) {c d g i j k s t x y z : ℕ} {u v w : List ℕ}

/-- The letters `w` make of the disc of the class `c` a disc in the state `x`. -/
def Reaches (c : ℕ) (w : List ℕ) (x : ℕ) : Prop :=
  T.root c ≠ 0 ∧ CanReadAll (ends c) w ∧ T.Leads (w.foldl step (T.disc c)) x

variable {T}

/-- The disc of a class is in the state that names it. -/
theorem reaches_nil (hc : T.root c ≠ 0) : T.Reaches c [] (32 * c) :=
  ⟨hc, trivial, fun _ h => by lia, fun _ => by
    rw [show 32 * c / 32 = c by omega, show 32 * c % 32 = 4 * 0 by lia, turn_four_mul,
      Disc.rotate, List.rotate_zero]
    exact ⟨hc, Setoid.refl _⟩⟩

/-- The letter that defines a class leads to it. -/
theorem reaches_root {level : ℕ → ℕ} (hT : T.IsRooted level) (hd : T.root d = 64 * c + i)
    (hi : i < 64) (hc : 0 < c) (hcd : c < d) : T.Reaches c [i] (32 * d) := by
  have h1 : T.root d / 64 = c ∧ T.root d % 64 = i := by lia
  have h2 := (hT d (by lia)).2
  rw [h1.1, h1.2, if_pos hcd] at h2
  have h3 := (reaches_nil (T := T) (c := d) (by lia)).2.2
  refine ⟨h2.1, ⟨h2.2.1, trivial⟩, ?_⟩
  have h4 : T.disc d = (T.disc c).step i := by
    conv_lhs => rw [disc]
    rw [dif_pos (by lia), h1.1, h1.2]
  rwa [List.foldl_nil, h4] at h3

/-- The disc that a word makes is well-formed, and has as many arcs on its rim as its class
tells. -/
theorem Reaches.isWellFormed (hT : T.IsSized) (h : T.Reaches c w x) :
    (w.foldl step (T.disc c)).IsWellFormed := by
  have key : ∀ (w : List ℕ) {A : Disc}, A.IsWellFormed → (w.foldl step A).IsWellFormed := by
    intro w
    induction w with
    | nil => exact fun h => h
    | cons i w ih => exact fun h => ih (h.step i)
  exact key w (hT.isWellFormed h.1)

/-- **One letter more** leads from state to state. -/
theorem Reaches.snoc (hT : T.IsSized) (h : T.Reaches c w x) (hx : 32 ≤ x)
    (hi : CanRead (ends (x / 32)) i)
    (hy : T.Reaches (x / 32) [turnedStep (ends (x / 32)) (x % 32) i] y) :
    T.Reaches c (w ++ [i]) (turnState y (afterStep (ends (x / 32)) (x % 32) i)) := by
  have hl := h.2.2.length_rim hT hx
  rw [← hl] at hi
  refine ⟨h.1, ?_, ?_⟩
  · have h1 := h.2.1
    rw [← (hT c h.1).1] at h1 ⊢
    exact h1.append_singleton hi
  · rw [List.foldl_append]
    exact ((leads_turn_iff hT).2 hy.2.2).congr (h.2.2.step_equiv hT (h.isWellFormed hT) hx hi)

/-- Discs that are no part of a least diagram stay so. -/
theorem Reaches.snoc_of_lt (hT : T.IsSized) (h : T.Reaches c w x) (hx : x < 32)
    (hi : CanReadAll (ends c) (w ++ [i])) : T.Reaches c (w ++ [i]) x := by
  refine ⟨h.1, hi, fun h0 h' => ?_, fun h' => absurd hx h'.not_gt⟩
  rw [List.foldl_append]
  rw [← (hT c h.1).1] at hi
  exact (h.2.2.1 h0 h').step (h.isWellFormed hT) hi.canRead

/-- What a letter makes of the class of a disc, told by what it makes of the disc. -/
theorem Reaches.exists_equiv (hT : T.IsSized) (h : T.Reaches c u x) (hx : 32 ≤ x)
    (hr : CanReadAll (T.disc c).rim.length (u ++ [g])) :
    (u.foldl step (T.disc c)).step g ≈
      ((T.disc (x / 32)).step (turnedStep (ends (x / 32)) (x % 32) g)).turn
        (afterStep (ends (x / 32)) (x % 32) g) ∧
      IsLetter (ends (x / 32)) (turnedStep (ends (x / 32)) (x % 32) g) := by
  have h1 := (h.2.2.2 hx).1
  have hg := hr.canRead
  refine ⟨h.2.2.step_equiv hT (h.isWellFormed hT) hx hg, ?_⟩
  rw [h.2.2.length_rim hT hx] at hg
  exact (turnedStep_spec (hT.ends_bounds h1).2 hg _).2.1

/-- **What a relation tells about one letter.** -/
theorem Reaches.of_equates (hT : T.IsSized) (hu : T.Reaches c u x) (hv : T.Reaches c v y)
    (hr : Equates (T.disc c) u g v s) (hx : 32 ≤ x)
    (hz : turnState z (afterStep (ends (x / 32)) (x % 32) g) =
      if s < 32 then turnState y s else 1) :
    T.Reaches (x / 32) [turnedStep (ends (x / 32)) (x % 32) g] z := by
  obtain ⟨h1, h2⟩ := hu.exists_equiv hT hx hr.reads_left
  have h3 := (hu.2.2.2 hx).1
  refine ⟨h3, ⟨h2.canRead ((by norm_num : 3 ≤ 4).trans (hT.ends_bounds h3).1), trivial⟩, ?_⟩
  refine (leads_turn_iff hT (s := afterStep (ends (x / 32)) (x % 32) g)).1 ?_
  rw [hz]
  split_ifs with hs
  · exact ((leads_turn_iff hT).2 hv.2.2).congr (Setoid.trans (Setoid.symm h1) (hr.equiv hs))
  · exact ⟨fun _ _ => (hr.shrinks (not_lt.1 hs)).congr h1, fun h' => by lia⟩

/-- **What a relation tells about arrows.** -/
theorem Reaches.isArrow_of_equates (hT : T.IsSized) (hu : T.Reaches c u x) (hv : T.Reaches c v y)
    (hr : Equates (T.disc c) u g (v ++ [k]) s) (hs : s < 32) (hx : 32 ≤ x) (hy : 32 ≤ y) :
    T.IsArrow ((T.disc (x / 32)).step (turnedStep (ends (x / 32)) (x % 32) g)) (y / 32)
      (turnedStep (ends (y / 32)) (y % 32) k) := by
  obtain ⟨h1, h2⟩ := hu.exists_equiv hT hx hr.reads_left
  obtain ⟨h3, h4⟩ := hv.exists_equiv hT hy hr.reads_right
  have h5 := hr.equiv hs
  rw [List.foldl_append] at h5
  have hg := hr.reads_left.canRead
  obtain ⟨t, ht⟩ := exists_equiv_turn_symm h1 (by
    rw [length_rim_step hg]
    exact hg.endsAfter_pos)
  have h6 := Setoid.trans ht ((turn_equiv_turn_iff t).2 h5)
  rw [turn_turn] at h6
  exact IsArrow.of_equiv ⟨(hv.2.2.2 hy).1, h4, _, h3⟩ h6

/-- Two states of the disc that a word makes tell a symmetry of the disc of its class. -/
theorem Reaches.symmetry (hT : T.IsSized) (hx : T.Reaches c w x) (hy : T.Reaches c w y)
    (h : 32 ≤ x) (ht : turnState x t = 32 * (x / 32)) : T.Reaches (x / 32) [] (turnState y t) := by
  have h1 := (leads_turn_iff hT (s := t)).2 hx.2.2
  rw [ht] at h1
  have h2 := (h1.2 (by lia)).2
  rw [show 32 * (x / 32) / 32 = x / 32 by lia, show 32 * (x / 32) % 32 = 4 * 0 by lia,
    turn_four_mul, Disc.rotate, List.rotate_zero] at h2
  exact ⟨(hx.2.2.2 h).1, trivial, ((leads_turn_iff hT).2 hy.2.2).congr (Setoid.symm h2)⟩

/-- A symmetry of a disc leads from arrow to arrow. -/
theorem Reaches.isArrow_step (hT : T.IsSized) (h : T.Reaches d [] x) (hx : 32 ≤ x)
    (hj : IsLetter (ends d) j) :
    T.IsArrow ((T.disc d).step j) (x / 32) (turnedStep (ends (x / 32)) (x % 32) j) := by
  have h1 := hj.canRead ((by norm_num : 3 ≤ 4).trans (hT.ends_bounds h.1).1)
  rw [← (hT d h.1).1] at h1
  obtain ⟨h3, h4⟩ := h.exists_equiv hT hx (g := j) ⟨h1, trivial⟩
  exact ⟨(h.2.2.2 hx).1, h4, _, h3⟩

/-- The arrow that defines the class of a disc leads to the disc. -/
theorem Reaches.isArrow_root (h : T.Reaches d w x) (hx : 32 ≤ x)
    (hr : T.root (x / 32) = 64 * c + i) (hc : c < x / 32) (hc' : T.root c ≠ 0)
    (hi : IsLetter (ends c) i) : T.IsArrow (w.foldl step (T.disc d)) c i := by
  have h1 := hi.lt
  have h2 : T.disc (x / 32) = (T.disc c).step i := by
    conv_lhs => rw [disc]
    rw [dif_pos (by lia), show T.root (x / 32) / 64 = c by lia,
      show T.root (x / 32) % 64 = i by lia]
  exact ⟨hc', hi, _, h2 ▸ (h.2.2.2 hx).2⟩

end DiscTable

end RefinedNotions.JonesUnknot
