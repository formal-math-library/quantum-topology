/-
Discs arise from the first class and the first letter that make them.
-/
import Canon.JonesUnknot.Proofs.Halves.Table

/-!
# The least arrow to a disc

In a table of discs an arrow leads from a class and a letter to the disc that arises.  Usually many
arrows lead to the same disc, and the table needs only the first one.  Most of the others can be
recognised without calculating the disc: if the last two crossings are added in the other order, an
earlier arrow is used.

## Main definitions

* `RefinedNotions.JonesUnknot.DiscTable.IsArrow`: an arrow that leads to a disc.
* `RefinedNotions.JonesUnknot.DiscTable.IsMasked`: arrows that can be left out.

## Main results

* `RefinedNotions.JonesUnknot.DiscTable.IsMasked.exists_disc`: every disc has a class if all arrows
  that are not left out define classes; discs with one crossing more arise from such arrows.
-/

namespace RefinedNotions.JonesUnknot

open Disc

/-- There are never more arcs on the rim than `m` allows for the number of crossings, while the word
is read on a disc with `n` crossings and `a` arcs on the rim. -/
def StaysBelow (m : ℕ → ℕ) : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | n, a, i :: w => endsAfter a i ≤ m (n + if i < 48 then 1 else 2) ∧
      StaysBelow m (n + if i < 48 then 1 else 2) (endsAfter a i) w

namespace DiscTable

variable (T : DiscTable) (rank : ℕ → ℕ) {A B : Disc}

/-- The letters `u` lead from the class `e` to the class `d`, and each of them defines a class. -/
def IsRootPath : ℕ → List ℕ → ℕ → Prop
  | e, [], d => e = d
  | e, i :: u, d => ∃ e', e < e' ∧ i < 64 ∧ T.root e' = 64 * e + i ∧ IsRootPath e' u d

/-- The letter `j` makes of the class `c` the disc `A`, up to its picture. -/
def IsArrow (A : Disc) (c j : ℕ) : Prop :=
  T.root c ≠ 0 ∧ IsLetter (ends c) j ∧ ∃ s, A ≈ ((T.disc c).step j).turn s

/-- The place of an arrow among all arrows that add a single crossing, or among all clasps. -/
def key (c j : ℕ) : ℕ := 64 * c + rank j

/-- The relation `S` holds only for arrows that can be left out, when discs with `n` crossings have
at most `m n` arcs on the rim.  The relation `S₁` holds only for arrows whose disc arises from a
smaller class, too.  Arrows that add a single crossing come before clasps. -/
structure IsMasked (S₁ S : ℕ → ℕ → Prop) (m : ℕ → ℕ) : Prop where
  /-- The letters for single crossings have less than `64` places in their order. -/
  rank_lt : ∀ j < 48, rank j < 64
  /-- Classes with equally many crossings that arise by a single crossing are numbered like the
  arrows that define them. -/
  lt_of_key_lt : ∀ c c', T.root c ≠ 0 → T.root c' ≠ 0 → T.root c / 64 < c → T.root c' / 64 < c' →
    T.root c % 64 < 48 → T.root c' % 64 < 48 → (T.disc c).size = (T.disc c').size →
      key rank (T.root c / 64) (T.root c % 64) < key rank (T.root c' / 64) (T.root c' % 64) → c < c'
  /-- The arrows in `S₁` that add a single crossing make no part of a least diagram, or they lead to
  a disc that arises from a smaller class, or from an earlier arrow at the beginning of the
  word. -/
  strong : ∀ d, ∀ j < 48, T.root d ≠ 0 → IsLetter (ends d) j → S₁ d j →
    ((T.disc d).step j).Shrinks ∨ (∃ c < d, ∃ k < 48, T.IsArrow ((T.disc d).step j) c k) ∨
      ∃ (e i : ℕ) (u : List ℕ) (j' : ℕ) (v : List ℕ) (k s : ℕ), T.root e ≠ 0 ∧
        T.IsRootPath e (i :: u) d ∧ Equates (T.disc e) (i :: u) j (j' :: v ++ [k]) s ∧ s < 32 ∧
          v.length ≤ u.length ∧ StaysBelow m (T.disc e).size (ends e) (j' :: v) ∧
            (∀ x ∈ i :: u ++ j' :: v ++ [k], x < 48) ∧ IsLetter (ends e) j' ∧
              (S₁ e j' ∨ ∃ k' < 48, rank k' < rank i ∧ T.IsArrow ((T.disc e).step j') e k')
  /-- The other arrows in `S` that add a single crossing lead to a disc that arises from the same
  class by an earlier letter. -/
  weak : ∀ d, ∀ j < 48, T.root d ≠ 0 → IsLetter (ends d) j → S d j →
    S₁ d j ∨ ∃ k < 48, rank k < rank j ∧ T.IsArrow ((T.disc d).step j) d k
  /-- The clasps in `S` make no part of a least diagram, or they lead to a disc that arises from an
  earlier arrow, or by a word that ends with a single crossing. -/
  clasp : ∀ d j, 48 ≤ j → T.root d ≠ 0 → IsLetter (ends d) j → S d j →
    ((T.disc d).step j).Shrinks ∨
      (∃ c k, (k < 48 ∨ key rank c k < key rank d j) ∧ T.IsArrow ((T.disc d).step j) c k) ∨
        ∃ (e : ℕ) (u v : List ℕ) (k s : ℕ), T.root e ≠ 0 ∧ T.IsRootPath e u d ∧
          Equates (T.disc e) u j (v ++ [k]) s ∧ s < 32 ∧ k < 48 ∧
            StaysBelow m (T.disc e).size (ends e) v

variable {T} {rank : ℕ → ℕ} {c d e f i j n N : ℕ} {m : ℕ → ℕ}

/-- If a picture of a disc is part of a least diagram, so is the disc. -/
theorem not_shrinks_of_equiv_turn {s : ℕ} (h : A ≈ B.turn s) (hA : ¬ A.Shrinks) : ¬ B.Shrinks :=
  fun hB => hA (((shrinks_turn_iff s).2 hB).congr (Setoid.symm h))

/-- What leads to a disc leads to its pictures. -/
theorem IsArrow.of_equiv {s : ℕ} (h : T.IsArrow B c j) (hA : A ≈ B.turn s) : T.IsArrow A c j := by
  obtain ⟨hc, hj, t, ht⟩ := h
  refine ⟨hc, hj, turnMul ((T.disc c).step j).rim.length t s, ?_⟩
  rw [← turn_turn]
  exact Setoid.trans hA ((turn_equiv_turn_iff s).2 ht)

/-- A letter on a picture of the disc of a class is an arrow. -/
theorem exists_isArrow_step (hT : T.IsSized) (hf : T.root f ≠ 0) {s : ℕ}
    (h : A ≈ (T.disc f).turn s) (hA : A.IsWellFormed) (hi : CanRead A.rim.length i) :
    ∃ j, (j < 48 ↔ i < 48) ∧ T.IsArrow (A.step i) f j := by
  obtain ⟨hl, -, hg⟩ := hT f hf
  have hb := hT.ends_bounds hf
  have h0 : (T.disc f).turn s = (T.disc f).turn (turnMul (ends f) s 0) := by
    rw [← hl, ← turn_turn, show (0 : ℕ) = 4 * 0 from rfl, turn_four_mul, Disc.rotate,
      List.rotate_zero]
  have hm : A.rim.length = ends f := by rw [h.1, length_rim_turn, hl]
  have h2 := turn_step hg (by lia) (i := i) (by rw [hl, ← hm]; exact hi)
    (turnMul_lt (m := ends f) (by lia) hb.2 s 0)
  rw [hl] at h2
  rw [hm] at hi
  obtain ⟨h4, h3, -⟩ := turnedStep_spec hb.2 hi (turnMul (ends f) s 0)
  exact ⟨_, h4, hf, h3, _, Setoid.trans (Disc.step_equiv hA (hg.isWellFormed.turn _) h (hm ▸ hi))
    (h0 ▸ h2)⟩

/-- A disc that is part of a least diagram is so before the last letters are read. -/
theorem not_shrinks_of_foldl : ∀ {w : List ℕ} {A : Disc}, ¬ (w.foldl step A).Shrinks →
    A.IsWellFormed → CanReadAll A.rim.length w → ¬ A.Shrinks
  | [], _, h, _, _ => h
  | i :: w, A, h, hA, hw => fun hA' => not_shrinks_of_foldl (w := w) (A := A.step i) h (hA.step _)
      (by rw [length_rim_step hw.1]; exact hw.2) (hA'.step hA hw.1)

/-- Classes have smaller numbers than those that they lead to. -/
theorem IsRootPath.le : ∀ {u : List ℕ} {e : ℕ}, T.IsRootPath e u d → e ≤ d
  | [], _, h => le_of_eq h
  | _ :: u, _, ⟨_, h1, _, _, h⟩ => h1.le.trans (IsRootPath.le (u := u) h)

/-- The disc at the end of a path of classes. -/
theorem IsRootPath.disc_eq : ∀ {u : List ℕ} {e : ℕ}, T.IsRootPath e u d →
    T.disc d = u.foldl step (T.disc e)
  | [], _, h => by rw [← show _ = d from h]; rfl
  | i :: u, e, ⟨e', h1, h2, h3, h⟩ => by
    have h4 : T.disc e' = (T.disc e).step i := by
      conv_lhs => rw [disc]
      rw [dif_pos (by lia), h3, show (64 * e + i) / 64 = e by omega,
        show (64 * e + i) % 64 = i by lia]
    rw [IsRootPath.disc_eq (u := u) h, h4]
    rfl

variable (T rank) in
/-- The disc has a class, and if arrows that add a single crossing lead to it, the class is defined
by the first of them. -/
def HasLeast (A : Disc) : Prop :=
  ∃ f, T.root f ≠ 0 ∧ T.root f / 64 < f ∧ (∃ s, A ≈ (T.disc f).turn s) ∧
    ∀ c, ∀ j < 48, T.IsArrow A c j →
      T.root f % 64 < 48 ∧ key rank (T.root f / 64) (T.root f % 64) ≤ key rank c j

/-- A word adds crossings. -/
theorem size_lt_foldl (v : List ℕ) (k : ℕ) (A : Disc) :
    A.size < ((v ++ [k]).foldl step A).size := by
  induction v generalizing A with
  | nil => rw [List.nil_append, List.foldl_cons, List.foldl_nil, size_step]; split_ifs <;> lia
  | cons i v ih =>
    refine lt_of_le_of_lt ?_ (ih (A.step i))
    rw [size_step]
    exact Nat.le_add_right _ _

/-- An arrow leads to the disc that it makes. -/
theorem isArrow_step (hc : T.root c ≠ 0) (hj : IsLetter (ends c) j) :
    T.IsArrow ((T.disc c).step j) c j :=
  ⟨hc, hj, 4 * 0, by
    rw [turn_four_mul, Disc.rotate, List.rotate_zero]⟩

variable {S₁ S : ℕ → ℕ → Prop}

/-- A word that begins with a smaller class ends with a smaller class. -/
theorem IsMasked.exists_lt_of_path (hS : T.IsMasked rank S₁ S m) (hT : T.IsSized)
    (hP : ∀ A : Disc, A.size < N → A.rim.length ≤ m A.size → ¬ A.Shrinks →
      (∃ c j, T.IsArrow A c j) → T.HasLeast rank A) {k : ℕ} :
    ∀ (v u : List ℕ) {X : Disc} {e f s : ℕ}, T.IsRootPath e u d →
      v.length ≤ u.length → (∀ x ∈ u ++ v ++ [k], x < 48) → X.size = (T.disc e).size → f < e →
      T.root f ≠ 0 → X ≈ (T.disc f).turn s → X.IsWellFormed → CanReadAll X.rim.length (v ++ [k]) →
      StaysBelow m X.size X.rim.length v → ((v ++ [k]).foldl step X).size ≤ N →
      ¬ ((v ++ [k]).foldl step X).Shrinks →
      ∃ c < d, ∃ k' < 48, T.IsArrow ((v ++ [k]).foldl step X) c k'
  | [], u, X, e, f, s, hu, _, hx, _, hfe, hf, hX, hXw, hr, _, _, _ => by
    obtain ⟨k', h1, h2⟩ := exists_isArrow_step hT hf hX hXw hr.1
    exact ⟨f, hfe.trans_le hu.le, k', h1.2 (hx k (by simp)), h2⟩
  | a :: v, [], _, _, _, _, _, hl, _, _, _, _, _, _, _, _, _, _ => absurd hl (by simp)
  | a :: v, b :: u, X, e, f, s, ⟨e', h1, h2, h3, hu⟩, hl, hx, hXe, hfe, hf, hX, hXw, hr, hm, hN,
      hX' => by
    have hlen := length_rim_step hr.1
    have hsize := size_step X a
    have hr' : CanReadAll (X.step a).rim.length (v ++ [k]) := hlen ▸ hr.2
    rw [StaysBelow, ← hlen, ← hsize] at hm
    have hw := not_shrinks_of_foldl (w := v ++ [k]) hX' (hXw.step a) hr'
    have ha : a < 48 := hx a (by simp)
    have hb : b < 48 := hx b (by simp)
    obtain ⟨a', haa', ha'⟩ := exists_isArrow_step hT hf hX hXw hr.1
    obtain ⟨f', hf', hf'', ⟨t, ht⟩, hle⟩ :=
      hP _ ((size_lt_foldl v k _).trans_le hN) hm.1 hw ⟨f, a', ha'⟩
    obtain ⟨h48, hkey⟩ := hle f a' (haa'.2 ha) ha'
    have he' : T.disc e' = (T.disc e).step b := IsRootPath.disc_eq (u := [b]) ⟨e', h1, h2, h3, rfl⟩
    have hXe' : (X.step a).size = (T.disc e').size := by
      rw [he', hsize, size_step, hXe, if_pos ha, if_pos hb]
    have hf'e : f' < e' := by
      refine hS.lt_of_key_lt f' e' hf' (by lia) hf'' (by lia) h48 (by lia)
        ((size_eq_of_equiv_turn ht hw).symm.trans hXe') (hkey.trans_lt ?_)
      have := hS.rank_lt a' (haa'.2 ha)
      rw [h3, show (64 * e + b) / 64 = e by lia]
      unfold key
      lia
    exact hS.exists_lt_of_path hT hP v u hu (by simpa using hl)
      (fun x hx' => hx x (by simp at hx' ⊢; tauto)) hXe' hf'e hf' ht (hXw.step a) hr' hm.2 hN hX'

/-- The arrows in `S₁` lead to discs that arise from a smaller class. -/
theorem IsMasked.exists_lt (hS : T.IsMasked rank S₁ S m) (hT : T.IsSized)
    (hP : ∀ A : Disc, A.size < N → A.rim.length ≤ m A.size → ¬ A.Shrinks →
      (∃ c j, T.IsArrow A c j) → T.HasLeast rank A)
    (hd : T.root d ≠ 0) (hj : IsLetter (ends d) j) (hj48 : j < 48) (h : S₁ d j)
    (hN : ((T.disc d).step j).size ≤ N) (hA : ¬ ((T.disc d).step j).Shrinks) :
    ∃ c < d, ∃ k < 48, T.IsArrow ((T.disc d).step j) c k := by
  induction d using Nat.strong_induction_on generalizing j with
  | _ d ih =>
    rcases hS.strong d j hj48 hd hj h with h1 | h1 |
      ⟨e, i, u, j', v, k, s, he, hu, hr, hs, hl, hm, hx, hj', h1⟩
    · exact absurd h1 hA
    · exact h1
    have hW := hr.equiv hs
    rw [← hu.disc_eq] at hW
    obtain ⟨e', h2, h3, h4, hu⟩ := hu
    obtain ⟨hlen, he4, -⟩ := hT e he
    have hrr := hr.reads_right
    rw [hlen] at hrr
    have hW' := not_shrinks_of_equiv_turn hW hA
    have hX := length_rim_step (A := T.disc e) (hlen ▸ hrr.1)
    have hsize := size_step (T.disc e) j'
    have hXw := (hT.isWellFormed he).step j'
    rw [hlen] at hX
    rw [StaysBelow, ← hX, ← hsize] at hm
    have hr' : CanReadAll ((T.disc e).step j').rim.length (v ++ [k]) := hX ▸ hrr.2
    rw [size_eq_of_equiv_turn hW hA] at hN
    have hX' := not_shrinks_of_foldl (w := v ++ [k]) hW' hXw hr'
    have hi48 : i < 48 := hx i (by simp)
    have hj48' : j' < 48 := hx j' (by simp)
    obtain ⟨f, hf, hf', ⟨t, ht⟩, hle⟩ := hP _ ((size_lt_foldl v k _).trans_le hN) hm.1 hX'
      ⟨e, j', isArrow_step he hj'⟩
    have he' : T.disc e' = (T.disc e).step i := IsRootPath.disc_eq (u := [i]) ⟨e', h2, h3, h4, rfl⟩
    have hXe : ((T.disc e).step j').size = (T.disc e').size := by
      rw [he', hsize, size_step, if_pos hi48, if_pos hj48']
    have hfe : f < e' := by
      refine hS.lt_of_key_lt f e' hf (by lia) hf' (by lia)
        (hle e j' hj48' (isArrow_step he hj')).1 (by lia)
        ((size_eq_of_equiv_turn ht hX').symm.trans hXe) ?_
      rw [h4, show (64 * e + i) / 64 = e by lia, show (64 * e + i) % 64 = i by lia]
      rcases h1 with h1 | ⟨k', h6, h7, h8⟩
      · obtain ⟨c, hc, k', hk, hk'⟩ := ih e (h2.trans_le hu.le) he hj' hj48' h1
          ((size_lt_foldl v k _).le.trans hN) hX'
        refine (hle c k' hk hk').2.trans_lt ?_
        have := hS.rank_lt k' hk
        unfold key
        lia
      · refine (hle e k' h6 h8).2.trans_lt ?_
        unfold key
        lia
    obtain ⟨c, hc, k', hk, hk'⟩ := hS.exists_lt_of_path hT hP v u hu hl
      (fun x hx' => hx x (by simp at hx' ⊢; tauto)) hXe hfe hf ht hXw hr' hm.2 hN hW'
    exact ⟨c, hc, k', hk, hk'.of_equiv hW⟩

/-- The discs that words make of the disc of a class have classes. -/
theorem exists_class_of_path (hT : T.IsSized)
    (hP : ∀ A : Disc, A.size < N → A.rim.length ≤ m A.size → ¬ A.Shrinks →
      (∃ c j, T.IsArrow A c j) → T.HasLeast rank A) {k : ℕ} :
    ∀ (v : List ℕ) {X : Disc} {f s : ℕ}, T.root f ≠ 0 → X ≈ (T.disc f).turn s → X.IsWellFormed →
      CanReadAll X.rim.length (v ++ [k]) → StaysBelow m X.size X.rim.length v →
      ((v ++ [k]).foldl step X).size ≤ N → ¬ ((v ++ [k]).foldl step X).Shrinks →
      ∃ f' k', (k' < 48 ↔ k < 48) ∧ T.IsArrow ((v ++ [k]).foldl step X) f' k'
  | [], _, f, _, hf, hX, hXw, hr, _, _, _ => ⟨f, exists_isArrow_step hT hf hX hXw hr.1⟩
  | a :: v, X, f, s, hf, hX, hXw, hr, hm, hN, hX' => by
    have hlen := length_rim_step hr.1
    have hr' : CanReadAll (X.step a).rim.length (v ++ [k]) := hlen ▸ hr.2
    rw [StaysBelow, ← hlen, ← size_step] at hm
    obtain ⟨a', -, ha'⟩ := exists_isArrow_step hT hf hX hXw hr.1
    obtain ⟨f', hf', -, ⟨t, ht⟩, -⟩ := hP _ ((size_lt_foldl v k _).trans_le hN) hm.1
      (not_shrinks_of_foldl (w := v ++ [k]) hX' (hXw.step a) hr') ⟨f, a', ha'⟩
    exact exists_class_of_path hT hP v hf' ht (hXw.step a) hr' hm.2 hN hX'

/-- The first arrow that leads to a disc is not left out. -/
theorem IsMasked.exists_first (hS : T.IsMasked rank S₁ S m) (hT : T.IsSized)
    (hP : ∀ A : Disc, A.size < N → A.rim.length ≤ m A.size → ¬ A.Shrinks →
      (∃ c j, T.IsArrow A c j) → T.HasLeast rank A)
    (hA : ¬ A.Shrinks) (hN : A.size ≤ N) (h : ∃ c j, T.IsArrow A c j) :
    ∃ c j, T.IsArrow A c j ∧ ¬ S c j ∧
      ∀ c', ∀ j' < 48, T.IsArrow A c' j' → j < 48 ∧ key rank c j ≤ key rank c' j' := by
  classical
  by_cases h48 : ∃ κ c, ∃ j < 48, T.IsArrow A c j ∧ key rank c j = κ
  · obtain ⟨c, j, hj48, ⟨hc, hj, s, hs⟩, h2⟩ := Nat.find_spec h48
    have hmin : ∀ c', ∀ j' < 48, T.IsArrow A c' j' → key rank c j ≤ key rank c' j' :=
      fun c' j' hj' h' => h2 ▸ Nat.find_min' h48 ⟨c', j', hj', h', rfl⟩
    refine ⟨c, j, ⟨hc, hj, s, hs⟩, fun h => ?_, fun c' j' hj' h' => ⟨hj48, hmin c' j' hj' h'⟩⟩
    rcases hS.weak c j hj48 hc hj h with h | ⟨k, hk48, hk, h⟩
    · obtain ⟨c', hc', k, hk, h⟩ := hS.exists_lt hT hP hc hj hj48 h
        ((size_eq_of_equiv_turn hs hA).ge.trans hN) (not_shrinks_of_equiv_turn hs hA)
      have h3 := hmin c' k hk (h.of_equiv hs)
      have := hS.rank_lt k hk
      unfold key at h3
      lia
    · have h3 := hmin c k hk48 (h.of_equiv hs)
      unfold key at h3
      lia
  · have hno : ∀ c', ∀ j' < 48, ¬ T.IsArrow A c' j' := fun c' j' hj' h' =>
      h48 ⟨_, c', j', hj', h', rfl⟩
    have hex : ∃ κ c j, T.IsArrow A c j ∧ key rank c j = κ := by
      obtain ⟨c, j, h⟩ := h
      exact ⟨_, c, j, h, rfl⟩
    obtain ⟨c, j, ⟨hc, hj, s, hs⟩, h2⟩ := Nat.find_spec hex
    refine ⟨c, j, ⟨hc, hj, s, hs⟩, fun h => ?_, fun c' j' hj' h' => absurd h' (hno c' j' hj')⟩
    have hX := not_shrinks_of_equiv_turn hs hA
    rcases hS.clasp c j (not_lt.1 fun hj' => hno c j hj' ⟨hc, hj, s, hs⟩) hc hj h with h1 |
      ⟨c', k, h1, h3⟩ | ⟨e, u, v, k, t, he, hu, hr, ht, hk, hm⟩
    · exact hX h1
    · have h4 := h3.of_equiv hs
      have h5 := Nat.find_min' hex ⟨c', k, h4, rfl⟩
      rcases h1 with h1 | h1
      · exact hno c' k h1 h4
      · lia
    · have hW := hr.equiv ht
      rw [← hu.disc_eq] at hW
      have hlen := (hT e he).1
      obtain ⟨f, k', h1, h3⟩ := exists_class_of_path hT hP v he (s := 4 * 0)
        (by rw [turn_four_mul, Disc.rotate, List.rotate_zero]) (hT.isWellFormed he) hr.reads_right
        (hlen ▸ hm) (by rw [← size_eq_of_equiv_turn hW hX, ← size_eq_of_equiv_turn hs hA]; exact hN)
        (not_shrinks_of_equiv_turn hW hX)
      exact hno f k' (h1.2 hk) ((h3.of_equiv hW).of_equiv hs)

/-- Discs to which arrows lead arise from an arrow that is not left out; if such arrows define
classes, the discs have a class. -/
theorem IsMasked.exists_least (hS : T.IsMasked rank S₁ S m) (hT : T.IsSized)
    (hb : ∀ d j, T.root d ≠ 0 → IsLetter (ends d) j → ((T.disc d).step j).size ≤ n →
      4 ≤ endsAfter (ends d) j → endsAfter (ends d) j ≤ m ((T.disc d).step j).size → ¬ S d j →
        ∃ f, d < f ∧ T.root f = 64 * d + j)
    (hA : ¬ A.Shrinks) (hn : A.size ≤ n + 1) (hm : A.rim.length ≤ m A.size)
    (h : ∃ c j, T.IsArrow A c j) :
    (∃ c j, T.IsArrow A c j ∧ ¬ S c j) ∧ (A.size ≤ n → T.HasLeast rank A) := by
  obtain ⟨N, hN⟩ : ∃ N, A.size = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing A with
  | _ N ih =>
    have hP : ∀ B : Disc, B.size < N → B.rim.length ≤ m B.size → ¬ B.Shrinks →
        (∃ c j, T.IsArrow B c j) → T.HasLeast rank B := fun B h1 h2 h3 h4 =>
      (ih B.size h1 h3 (by omega) h2 h4 rfl).2 (by lia)
    obtain ⟨c, j, ⟨hc, hj, s, hs⟩, hS', hmin⟩ := hS.exists_first hT hP hA hN.le h
    have hX := not_shrinks_of_equiv_turn hs hA
    have hsize := size_eq_of_equiv_turn hs hA
    refine ⟨⟨c, j, ⟨hc, hj, s, hs⟩, hS'⟩, fun hn' => ?_⟩
    have hb' := hT.ends_bounds hc
    obtain ⟨hlen, hc0, hg⟩ := hT c hc
    have hr := hj.canRead (by lia)
    have hend := length_rim_step (A := T.disc c) (hlen ▸ hr)
    rw [hlen] at hend
    have hl : A.rim.length = endsAfter (ends c) j := by rw [hs.1, length_rim_turn, hend]
    have h4 := four_le_endsAfter hb'.1 fun h2 =>
      hX ((hg.step (by lia) (by lia) (hlen ▸ hr)).shrinks (hend.trans h2))
    obtain ⟨f, hf, hf'⟩ := hb c j hc hj (by lia) h4 (hl ▸ hsize ▸ hm) hS'
    have hj64 := hj.lt
    have hroot : T.root f / 64 = c ∧ T.root f % 64 = j := by lia
    have hdf : T.disc f = (T.disc c).step j := by
      conv_lhs => rw [disc]
      rw [dif_pos (by lia), hroot.1, hroot.2]
    exact ⟨f, by lia, by omega, ⟨s, hdf ▸ hs⟩, fun c' j' hj' h' => by
      rw [hroot.1, hroot.2]
      exact hmin c' j' hj' h'⟩

/-- **Every disc has a class**, if it arises from the first one and is part of a diagram with the
least number of crossings.  Discs with one crossing more arise from arrows that are not left out. -/
theorem IsMasked.exists_disc (hS : T.IsMasked rank S₁ S m) (hT : T.IsSized) (h1 : 64 ≤ T.root 1)
    (hb : ∀ d j, T.root d ≠ 0 → IsLetter (ends d) j → ((T.disc d).step j).size ≤ n →
      4 ≤ endsAfter (ends d) j → endsAfter (ends d) j ≤ m ((T.disc d).step j).size → ¬ S d j →
        ∃ f, d < f ∧ T.root f = 64 * d + j)
    (hm : T.base.rim.length ≤ m T.base.size) (h0 : T.base.size ≤ n) (hA : T.base.GrowsTo m A) {K}
    (hK : Draws K A B) : (A.size ≤ n → ∃ c s, T.root c ≠ 0 ∧ A ≈ (T.disc c).turn s) ∧
      (A.size = n + 1 → ∃ c j, T.IsArrow A c j ∧ ¬ S c j) := by
  have hd : T.disc 1 = T.base := by rw [disc, dif_neg (by lia)]
  have hT1 : T.root 1 ≠ 0 := by lia
  have hbase : T.base.IsGrown 10 := hd ▸ (hT 1 hT1).2.2
  have hA' : ¬ A.Shrinks := fun h => h K B hK
  clear hK
  obtain ⟨N, hN⟩ : ∃ N, A.size = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing A with
  | _ N ih =>
    rcases hA.exists_step hbase hA' with ⟨s, rfl⟩ | ⟨A', i, p, h2, h3, h4, h5, rfl⟩
    · exact ⟨fun _ => ⟨1, s, hT1, hd ▸ Setoid.refl _⟩, fun h => by
        rw [size_turn] at h
        lia⟩
    have hsize : A'.size < (A'.step i).size := by
      rw [size_step]
      split_ifs <;> lia
    have key : (A'.step i).size ≤ n + 1 →
        ∃ c j, T.IsArrow ((A'.step i).rotate p) c j := fun h => by
      obtain ⟨c, s, hc, hs⟩ := (ih _ (hN ▸ hsize) h2 h4 rfl).1 (by lia)
      obtain ⟨j, -, hj⟩ := exists_isArrow_step hT hc hs h3 h5
      exact ⟨c, j, hj.of_equiv (s := 4 * p) (by rw [turn_four_mul])⟩
    have hlen := hA.length_rim_le hm
    refine ⟨fun h => ?_, fun h => (hS.exists_least hT hb hA' h.le hlen (key h.le)).1⟩
    obtain ⟨f, hf, -, ⟨s, hs⟩, -⟩ :=
      (hS.exists_least hT hb hA' (Nat.le_succ_of_le h) hlen (key (Nat.le_succ_of_le h))).2 h
    exact ⟨f, s, hf, hs⟩

/-- If a disc can take the place of a picture of another one, the other one can take the place of a
picture of the disc. -/
theorem exists_equiv_turn_symm {s : ℕ} (h : A ≈ B.turn s) (hA : 0 < A.rim.length) :
    ∃ s', B ≈ A.turn s' := by
  obtain ⟨s', hs'⟩ := exists_turn_turn hA s
  refine ⟨s', ?_⟩
  rw [← hs' B (by rw [h.1, length_rim_turn])]
  exact (turn_equiv_turn_iff s').2 (Setoid.symm h)

/-- On a path of classes, relations show which letters make no part of a least diagram. -/
theorem IsRootPath.shrinks {u v : List ℕ} {s : ℕ} (h : T.IsRootPath e u d)
    (hr : Equates (T.disc e) u j v s) (hs : 32 ≤ s) : ((T.disc d).step j).Shrinks := by
  rw [h.disc_eq]
  exact hr.shrinks hs

end DiscTable

end RefinedNotions.JonesUnknot
