/-
A cyclic line with four marks.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.LineFactor
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# A cyclic line with four marks

Four places of a cyclic line, given by their distances from the first, split it into four arcs.
Values at the four marks give a transport that is trivial elsewhere (`Grid.FourMarks.transport`),
values at the four arcs a family on the positions (`Grid.FourMarks.carried`), carried along if it
is at the marks, and the full turn from a position is the product of the four values from the
next mark on (`Grid.FourMarks.path_full_up`).

## Main declarations

* `Grid.FourMarks`, `Grid.FourMarks.transport`, `Grid.FourMarks.carried`.
-/

open Finset

namespace Grid

namespace LineTransport

variable {n : ℕ} {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  (L : LineTransport n R A) (p : Fin n)

/-- Paths in one direction compose. -/
theorem path_trans {a b d : ℤ} (h : a ≤ b ∧ b ≤ d ∨ d ≤ b ∧ b ≤ a) :
    L.path p a b * L.path p b d = L.path p a d := by
  rw [path_mul_path, cancelled, Ico_eq_empty (by omega), Ico_eq_empty (by omega), empty_union,
    prod_empty, one_smul]

/-- One step up. -/
theorem path_succ (a : ℤ) : L.path p a (a + 1) = L.up (shift a p) := by
  have h := L.path_mul_up p a a
  rw [if_neg (lt_irrefl a), one_smul, path_self, one_mul] at h
  exact h.symm

/-- One step down. -/
theorem path_pred (a : ℤ) : L.path p (a + 1) a = L.down (shift a p) := by
  have h := L.path_mul_down p (a + 1) (a + 1)
  rw [if_neg (lt_irrefl _), one_smul, path_self, one_mul, add_sub_cancel_right] at h
  exact h.symm

/-- A path through trivial steps is trivial, in both directions. -/
theorem path_eq_one {a b : ℤ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → L.up (shift i p) = 1 ∧ L.down (shift i p) = 1) :
    L.path p a b = 1 ∧ L.path p b a = 1 := by
  revert h
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    intro h
    obtain ⟨h₁, h₂⟩ := ih fun i hi hi' => h i hi (by omega)
    obtain ⟨u, d⟩ := h b hab (by omega)
    refine ⟨?_, ?_⟩
    · rw [← L.path_trans p (b := b) (Or.inl ⟨hab, by omega⟩), h₁, one_mul, path_succ, u]
    · rw [← L.path_trans p (b := b) (Or.inr ⟨hab, by omega⟩), h₂, mul_one, path_pred, d]

end LineTransport

/-- Four marks on a cyclic line, by their distances from the first one. -/
structure FourMarks (n : ℕ) where
  /-- The position of the first mark. -/
  base : Fin n
  /-- The distances of the marks from the first. -/
  offset : Fin 4 → ℕ
  offset_zero : offset 0 = 0
  offset_strictMono : StrictMono offset
  offset_lt : offset 3 < n

namespace FourMarks

variable {n : ℕ} (M : FourMarks n)

/-- The order of the distances. -/
theorem offset_chain :
    M.offset 0 = 0 ∧ M.offset 0 < M.offset 1 ∧ M.offset 1 < M.offset 2 ∧
      M.offset 2 < M.offset 3 ∧ M.offset 3 < n :=
  ⟨M.offset_zero, M.offset_strictMono (by decide), M.offset_strictMono (by decide),
    M.offset_strictMono (by decide), M.offset_lt⟩

/-- The next mark at a distance or above it, cyclically. -/
def nextAt (i : ℕ) : Fin 4 :=
  if i ≤ M.offset 0 then 0 else if i ≤ M.offset 1 then 1 else if i ≤ M.offset 2 then 2
    else if i ≤ M.offset 3 then 3 else 0

/-- The next mark at a position or above it. -/
def next (j : Fin n) : Fin 4 :=
  M.nextAt (arcLength M.base j)

/-- The position of a mark. -/
def row (k : Fin 4) : Fin n :=
  shift (M.offset k : ℤ) M.base

/-- The distance of a position given by a distance. -/
theorem arcLength_shift {i : ℕ} (hi : i < n) : arcLength M.base (shift (i : ℤ) M.base) = i := by
  have hb := M.base.isLt
  have hv := val_shift_of_lt M.base hi
  unfold arcLength
  simp only [Fin.le_def]
  split_ifs at hv ⊢ <;> omega

/-- The position `j` is that of the next mark exactly when the distances agree. -/
theorem eq_row_next_iff (j : Fin n) :
    M.row (M.next j) = j ↔ M.offset (M.next j) = arcLength M.base j := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := M.offset_chain
  have hlt : M.offset (M.next j) < n := by
    have : ∀ k : Fin 4, M.offset k < n := fun k => by fin_cases k <;> simp <;> omega
    exact this _
  constructor
  · intro h
    conv_rhs => rw [← h]
    rw [row, arcLength_shift _ hlt]
  · intro h
    rw [row, h]
    exact shift_arcLength M.base j

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The transport with given values at the marks and trivial elsewhere. -/
def transport (up down : Fin 4 → A) (w : Fin 4 → R) (hud : ∀ k, up k * down k = w k • 1)
    (hdu : ∀ k, down k * up k = w k • 1) : LineTransport n R A where
  up j := if M.row (M.next j) = j then up (M.next j) else 1
  down j := if M.row (M.next j) = j then down (M.next j) else 1
  weight j := if M.row (M.next j) = j then w (M.next j) else 1
  up_mul_down j := by split_ifs <;> simp [hud]
  down_mul_up j := by split_ifs <;> simp [hdu]

/-- The family with given values at the arcs, the arc below a mark carrying its value. -/
def carried (G : Fin 4 → A) (j : Fin n) : A :=
  G (M.next j)

/-- What happens one step further. -/
theorem next_shift_one (j : Fin n) :
    M.next (shift 1 j) = if M.row (M.next j) = j then M.next j + 1 else M.next j := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := M.offset_chain
  set i := arcLength M.base j with hi
  have hin : i < n := arcLength_lt _ _
  have hs : arcLength M.base (shift 1 j) = if i + 1 = n then 0 else i + 1 := by
    rw [show shift 1 j = shift ((i : ℤ) + 1) M.base by
      rw [← shift_shift, shift_arcLength]]
    split_ifs with h
    · rw [show (i : ℤ) + 1 = (n : ℤ) by omega, shift_natCast]
      have := M.base.isLt
      simp [arcLength]
    · exact_mod_cast arcLength_shift M (show i + 1 < n by omega)
  simp only [eq_row_next_iff]
  unfold next
  rw [hs, ← hi]
  unfold nextAt
  split_ifs <;> first | rfl | omega

/-- The family is carried up if it is at the marks. -/
theorem carried_up {up down : Fin 4 → A} {w : Fin 4 → R} (hud : ∀ k, up k * down k = w k • 1)
    (hdu : ∀ k, down k * up k = w k • 1) {G : Fin 4 → A}
    (hG : ∀ k, G k * up k = up k * G (k + 1)) (j : Fin n) :
    M.carried G j * (M.transport up down w hud hdu).up j =
      (M.transport up down w hud hdu).up j * M.carried G (shift 1 j) := by
  simp only [carried, transport, next_shift_one]
  split_ifs
  · exact hG _
  · simp

/-- The family is carried down if it is at the marks. -/
theorem carried_down {up down : Fin 4 → A} {w : Fin 4 → R} (hud : ∀ k, up k * down k = w k • 1)
    (hdu : ∀ k, down k * up k = w k • 1) {G : Fin 4 → A}
    (hG : ∀ k, G (k + 1) * down k = down k * G k) (j : Fin n) :
    M.carried G (shift 1 j) * (M.transport up down w hud hdu).down j =
      (M.transport up down w hud hdu).down j * M.carried G j := by
  simp only [carried, transport, next_shift_one]
  split_ifs
  · exact hG _
  · simp

/-- The distance of the `k`-th mark, going twice around. -/
def place (k : ℕ) : ℤ :=
  if k % 8 < 4 then (M.offset (Fin.ofNat 4 k) : ℤ) else (M.offset (Fin.ofNat 4 k) : ℤ) + n

/-- The values of `place`. -/
theorem place_values :
    M.place 0 = M.offset 0 ∧ M.place 1 = M.offset 1 ∧ M.place 2 = M.offset 2 ∧
      M.place 3 = M.offset 3 ∧ M.place 4 = (M.offset 0 : ℤ) + n ∧
      M.place 5 = (M.offset 1 : ℤ) + n ∧ M.place 6 = (M.offset 2 : ℤ) + n ∧
      M.place 7 = (M.offset 3 : ℤ) + n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable (up down : Fin 4 → A) (w : Fin 4 → R) (hud : ∀ k, up k * down k = w k • 1)
  (hdu : ∀ k, down k * up k = w k • 1)

/-- The steps at the marks. -/
theorem transport_mark (k : Fin 4) :
    (M.transport up down w hud hdu).up (M.row k) = up k ∧
      (M.transport up down w hud hdu).down (M.row k) = down k ∧
      (M.transport up down w hud hdu).weight (M.row k) = w k := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := M.offset_chain
  have hk : M.next (M.row k) = k := by
    fin_cases k <;> simp only [next, row] <;> rw [arcLength_shift _ (by simp; omega)] <;>
      simp only [nextAt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> split_ifs <;>
      first | rfl | omega
  simp [transport, hk]

/-- The steps elsewhere. -/
theorem transport_of_ne {j : Fin n} (h : ∀ k, M.row k ≠ j) :
    (M.transport up down w hud hdu).up j = 1 ∧ (M.transport up down w hud hdu).down j = 1 ∧
      (M.transport up down w hud hdu).weight j = 1 := by
  simp [transport, h]

/-- The steps at the marks going twice around. -/
theorem transport_place (k : ℕ) :
    (M.transport up down w hud hdu).path M.base (M.place k) (M.place k + 1) =
        up (Fin.ofNat 4 k) ∧
      (M.transport up down w hud hdu).path M.base (M.place k + 1) (M.place k) =
        down (Fin.ofNat 4 k) := by
  have h : shift (M.place k) M.base = M.row (Fin.ofNat 4 k) := by
    unfold place row
    split_ifs
    · rfl
    · rw [← shift_shift, shift_natCast]
  rw [LineTransport.path_succ, LineTransport.path_pred, h]
  exact ⟨(M.transport_mark up down w hud hdu _).1, (M.transport_mark up down w hud hdu _).2.1⟩

/-- Between two marks the paths are trivial. -/
theorem transport_gap {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * n)
    (h : ∀ k : Fin 4, ((M.offset k : ℤ) < a ∨ b ≤ M.offset k) ∧
      ((M.offset k : ℤ) + n < a ∨ b ≤ (M.offset k : ℤ) + n)) :
    (M.transport up down w hud hdu).path M.base a b = 1 ∧
      (M.transport up down w hud hdu).path M.base b a = 1 := by
  refine LineTransport.path_eq_one _ _ hab fun i hia hib => ?_
  obtain ⟨h0, h1, h2, h3, h4⟩ := M.offset_chain
  have hne : ∀ k, M.row k ≠ shift i M.base := by
    intro k e
    have hk : M.offset k < n := by fin_cases k <;> simp <;> omega
    obtain ⟨hk₁, hk₂⟩ := h k
    by_cases hi : i < n
    · have := shift_injOn M.base 0 (i := (M.offset k : ℤ)) (i' := i) (by simp; omega)
        (by simp; omega) e
      omega
    · have e' : shift ((M.offset k : ℤ) + n) M.base = shift i M.base := by
        rw [← shift_shift, shift_natCast]
        exact e
      have := shift_injOn M.base (n : ℤ) (by simp; omega) (by simp; omega) e'
      omega
  exact ⟨(M.transport_of_ne up down w hud hdu hne).1, (M.transport_of_ne up down w hud hdu hne).2.1⟩

/-- The two full turns from a distance that lies above the mark before the `c`-th. -/
theorem path_full_place {c : ℕ} (hc : c ≤ 4) {i : ℤ} (hi : 0 ≤ i) (hic : i ≤ M.place c)
    (hic' : M.place (c + 3) < i + n) :
    (M.transport up down w hud hdu).path M.base i (i + n) =
        up (Fin.ofNat 4 c) * up (Fin.ofNat 4 (c + 1)) * up (Fin.ofNat 4 (c + 2)) *
          up (Fin.ofNat 4 (c + 3)) ∧
      (M.transport up down w hud hdu).path M.base (i + n) i =
        down (Fin.ofNat 4 (c + 3)) * down (Fin.ofNat 4 (c + 2)) * down (Fin.ofNat 4 (c + 1)) *
          down (Fin.ofNat 4 c) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := M.offset_chain
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := M.place_values
  set L := M.transport up down w hud hdu
  obtain ⟨o2, o3, o4, hcover⟩ : M.place c < M.place (c + 1) ∧
      M.place (c + 1) < M.place (c + 2) ∧ M.place (c + 2) < M.place (c + 3) ∧
      ∀ k : Fin 4, ∀ v : ℤ, (v = M.offset k ∨ v = (M.offset k : ℤ) + n) → i ≤ v → v < i + n →
        v = M.place c ∨ v = M.place (c + 1) ∨ v = M.place (c + 2) ∨ v = M.place (c + 3) := by
    interval_cases hcv : c <;>
      refine ⟨?_, ?_, ?_, fun k v hv hv₁ hv₂ => ?_⟩ <;>
      simp only [Nat.reduceAdd] at * <;> (try fin_cases k) <;>
      (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *) <;> omega
  have g : ∀ a b, i ≤ a → a ≤ b → b ≤ i + n →
      (b ≤ M.place c ∨ M.place c < a) → (b ≤ M.place (c + 1) ∨ M.place (c + 1) < a) →
      (b ≤ M.place (c + 2) ∨ M.place (c + 2) < a) → (b ≤ M.place (c + 3) ∨ M.place (c + 3) < a) →
      i ≤ n → L.path M.base a b = 1 ∧ L.path M.base b a = 1 := by
    intro a b ha hab hb q0 q1 q2 q3 hin
    refine M.transport_gap up down w hud hdu (by omega) hab (by omega) fun k => ⟨?_, ?_⟩
    · by_contra hk
      have := hcover k (M.offset k) (Or.inl rfl) (by omega) (by omega)
      omega
    · by_contra hk
      have := hcover k ((M.offset k : ℤ) + n) (Or.inr rfl) (by omega) (by omega)
      omega
  have hin : i ≤ (n : ℤ) := by interval_cases c <;> omega
  have g0 := g i (M.place c) le_rfl hic (by omega) (by omega) (by omega) (by omega) (by omega) hin
  have g1 := g (M.place c + 1) (M.place (c + 1)) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hin
  have g2 := g (M.place (c + 1) + 1) (M.place (c + 2)) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hin
  have g3 := g (M.place (c + 2) + 1) (M.place (c + 3)) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hin
  have g4 := g (M.place (c + 3) + 1) (i + n) (by omega) (by omega) le_rfl (by omega)
    (by omega) (by omega) (by omega) hin
  obtain ⟨u0, d0⟩ := M.transport_place up down w hud hdu c
  obtain ⟨u1, d1⟩ := M.transport_place up down w hud hdu (c + 1)
  obtain ⟨u2, d2⟩ := M.transport_place up down w hud hdu (c + 2)
  obtain ⟨u3, d3⟩ := M.transport_place up down w hud hdu (c + 3)
  have t : ∀ a b d : ℤ, a ≤ b ∧ b ≤ d ∨ d ≤ b ∧ b ≤ a →
      L.path M.base a d = L.path M.base a b * L.path M.base b d :=
    fun a b d h => (L.path_trans M.base h).symm
  constructor
  · rw [t i (M.place c) (i + n) (by omega), t (M.place c) (M.place c + 1) (i + n) (by omega),
      t (M.place c + 1) (M.place (c + 1)) (i + n) (by omega),
      t (M.place (c + 1)) (M.place (c + 1) + 1) (i + n) (by omega),
      t (M.place (c + 1) + 1) (M.place (c + 2)) (i + n) (by omega),
      t (M.place (c + 2)) (M.place (c + 2) + 1) (i + n) (by omega),
      t (M.place (c + 2) + 1) (M.place (c + 3)) (i + n) (by omega),
      t (M.place (c + 3)) (M.place (c + 3) + 1) (i + n) (by omega),
      g0.1, g1.1, g2.1, g3.1, g4.1, u0, u1, u2, u3]
    simp [mul_assoc]
  · rw [t (i + n) (M.place (c + 3) + 1) i (by omega),
      t (M.place (c + 3) + 1) (M.place (c + 3)) i (by omega),
      t (M.place (c + 3)) (M.place (c + 2) + 1) i (by omega),
      t (M.place (c + 2) + 1) (M.place (c + 2)) i (by omega),
      t (M.place (c + 2)) (M.place (c + 1) + 1) i (by omega),
      t (M.place (c + 1) + 1) (M.place (c + 1)) i (by omega),
      t (M.place (c + 1)) (M.place c + 1) i (by omega),
      t (M.place c + 1) (M.place c) i (by omega),
      g0.2, g1.2, g2.2, g3.2, g4.2, d0, d1, d2, d3]
    simp [mul_assoc]

/-- **The full turn up** from a position. -/
theorem path_full_up (p : Fin n) :
    (M.transport up down w hud hdu).path p 0 n =
        up (M.next p) * up (M.next p + 1) * up (M.next p + 2) * up (M.next p + 3) ∧
      (M.transport up down w hud hdu).path p n 0 =
        down (M.next p + 3) * down (M.next p + 2) * down (M.next p + 1) * down (M.next p) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := M.offset_chain
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := M.place_values
  set i := arcLength M.base p with hi
  have hin : i < n := arcLength_lt _ _
  have hp : p = shift (i : ℤ) M.base := (shift_arcLength M.base p).symm
  have e₁ := (M.transport up down w hud hdu).path_add M.base 0 (n : ℤ) i
  have e₂ := (M.transport up down w hud hdu).path_add M.base (n : ℤ) 0 i
  rw [← hp, zero_add, add_comm (n : ℤ) i] at e₁ e₂
  rw [← e₁, ← e₂]
  set c := if i ≤ M.offset 0 then 0 else if i ≤ M.offset 1 then 1 else if i ≤ M.offset 2 then 2
    else if i ≤ M.offset 3 then 3 else 4 with hc
  have hc4 : c ≤ 4 := by
    simp only [hc]
    split_ifs <;> omega
  obtain ⟨hU, hD⟩ := M.path_full_place up down w hud hdu hc4 (i := (i : ℤ)) (by omega)
    (by simp only [hc]; split_ifs <;> omega)
    (by simp only [hc]; split_ifs <;> simp only [Nat.reduceAdd] <;> omega)
  have hn : ∀ m : ℕ, Fin.ofNat 4 (c + m) = M.next p + Fin.ofNat 4 m := fun m => by
    unfold next nextAt
    rw [← hi]
    simp only [hc]
    split_ifs <;> apply Fin.ext <;> simp [Fin.val_add]
  rw [hU, hD, show Fin.ofNat 4 c = M.next p by simpa using hn 0, hn 1, hn 2, hn 3]
  exact ⟨rfl, rfl⟩

end FourMarks

end Grid
