/-
Helpers for checks that hulls fit polygons.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.HullCells
import Canon.Lemmas.Knot.PolygonChain.BoolCheck

/-!
# Boxes of cells and data worked out before comparisons

A box of integers round a cell, and combinators that make the kernel work out numbers, points,
boxes and lists a single time before they are compared.  With them, the facts that turn
comparisons of pairs of cells into the conditions of `hullsFitB`.

## Main results

* `FarFloer.HaydenSundberg.holdsBox_spaceBox`.
* `FarFloer.HaydenSundberg.hullsApartB_of_dot_lt`.
* `FarFloer.HaydenSundberg.cyclicApartB_of_getElem`.
* `FarFloer.HaydenSundberg.nodup_of_distinctNatB`.
-/

open Knot.PolygonChain (Point NatPoint dot ltB sameCoords)

namespace FarFloer.HaydenSundberg

/-- The corners with the least and with the largest coordinates. -/
abbrev SpaceBox : Type := Point × Point

/-- The box round two boxes. -/
def joinBox (b c : SpaceBox) : SpaceBox :=
  ((bif ltB b.1.1 c.1.1 then b.1.1 else c.1.1,
      bif ltB b.1.2.1 c.1.2.1 then b.1.2.1 else c.1.2.1,
      bif ltB b.1.2.2 c.1.2.2 then b.1.2.2 else c.1.2.2),
    (bif ltB c.2.1 b.2.1 then b.2.1 else c.2.1,
      bif ltB c.2.2.1 b.2.2.1 then b.2.2.1 else c.2.2.1,
      bif ltB c.2.2.2 b.2.2.2 then b.2.2.2 else c.2.2.2))

/-- The box of a cell. -/
def spaceBox : List Point → SpaceBox
  | [] => ((0, 0, 0), (0, 0, 0))
  | [P] => (P, P)
  | P :: L => joinBox (P, P) (spaceBox L)

/-- A cell with its number and its box. -/
abbrev BoxedCell : Type := ℕ × SpaceBox × List Point

/-- `k` of the number, which is worked out before. -/
def withNat (n : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

/-- `k` of the integer, which is worked out before. -/
def withInt : ℤ → (ℤ → Bool) → Bool
  | .ofNat n, k => withNat n fun m => k (Int.ofNat m)
  | .negSucc n, k => withNat n fun m => k (Int.negSucc m)

/-- `k` of the point, which is worked out before. -/
def withPoint (P : Point) (k : Point → Bool) : Bool :=
  withInt P.1 fun x => withInt P.2.1 fun y => withInt P.2.2 fun z => k (x, y, z)

/-- `k` of the list, whose terms `f` works out before. -/
def withList {α : Type} (f : α → (α → Bool) → Bool) : List α → (List α → Bool) → Bool
  | [], k => k []
  | x :: l, k => f x fun y => withList f l fun m => k (y :: m)

/-- `k` of the box, which is worked out before. -/
def withBox (b : SpaceBox) (k : SpaceBox → Bool) : Bool :=
  withPoint b.1 fun P => withPoint b.2 fun Q => k (P, Q)

/-- Pairs of numbers that need no check inside a cyclic list of length `n`: not in increasing
order, neighbours, or the first and the last. -/
def skipInCycle (n i j : ℕ) : Bool :=
  Nat.ble j (i + 1) || (Nat.beq i 0 && Nat.beq (j + 1) n)

theorem maxDot_mem_cons (w : Point) : ∀ (l : List Point) (P : Point), maxDot w P l ∈ P :: l
  | [], P => by simp [maxDot]
  | Q :: l, P => by
    cases h : ltB (dot w P) (dot w Q) <;> simp only [maxDot, h, cond_true, cond_false]
    · rcases List.mem_cons.1 (maxDot_mem_cons w l P) with e | e <;> simp [e]
    · exact List.mem_cons_of_mem _ (maxDot_mem_cons w l Q)

theorem minDot_mem_cons (w : Point) : ∀ (l : List Point) (P : Point), minDot w P l ∈ P :: l
  | [], P => by simp [minDot]
  | Q :: l, P => by
    cases h : ltB (dot w Q) (dot w P) <;> simp only [minDot, h, cond_true, cond_false]
    · rcases List.mem_cons.1 (minDot_mem_cons w l P) with e | e <;> simp [e]
    · exact List.mem_cons_of_mem _ (minDot_mem_cons w l Q)

/-- The box `b` holds the points of the cell. -/
def HoldsBox (b : SpaceBox) (C : List Point) : Prop :=
  ∀ P ∈ C, (b.1.1 ≤ P.1 ∧ P.1 ≤ b.2.1) ∧ (b.1.2.1 ≤ P.2.1 ∧ P.2.1 ≤ b.2.2.1) ∧
    b.1.2.2 ≤ P.2.2 ∧ P.2.2 ≤ b.2.2.2

theorem HoldsBox.joinBox {b c : SpaceBox} {C : List Point}
    (h : HoldsBox b C ∨ HoldsBox c C) : HoldsBox (joinBox b c) C := fun P hP => by
  obtain ⟨⟨b₁, b₂, b₃⟩, b₄, b₅, b₆⟩ := b
  obtain ⟨⟨c₁, c₂, c₃⟩, c₄, c₅, c₆⟩ := c
  simp only [FarFloer.HaydenSundberg.joinBox, Bool.cond_eq_ite, ltB_iff]
  rcases h with h | h <;> obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ := h P hP <;>
    simp only at h₁ h₂ h₃ h₄ h₅ h₆ <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> split_ifs <;> omega

theorem holdsBox_spaceBox : ∀ C : List Point, HoldsBox (spaceBox C) C
  | [] => by simp [HoldsBox]
  | [P] => by simp [HoldsBox, spaceBox]
  | P :: Q :: L => fun R hR => by
    rcases List.mem_cons.1 hR with rfl | hR
    · exact HoldsBox.joinBox (C := [R]) (Or.inl (by simp [HoldsBox])) R List.mem_cons_self
    · exact HoldsBox.joinBox (Or.inr (holdsBox_spaceBox (Q :: L))) R hR

theorem hullsApartB_of_dot_lt {ws L M : List Point} {w : Point} (hw : w ∈ ws) (hL : L ≠ [])
    (hM : M ≠ [])
    (h : (∀ R ∈ L, ∀ S ∈ M, dot w R < dot w S) ∨ ∀ R ∈ L, ∀ S ∈ M, dot w S < dot w R) :
    hullsApartB ws L M = true := by
  obtain ⟨P, L, rfl⟩ := List.exists_cons_of_ne_nil hL
  obtain ⟨Q, M, rfl⟩ := List.exists_cons_of_ne_nil hM
  have key : ∃ w ∈ ws, sepByB w (P :: L) (Q :: M) = true := by
    refine ⟨w, hw, ?_⟩
    simp only [sepByB, Bool.or_eq_true, ltB_iff]
    exact h.imp (fun h => h _ (maxDot_mem_cons w L P) _ (minDot_mem_cons w M Q))
      fun h => h _ (minDot_mem_cons w L P) _ (maxDot_mem_cons w M Q)
  rcases L with _ | ⟨P', L⟩ <;> rcases M with _ | ⟨Q', M⟩ <;>
    simp only [hullsApartB, Bool.or_eq_true, List.any_eq_true] <;>
    first
      | exact Or.inl key
      | exact key

theorem skipApartB_of_getElem {ws : List Point} : ∀ {l : List (List Point)},
    (∀ (i j : ℕ) (hij : i + 2 ≤ j) (hj : j < l.length), hullsApartB ws l[i] l[j] = true) →
      skipApartB ws l = true
  | [], _ => rfl
  | [_], _ => rfl
  | A :: B :: l, h => by
    rw [skipApartB, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun C hC => ?_, skipApartB_of_getElem fun i j hij hj => ?_⟩
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hC
      have := h 0 (m + 2) (by omega) (by simp; omega)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      exact this
    · have := h (i + 1) (j + 1) (by omega) (by simp at hj ⊢; omega)
      simp only [List.getElem_cons_succ] at this
      exact this

theorem cyclicApartB_of_getElem {ws : List Point} : ∀ {l : List (List Point)},
    (∀ (i j : ℕ) (hij : i + 2 ≤ j) (hj : j < l.length), ¬(i = 0 ∧ j + 1 = l.length) →
      hullsApartB ws l[i] l[j] = true) → cyclicApartB ws l = true
  | [], _ => rfl
  | A :: l, h => by
    rw [cyclicApartB, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun C hC => ?_, skipApartB_of_getElem fun i j hij hj => ?_⟩
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hC
      have hm' : 1 + m + 1 < l.length := by
        simp at hm
        omega
      simpa [Nat.add_comm 1 m] using h 0 (1 + m + 1) (by omega) (by simp; omega) (by simp; omega)
    · have := h (i + 1) (j + 1) (by omega) (by simp; omega) (by omega)
      simp only [List.getElem_cons_succ] at this
      exact this

theorem withNat_eq (n : ℕ) (k : ℕ → Bool) : withNat n k = k n := by
  cases n <;> rfl

theorem withInt_eq (z : ℤ) (k : ℤ → Bool) : withInt z k = k z := by
  cases z <;> simp [withInt, withNat_eq]

theorem withPoint_eq (P : Point) (k : Point → Bool) : withPoint P k = k P := by
  simp [withPoint, withInt_eq]

theorem withList_eq {α : Type} {f : α → (α → Bool) → Bool} (hf : ∀ x k, f x k = k x) :
    ∀ (l : List α) (k : List α → Bool), withList f l k = k l
  | [], _ => rfl
  | x :: l, k => by rw [withList, hf, withList_eq hf l]

theorem withBox_eq (b : SpaceBox) (k : SpaceBox → Bool) : withBox b k = k b := by
  simp [withBox, withPoint_eq]

theorem ne_nil_of_hullsHoldB {v : List Point} {a : List (List Point)}
    (h : hullsHoldB v a = true) : ∀ C ∈ a, C ≠ [] := by
  simp only [hullsHoldB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  intro C hC e
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
  have := h.2 _ (List.getElem_mem (n := i) (by simp; omega))
  simp [e] at this

/-- No point is listed twice. -/
def distinctNatB : List NatPoint → Bool
  | [] => true
  | P :: l => l.all (fun Q => !sameCoords P.1 P.2.1 P.2.2 Q.1 Q.2.1 Q.2.2) && distinctNatB l

theorem nodup_of_distinctNatB : ∀ {l : List NatPoint}, distinctNatB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | P :: l, h => by
    simp only [distinctNatB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun hP => ?_, nodup_of_distinctNatB h.2⟩
    have := h.1 P hP
    simp [sameCoords, Knot.PolygonChain.andCase_eq, Nat.beq_refl] at this

end FarFloer.HaydenSundberg
