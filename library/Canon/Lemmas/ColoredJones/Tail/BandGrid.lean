/-
Bands of strands of colour `1`: the crossing of two bands as a grid.
-/
import Canon.Lemmas.ColoredJones.Tail.BandKernel
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The grid of two bands of colour `1`

The states of a band of `n` strands of colour `1` are the words of `n` bits.  The crossing of two
such bands is the sum over the bits of the segments inside the grid of the products of the
crossings of the grid.  Along a strand, the segment `j` is the one that has `j` crossings of the
grid before it reaches the side at which the strand leaves; the one that arrives is the last.

## Main results

* `Diagram.PD.bandBitsEquiv`: the states of a band of colour `1`.
* `Diagram.PD.bandKernel_replicate`: the crossing of two such bands as a sum over the grid.
-/

open Finset PowerSeries

namespace Diagram

namespace PD

/-- The values on the segments of a strand: `H` inside and `e` on the arriving one. -/
def withEntry {α : Type*} {l : ℕ} (H : Fin l → α) (e : α) (j : ℕ) : α :=
  if h : j < l then H ⟨j, h⟩ else e

/-- The number of crossings after the crossing with the strand `q` of a band of `n`, for a strand
that meets the left one first or last. -/
def gridDepth (pos : Bool) (n q : ℕ) : ℕ :=
  cond pos (n - 1 - q) q

/-- An inner segment carries its own value. -/
theorem withEntry_of_lt {α : Type*} {l j : ℕ} (H : Fin l → α) (e : α) (h : j < l) :
    withEntry H e j = H ⟨j, h⟩ := dif_pos h

/-- From `l` on a segment carries the arriving value. -/
theorem withEntry_of_le {α : Type*} {l j : ℕ} (H : Fin l → α) (e : α) (h : l ≤ j) :
    withEntry H e j = e := dif_neg (by omega)

/-- Prepending a value shifts the segments by one. -/
theorem withEntry_cons {α : Type*} {l : ℕ} (a : α) (H : Fin l → α) (e : α) (j : ℕ) :
    withEntry (Fin.cons a H) e (j + 1) = withEntry H e j := by
  by_cases h : j < l
  · rw [withEntry_of_lt _ _ h, withEntry_of_lt _ _ (Nat.succ_lt_succ h)]
    exact Fin.cons_succ (α := fun _ => α) a H ⟨j, h⟩
  · rw [withEntry_of_le _ _ (by omega), withEntry_of_le _ _ (by omega)]

/-- An appended value is read as the arriving one of the shorter strand. -/
theorem withEntry_snoc {α : Type*} {l j : ℕ} (H : Fin l → α) (c e : α) (hj : j ≤ l) :
    withEntry (Fin.snoc H c) e j = withEntry H c j := by
  rw [withEntry_of_lt _ _ (Nat.lt_succ_of_le hj)]
  rcases hj.lt_or_eq with h | rfl
  · rw [withEntry_of_lt _ _ h]
    exact Fin.snoc_castSucc (α := fun _ => α) c H ⟨j, h⟩
  · rw [withEntry_of_le _ _ le_rfl]
    exact Fin.snoc_last (α := fun _ => α) c H

variable {R : Type*} [CommRing R]

/-- **A chain of matrices as a sum over paths**: if the `n + 1` matrices are those of the first
and the chain of the others, composed first or last, the entries are sums over the states in
between. -/
theorem chain_eq_sum {S P : Type*} [Fintype S] [DecidableEq S] (pos : Bool) (K : P → S → S → R)
    (F : ℕ → (ℕ → P) → S → S → R) (h0 : ∀ π e x, F 0 π e x = if e = x then 1 else 0)
    (hsucc : ∀ n π e x, F (n + 1) π e x = ∑ c, cond pos
      (K (π 0) e c * F n (fun q => π (q + 1)) c x) (F n (fun q => π (q + 1)) e c * K (π 0) c x)) :
    ∀ (n : ℕ) (π : ℕ → P) (e x : S), F n π e x = ∑ H : Fin n → S,
      if withEntry H e 0 = x then ∏ q : Fin n, K (π q) (withEntry H e (gridDepth pos n q + 1))
        (withEntry H e (gridDepth pos n q)) else 0 := by
  intro n
  induction n with
  | zero =>
    intro π e x
    rw [h0, Fintype.sum_unique]
    simp [withEntry]
  | succ n ih =>
    intro π e x
    rw [hsucc]
    cases pos
    · rw [← (Fin.consEquiv fun _ : Fin (n + 1) => S).sum_comp, Fintype.sum_prod_type]
      change _ = ∑ a : S, ∑ H : Fin n → S,
        if withEntry (Fin.cons a H) e 0 = x then ∏ q : Fin (n + 1), K (π q)
          (withEntry (Fin.cons a H) e (gridDepth false (n + 1) q + 1))
          (withEntry (Fin.cons a H) e (gridDepth false (n + 1) q)) else 0
      have hhead : ∀ a (H : Fin n → S), withEntry (Fin.cons a H) e 0 = a := fun a H => by
        rw [withEntry_of_lt _ _ (Nat.succ_pos n)]
        rfl
      rw [sum_eq_single_of_mem (s := (univ : Finset S))
        (f := fun a => ∑ H : Fin n → S, _) x (mem_univ _) fun a _ ha =>
          sum_eq_zero fun H _ => if_neg (by rw [hhead]; exact ha)]
      simp only [cond_false, ih, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun H _ => ?_
      simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
      rw [if_pos (hhead x H), Fin.prod_univ_succ, mul_comm]
      simp only [Fin.val_zero, Fin.val_succ, gridDepth, cond_false, withEntry_cons, hhead]
    · rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => S).sum_comp, Fintype.sum_prod_type]
      change _ = ∑ c : S, ∑ H : Fin n → S,
        if withEntry (Fin.snoc H c) e 0 = x then ∏ q : Fin (n + 1), K (π q)
          (withEntry (Fin.snoc H c) e (gridDepth true (n + 1) q + 1))
          (withEntry (Fin.snoc H c) e (gridDepth true (n + 1) q)) else 0
      simp only [cond_true, ih, mul_sum, mul_ite, mul_zero]
      refine sum_congr rfl fun c _ => sum_congr rfl fun H _ => ?_
      have hl : withEntry (Fin.snoc H c) e (n + 1) = e := withEntry_of_le _ _ le_rfl
      have hq : ∀ q : Fin n, gridDepth true n q + 1 ≤ n := fun q => by
        have := q.2
        simp only [gridDepth, cond_true]
        omega
      rw [withEntry_snoc H c e (Nat.zero_le n)]
      congr 1
      rw [Fin.prod_univ_succ]
      congr 1
      · simp only [Fin.val_zero, gridDepth, cond_true, Nat.add_sub_cancel, Nat.sub_zero, hl]
        rw [withEntry_snoc H c e le_rfl, withEntry_of_le H c le_rfl]
      · refine prod_congr rfl fun q _ => ?_
        have hd : gridDepth true (n + 1) (q + 1 : ℕ) = gridDepth true n q := by
          simp only [gridDepth, cond_true]
          omega
        rw [Fin.val_succ, hd, withEntry_snoc H c e (hq q),
          withEntry_snoc H c e (Nat.le_of_succ_le (hq q))]

/-- The state of a band of colour `1` with the given bits, from the left to the right. -/
def bandBits : ∀ n : ℕ, (ℕ → Fin 2) → BandState (List.replicate n 1)
  | 0, _ => ()
  | n + 1, u => (u 0, bandBits n fun k => u (k + 1))

/-- The bits of a state of a band of colour `1`. -/
def bandBit : ∀ n : ℕ, BandState (List.replicate n 1) → ℕ → Fin 2
  | 0, _, _ => 0
  | _ + 1, s, 0 => s.1
  | n + 1, s, k + 1 => bandBit n s.2 k

/-- The state with given bits has these bits. -/
theorem bandBit_bandBits : ∀ {n : ℕ} (u : ℕ → Fin 2) {k : ℕ}, k < n →
    bandBit n (bandBits n u) k = u k
  | _ + 1, _, 0, _ => rfl
  | _ + 1, u, _ + 1, h => bandBit_bandBits (fun i => u (i + 1)) (Nat.lt_of_succ_lt_succ h)

/-- A state is the state of its bits. -/
theorem bandBits_bandBit : ∀ (n : ℕ) (s : BandState (List.replicate n 1)),
    bandBits n (bandBit n s) = s
  | 0, _ => rfl
  | n + 1, s => Prod.ext rfl (bandBits_bandBit n s.2)

/-- Two states of bits are equal iff the bits agree below `n`. -/
theorem bandBits_inj {n : ℕ} {u v : ℕ → Fin 2} :
    bandBits n u = bandBits n v ↔ ∀ k : Fin n, u k = v k := by
  refine ⟨fun h k => by rw [← bandBit_bandBits u k.2, h, bandBit_bandBits v k.2], fun h => ?_⟩
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    exact Prod.ext (h 0) (ih (u := fun i => u (i + 1)) (v := fun i => v (i + 1)) fun k => h k.succ)

/-- The states of a band of colour `1` are the words of bits. -/
def bandBitsEquiv (n : ℕ) : (Fin n → Fin 2) ≃ BandState (List.replicate n 1) where
  toFun u := bandBits n (withEntry u 0)
  invFun s k := bandBit n s k
  left_inv u := funext fun k => by
    dsimp only
    rw [bandBit_bandBits _ k.2, withEntry_of_lt _ _ k.2]
  right_inv s := (bandBits_inj.2 fun k => withEntry_of_lt _ _ k.2).trans (bandBits_bandBit n s)

/-- The weight of a state of a band of colour `1`. -/
theorem bandCharge_bandBits : ∀ (n : ℕ) (u : ℕ → Fin 2),
    bandCharge (List.replicate n 1) (bandBits n u) = ∑ k : Fin n, (2 * ((u k : ℕ) : ℤ) - 1)
  | 0, _ => rfl
  | n + 1, u => by
    rw [Fin.sum_univ_succ]
    exact congrArg (2 * ((u 0 : ℕ) : ℤ) - 1 + ·) (bandCharge_bandBits n fun k => u (k + 1))

variable {η A : Rˣ} {φ : PowerSeries ℤ →+* R}

/-- An under strand across a band of colour `1`, as a sum over its segments. -/
theorem strandKernel_replicate (pos : Bool) (b : ℕ) (u x : Fin 2) (v y : ℕ → Fin 2) :
    strandKernel η A φ pos 1 (List.replicate b 1) u (bandBits b v) x (bandBits b y) =
      ∑ H : Fin b → Fin 2, if withEntry H u 0 = x then
        ∏ q : Fin b, crossingKernel η A φ pos 1 1
          ((withEntry H u (gridDepth pos b q + 1) : Fin 2) : ℕ)
          (v q : ℕ) ((withEntry H u (gridDepth pos b q) : Fin 2) : ℕ) (y q : ℕ) else 0 :=
  chain_eq_sum (S := Fin 2) (P := Fin 2 × Fin 2) pos
    (fun p e c => crossingKernel η A φ pos 1 1 (e : ℕ) (p.1 : ℕ) (c : ℕ) (p.2 : ℕ))
    (fun n π e z => strandKernel η A φ pos 1 (List.replicate n 1) e
      (bandBits n fun q => (π q).1) z (bandBits n fun q => (π q).2))
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) b (fun q => (v q, y q)) u x

/-- A band of colour `1` under a band, as a sum over the states of the over band between the
strands. -/
theorem bandKernel_replicate_left (pos : Bool) (a : ℕ) (M : List ℕ) (u x : ℕ → Fin 2)
    (v y : BandState M) :
    bandKernel η A φ pos (List.replicate a 1) M (bandBits a u) v (bandBits a x) y =
      ∑ W : Fin a → BandState M, if withEntry W v 0 = y then
        ∏ p : Fin a, strandKernel η A φ pos 1 M (u p) (withEntry W v (gridDepth (!pos) a p + 1))
          (x p) (withEntry W v (gridDepth (!pos) a p)) else 0 :=
  chain_eq_sum (S := BandState M) (P := Fin 2 × Fin 2) (!pos)
    (fun p e c => strandKernel η A φ pos 1 M p.1 e p.2 c)
    (fun n π e z => bandKernel η A φ pos (List.replicate n 1) M
      (bandBits n fun q => (π q).1) e (bandBits n fun q => (π q).2) z)
    (fun _ _ _ => rfl) (fun n π e z => by cases pos <;> rfl) a (fun q => (u q, x q)) v y

/-- **The crossing of two bands of colour `1` is the sum over the states of their grid.** -/
theorem bandKernel_replicate (pos : Bool) (a b : ℕ) (u v x y : ℕ → Fin 2) :
    bandKernel η A φ pos (List.replicate a 1) (List.replicate b 1) (bandBits a u) (bandBits b v)
        (bandBits a x) (bandBits b y) =
      ∑ H : Fin a → Fin b → Fin 2, ∑ V : Fin b → Fin a → Fin 2,
        if (∀ p : Fin a, withEntry (H p) (u p) 0 = x p) ∧
            ∀ q : Fin b, withEntry (V q) (v q) 0 = y q then
          ∏ p : Fin a, ∏ q : Fin b, crossingKernel η A φ pos 1 1
            ((withEntry (H p) (u p) (gridDepth pos b q + 1) : Fin 2) : ℕ)
            ((withEntry (V q) (v q) (gridDepth (!pos) a p + 1) : Fin 2) : ℕ)
            ((withEntry (H p) (u p) (gridDepth pos b q) : Fin 2) : ℕ)
            ((withEntry (V q) (v q) (gridDepth (!pos) a p) : Fin 2) : ℕ)
        else 0 := by
  rw [bandKernel_replicate_left]
  let e : (Fin b → Fin a → Fin 2) ≃ (Fin a → BandState (List.replicate b 1)) :=
    (Equiv.piComm _).trans (Equiv.piCongrRight fun _ => bandBitsEquiv b)
  rw [← e.sum_comp, sum_comm]
  refine sum_congr rfl fun V _ => ?_
  have he : ∀ j, withEntry (e V) (bandBits b v) j =
      bandBits b fun q => if h : q < b then withEntry (V ⟨q, h⟩) (v q) j else 0 := by
    intro j
    by_cases hj : j < a
    · rw [withEntry_of_lt _ _ hj]
      refine bandBits_inj.2 fun q => ?_
      simp only [withEntry_of_lt _ _ hj, dif_pos q.2, withEntry_of_lt _ _ q.2]
      rfl
    · rw [withEntry_of_le _ _ (by omega)]
      refine bandBits_inj.2 fun q => ?_
      rw [dif_pos q.2, withEntry_of_le _ _ (by omega)]
  simp only [he, strandKernel_replicate, bandBits_inj, Fin.is_lt, dite_true, Fin.eta,
    Fintype.prod_sum, Fintype.prod_ite_zero]
  by_cases hV : ∀ q : Fin b, withEntry (V q) (v q) 0 = y q
  · rw [if_pos hV]
    refine sum_congr rfl fun H _ => ?_
    simp only [hV, and_true, implies_true]
    congr
  · rw [if_neg hV]
    exact (sum_eq_zero fun H _ => if_neg fun h => hV h.2).symm

end PD

end Diagram
