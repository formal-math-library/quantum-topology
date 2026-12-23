import Canon.Lemmas.Cluster.MutationClass.Certificate
import Canon.Lemmas.Cluster.ExchangeType

/-!
# The quiver of a list of arcs

The matrix of a list of arcs, the behaviour of this matrix under the operations of the
certificates, and the injectivity of the packing of arc multiplicities into the digits of one
natural number.
-/

namespace Cluster.MutationClass

/-- The multiplicity of the arcs from `a` to `b`. -/
def count (l : List Arc) (a b : ℕ) : ℕ :=
  (l.map fun x => if x.1 = a ∧ x.2.1 = b then x.2.2 else 0).sum

/-- The skew-symmetric matrix of a list of arcs on the vertices below `n`. -/
def toMatrix (n : ℕ) (l : List Arc) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (count l i j : ℤ) - count l j i

/-- All arcs have their ends below `n`. -/
def Ends (n : ℕ) (l : List Arc) : Prop := ∀ x ∈ l, x.1 < n ∧ x.2.1 < n

/-- No arc is a loop. -/
def Loopless (l : List Arc) : Prop := ∀ x ∈ l, x.1 ≠ x.2.1

/-- There are no arcs in the empty list. -/
theorem count_nil (a b : ℕ) : count [] a b = 0 := rfl

/-- The multiplicity of the arcs in a list with one more arc in front. -/
theorem count_cons (x : Arc) (l : List Arc) (a b : ℕ) :
    count (x :: l) a b = (if x.1 = a ∧ x.2.1 = b then x.2.2 else 0) + count l a b := rfl

/-- Multiplicities add when lists are appended. -/
theorem count_append (l l' : List Arc) (a b : ℕ) :
    count (l ++ l') a b = count l a b + count l' a b := by
  simp [count]

/-- Reversal acts on each arc. -/
theorem rev_cons (x : Arc) (l : List Arc) : rev (x :: l) = (x.2.1, x.1, x.2.2) :: rev l := rfl

/-- Reversal exchanges the two ends. -/
theorem count_rev (l : List Arc) (a b : ℕ) : count (rev l) a b = count l b a := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [rev_cons, count_cons, ih, and_comm]

/-- The total multiplicity of a list with one more arc in front. -/
theorem total_cons (x : Arc) (l : List Arc) : total (x :: l) = x.2.2 + total l := rfl

/-- Totals add when lists are appended. -/
theorem total_append (l l' : List Arc) : total (l ++ l') = total l + total l' := by
  induction l with
  | nil => simp [total]
  | cons x l ih => rw [List.cons_append, total_cons, total_cons, ih]; omega

/-- Reversal preserves the total. -/
theorem total_rev (l : List Arc) : total (rev l) = total l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [rev_cons, total_cons, total_cons, ih]

/-- A relabelling preserves the total. -/
theorem total_move (τ : ℕ) (l : List Arc) : total (move τ l) = total l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (x.2.2 + ·) ih

/-- The bound on the ends passes to appended lists. -/
theorem Ends.append {n : ℕ} {l l' : List Arc} (h : Ends n l) (h' : Ends n l') :
    Ends n (l ++ l') := fun x hx => (List.mem_append.1 hx).elim (h x) (h' x)

/-- The bound on the ends passes to reversed arcs. -/
theorem Ends.rev {n : ℕ} {l : List Arc} (h : Ends n l) : Ends n (MutationClass.rev l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    intro y hy
    rw [rev_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact (h x List.mem_cons_self).symm
    · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) y hy

/-- Without loops there is no arc from a vertex to itself. -/
theorem Loopless.count_self {l : List Arc} (h : Loopless l) (a : ℕ) : count l a a = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [count_cons, ih fun z hz => h z (List.mem_cons_of_mem _ hz), if_neg]
    rintro ⟨h1, h2⟩
    exact h x List.mem_cons_self (h1.trans h2.symm)

/-! ### Packing -/

/-- The weight is additive. -/
theorem weight_append (n : ℕ) (l l' : List Arc) :
    weight n (l ++ l') = weight n l + weight n l' := by
  induction l with
  | nil => simp [weight]
  | cons x l ih => exact (congrArg (Nat.add _) ih).trans (Nat.add_assoc _ _ _).symm

/-- The multiplicity placed in the digit `p`. -/
def digit (n : ℕ) (l : List Arc) (p : ℕ) : ℕ :=
  (l.map fun x => if n * x.1 + x.2.1 = p then x.2.2 else 0).sum

/-- For ends below `n` the digit at `n * a + b` is the multiplicity from `a` to `b`. -/
theorem digit_eq_count {n : ℕ} {l : List Arc} (h : Ends n l) {a b : ℕ} (hb : b < n) :
    digit n l (n * a + b) = count l a b := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := (h x List.mem_cons_self).2
    have key : n * x.1 + x.2.1 = n * a + b ↔ x.1 = a ∧ x.2.1 = b := by
      refine ⟨fun e => ?_, fun ⟨e1, e2⟩ => by rw [e1, e2]⟩
      rcases Nat.lt_trichotomy x.1 a with hl | he | hl
      · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hl)
        rw [Nat.mul_succ] at this; omega
      · subst he; exact ⟨rfl, by omega⟩
      · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hl)
        rw [Nat.mul_succ] at this; omega
    rw [count_cons, ← ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
    show (if n * x.1 + x.2.1 = n * a + b then x.2.2 else 0) + digit n l (n * a + b) = _
    simp only [key]

/-- A digit is at most the total. -/
theorem digit_le_total (n : ℕ) (l : List Arc) (p : ℕ) : digit n l p ≤ total l := by
  induction l with
  | nil => simp [digit]
  | cons x l ih =>
    show (if _ then x.2.2 else 0) + digit n l p ≤ x.2.2 + total l
    split <;> omega

/-- The weight is the number with the digits of the arcs in base `1024`. -/
theorem weight_eq_sum {n : ℕ} {l : List Arc} (h : Ends n l) :
    weight n l = ∑ p ∈ Finset.range (n * n), digit n l p * 1024 ^ p := by
  induction l with
  | nil => simp [weight, digit]
  | cons x l ih =>
    obtain ⟨hx1, hx2⟩ := h x List.mem_cons_self
    have hp : n * x.1 + x.2.1 < n * n := by
      have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hx1)
      rw [Nat.mul_succ] at this; omega
    have e : ∀ p, digit n (x :: l) p * 1024 ^ p
        = (if n * x.1 + x.2.1 = p then x.2.2 * 1024 ^ p else 0) + digit n l p * 1024 ^ p := by
      intro p
      show ((if _ then x.2.2 else 0) + digit n l p) * _ = _
      split <;> simp [Nat.add_mul]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range.2 hp, if_true,
      ← ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
    show Nat.shiftLeft x.2.2 (10 * (n * x.1 + x.2.1)) + weight n l = _
    rw [show Nat.shiftLeft x.2.2 (10 * (n * x.1 + x.2.1)) =
      x.2.2 <<< (10 * (n * x.1 + x.2.1)) from rfl, Nat.shiftLeft_eq, pow_mul]
    norm_num

/-- Two expansions in base `1024` with digits below `1024` agree digit by digit. -/
theorem digits_injective {f g : ℕ → ℕ} (hf : ∀ p, f p < 1024) (hg : ∀ p, g p < 1024) (N : ℕ)
    (h : ∑ p ∈ Finset.range N, f p * 1024 ^ p = ∑ p ∈ Finset.range N, g p * 1024 ^ p) :
    ∀ p < N, f p = g p := by
  induction N generalizing f g with
  | zero => intro p hp; omega
  | succ N ih =>
    simp only [Finset.sum_range_succ', pow_succ, ← mul_assoc, ← Finset.sum_mul, pow_zero,
      mul_one] at h
    have h0 : f 0 = g 0 := by have := hf 0; have := hg 0; omega
    have ht := ih (fun p => hf (p + 1)) (fun p => hg (p + 1)) (by omega)
    rintro (_ | p) hp
    · exact h0
    · exact ht p (by omega)

/-- Two families of fewer than `1024` arcs with equal weights have equal multiplicities. -/
theorem count_eq_of_weight_eq {n : ℕ} {l l' : List Arc} (h : Ends n l) (h' : Ends n l')
    (ht : total l < 1024) (ht' : total l' < 1024) (hw : weight n l = weight n l') {a b : ℕ}
    (ha : a < n) (hb : b < n) : count l a b = count l' a b := by
  rw [weight_eq_sum h, weight_eq_sum h'] at hw
  have hp : n * a + b < n * n := by
    have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt ha)
    rw [Nat.mul_succ] at this; omega
  have := digits_injective (fun p => (digit_le_total n l p).trans_lt ht)
    (fun p => (digit_le_total n l' p).trans_lt ht') _ hw _ hp
  rwa [digit_eq_count h hb, digit_eq_count h' hb] at this

/-- The comparison made by the certificates gives an equality of matrices. -/
theorem toMatrix_append_eq {n : ℕ} {P D Q : List Arc} (hP : Ends n P) (hD : Ends n D)
    (hQ : Ends n Q) (ht : total P + total D + total Q < 1024)
    (hw : weight n P + weight n D + weight n (rev Q) =
      weight n (rev P) + weight n (rev D) + weight n Q) :
    toMatrix n (P ++ D) = toMatrix n Q := by
  ext i j
  have key := count_eq_of_weight_eq (n := n) (l := P ++ D ++ rev Q) (l' := rev P ++ rev D ++ Q)
    ((hP.append hD).append hQ.rev) ((hP.rev.append hD.rev).append hQ)
    (by rw [total_append, total_append, total_rev]; omega)
    (by rw [total_append, total_append, total_rev, total_rev]; omega)
    (by simp only [weight_append]; exact hw) i.2 j.2
  simp only [count_append, count_rev] at key
  simp only [toMatrix, Matrix.of_apply, count_append]
  push_cast
  omega

/-! ### The arcs added by a mutation -/

/-- The Boolean equality test fails on distinct numbers. -/
theorem beq_eq_false_of_ne {a b : ℕ} (h : a ≠ b) : a.beq b = false :=
  Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)

/-- The recursion of `through`. -/
theorem through_cons (i p k : ℕ) (x : Arc) (all acc : List Arc) :
    through i p k (x :: all) acc = bif x.1.beq k then (i, x.2.1, p * x.2.2) :: through i p k all acc
      else through i p k all acc := rfl

/-- The recursion of `delta`. -/
theorem delta_cons (k : ℕ) (all : List Arc) (x : Arc) (l : List Arc) :
    delta k all (x :: l) = bif x.2.1.beq k then
        (k, x.1, 2 * x.2.2) :: through x.1 x.2.2 k all (delta k all l)
      else bif x.1.beq k then (x.2.1, k, 2 * x.2.2) :: delta k all l
      else delta k all l := rfl

/-- The multiplicities of the arcs made by `through`. -/
theorem count_through (i p k : ℕ) (all acc : List Arc) (a b : ℕ) :
    count (through i p k all acc) a b =
      count acc a b + if a = i then p * count all k b else 0 := by
  induction all with
  | nil => simp [through, count_nil]
  | cons x all ih =>
    rw [through_cons]
    rw [count_cons]
    cases hx : x.1.beq k with
    | true =>
      have hk := Nat.eq_of_beq_eq_true hx
      rw [cond_true, count_cons, ih]
      by_cases ha : a = i <;> by_cases hb : x.2.1 = b <;>
        simp [ha, hb, hk, Ne.symm, Nat.mul_add] <;> omega
    | false =>
      have hk : x.1 ≠ k := fun e => by simp [e] at hx
      rw [cond_false, ih]
      simp [hk]

/-- The multiplicities of the arcs added by a mutation. -/
theorem count_delta {k : ℕ} {all l : List Arc} (hl : Loopless l) (a b : ℕ) :
    count (delta k all l) a b = (if a = k then 2 * count l b k else 0) +
      (if b = k then 2 * count l k a else 0) + count l a k * count all k b := by
  induction l with
  | nil => simp [delta, count_nil]
  | cons x l ih =>
    have ih := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have hne : x.1 ≠ x.2.1 := hl x List.mem_cons_self
    rw [delta_cons]
    simp only [count_cons]
    rcases eq_or_ne x.2.1 k with hy | hy
    · have hxk : x.1 ≠ k := hy ▸ hne
      rw [show x.2.1.beq k = true by simp [hy], cond_true, count_cons, count_through, ih]
      by_cases ha : a = k <;> by_cases hb : b = k <;> by_cases h1 : x.1 = a <;>
        by_cases h2 : x.1 = b <;>
        simp_all [Nat.add_mul, Nat.mul_add, eq_comm] <;> omega
    · rw [beq_eq_false_of_ne hy, cond_false]
      rcases eq_or_ne x.1 k with hx | hx
      · rw [show x.1.beq k = true by simp [hx], cond_true, count_cons, ih]
        by_cases ha : a = k <;> by_cases hb : b = k <;> by_cases h1 : x.2.1 = a <;>
          by_cases h2 : x.2.1 = b <;>
          simp_all [Nat.add_mul, Nat.mul_add, eq_comm] <;> omega
      · rw [beq_eq_false_of_ne hx, cond_false, ih]
        simp [hx, hy]

/-- The arcs made by `through` have their ends below `n`. -/
theorem ends_through {n i p k : ℕ} (hi : i < n) {all acc : List Arc} (h : Ends n all)
    (h' : Ends n acc) : Ends n (through i p k all acc) := by
  induction all with
  | nil => exact h'
  | cons x all ih =>
    have ih := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [through_cons]
    cases x.1.beq k with
    | true =>
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨hi, (h x List.mem_cons_self).2⟩
      · exact ih y hy
    | false => exact ih

/-- The arcs added by a mutation have their ends below `n`. -/
theorem ends_delta {n k : ℕ} (hk : k < n) {all l : List Arc} (h : Ends n all) (h' : Ends n l) :
    Ends n (delta k all l) := by
  induction l with
  | nil => exact h'
  | cons x l ih =>
    have ih := ih fun z hz => h' z (List.mem_cons_of_mem _ hz)
    obtain ⟨hx1, hx2⟩ := h' x List.mem_cons_self
    rw [delta_cons]
    cases x.2.1.beq k with
    | true =>
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨hk, hx1⟩
      · exact ends_through hx1 h ih y hy
    | false =>
      cases x.1.beq k with
      | true =>
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨hx2, hk⟩
        · exact ih y hy
      | false => exact ih

/-- A bound for the total of the arcs made by `through`. -/
theorem total_through_le (i p k : ℕ) (all acc : List Arc) :
    total (through i p k all acc) ≤ total acc + p * total all := by
  induction all with
  | nil => simp [through, total]
  | cons x all ih =>
    rw [through_cons]
    rw [total_cons, Nat.mul_add]
    cases x.1.beq k with
    | true =>
      rw [cond_true, total_cons]
      dsimp only
      omega
    | false =>
      rw [cond_false]
      omega

/-- A bound for the total of the arcs added by a mutation. -/
theorem total_delta_le (k : ℕ) (all l : List Arc) :
    total (delta k all l) ≤ total l * (2 + total all) := by
  induction l with
  | nil => simp [delta, total]
  | cons x l ih =>
    rw [delta_cons]
    rw [total_cons x, Nat.add_mul, Nat.mul_add]
    have := total_through_le x.1 x.2.2 k all (delta k all l)
    cases x.2.1.beq k with
    | true =>
      rw [cond_true, total_cons]
      dsimp only
      omega
    | false =>
      cases x.1.beq k with
      | true =>
        rw [cond_false, cond_true, total_cons]
        dsimp only
        omega
      | false =>
        rw [cond_false, cond_false]
        omega

/-- Adding the arcs of `delta` to a quiver without loops and opposite arcs is the mutation. -/
theorem toMatrix_append_delta {n : ℕ} {P : List Arc} (hl : Loopless P)
    (ho : ∀ a b, count P a b = 0 ∨ count P b a = 0) (k : Fin n) :
    toMatrix n (P ++ delta k P P) = matrixMutation id (toMatrix n P) k := by
  ext i j
  by_cases hk : i = k ∨ j = k
  · rw [matrixMutation_of_eq id _ k i j hk]
    simp only [toMatrix, Matrix.of_apply, count_append, count_delta hl]
    rcases hk with rfl | rfl
    · by_cases hj : j = i
      · subst hj; simp [hl.count_self]
      · have : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
        simp [hl.count_self, this]; ring
    · by_cases hi : i = j
      · subst hi; simp [hl.count_self]
      · have : (i : ℕ) ≠ j := fun e => hi (Fin.ext e)
        simp [hl.count_self, this]; ring
  · rw [not_or] at hk
    rw [matrixMutation_of_ne id _ k i j hk.1 hk.2]
    have hi : (i : ℕ) ≠ k := fun e => hk.1 (Fin.ext e)
    have hj : (j : ℕ) ≠ k := fun e => hk.2 (Fin.ext e)
    simp only [toMatrix, Matrix.of_apply, count_append, count_delta hl, if_neg hi, if_neg hj, id]
    push_cast
    rcases ho i k with h1 | h1 <;> rcases ho k j with h2 | h2 <;> simp [h1, h2] <;> ring

end Cluster.MutationClass
