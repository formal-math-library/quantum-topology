/-
Substitution pairs and Christoffel words.
-/
import Canon.Lemmas.FloerApplications.LensSpace.BergeWords.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Standard pairs of rotation words

The moves `(U, V) ↦ (U, U V)` and `(U, V) ↦ (U V, V)` carry `(z, x)` to the pairs of Christoffel
words, one for each matrix of natural numbers with determinant one.  Their product is the word of
the rotation by the sum of the numbers of `z`.

## Main definitions

* `FarFloer.BergeWords.descend`: the rotation by `-D` read in a window.
* `FarFloer.BergeWords.subst`, `FarFloer.BergeWords.substMatrix`: the pair and its matrix.

## Main results

* `FarFloer.BergeWords.subst_eq_segment`: the pair consists of rotation words.
* `FarFloer.BergeWords.exists_substMatrix_eq`: every such matrix occurs.
* `FarFloer.BergeWords.descend_split`, `…_one`, `…_two`: rotation words in wider windows.
-/

namespace FarFloer.BergeWords

/-- The rotation by `-D` modulo `P`, read in the window `[0, w)`. -/
def descend (P D w : ℕ) (i : ℕ) : Bool :=
  decide ((-((i : ℤ) * D)) % P < w)

/-- The two moves on pairs. -/
def move {G : Type*} [Mul G] (w : G × G) (b : Bool) : G × G :=
  bif b then (w.1 * w.2, w.2) else (w.1, w.1 * w.2)

/-- The pair made by a list of moves. -/
def subst {G : Type*} [Mul G] (o : List Bool) (w : G × G) : G × G :=
  o.foldl move w

/-- The matrix of exponent sums of a list of moves: the first row counts the first letter. -/
def substMatrix : List Bool → ℕ × ℕ × ℕ × ℕ
  | [] => (1, 0, 0, 1)
  | true :: o =>
    let M := substMatrix o
    (M.1, M.2.1, M.1 + M.2.2.1, M.2.1 + M.2.2.2)
  | false :: o =>
    let M := substMatrix o
    (M.1 + M.2.2.1, M.2.1 + M.2.2.2, M.2.2.1, M.2.2.2)

/-- A last move adds one column to the other. -/
theorem substMatrix_append (o : List Bool) (b : Bool) :
    substMatrix (o ++ [b]) =
      bif b then
        ((substMatrix o).1 + (substMatrix o).2.1, (substMatrix o).2.1,
          (substMatrix o).2.2.1 + (substMatrix o).2.2.2, (substMatrix o).2.2.2)
      else
        ((substMatrix o).1, (substMatrix o).1 + (substMatrix o).2.1,
          (substMatrix o).2.2.1, (substMatrix o).2.2.1 + (substMatrix o).2.2.2) := by
  induction o with
  | nil => cases b <;> rfl
  | cons c o ih =>
    rw [List.cons_append]
    cases b <;> cases c <;> simp only [substMatrix, ih, cond_true, cond_false, Prod.mk.injEq, true_and, and_true] <;>
      omega

/-- The determinant of a matrix of moves is one. -/
theorem substMatrix_det (o : List Bool) :
    (substMatrix o).1 * (substMatrix o).2.2.2 =
      (substMatrix o).2.1 * (substMatrix o).2.2.1 + 1 := by
  induction o with
  | nil => rfl
  | cons c o ih => cases c <;> simp only [substMatrix] <;> linarith

/-- The diagonal entries are positive. -/
theorem substMatrix_pos (o : List Bool) :
    0 < (substMatrix o).1 ∧ 0 < (substMatrix o).2.2.2 := by
  have := substMatrix_det o
  constructor <;> by_contra hcon <;> simp [Nat.le_zero.1 (not_lt.1 hcon)] at this

/-- The words of two neighbouring fractions follow each other in the word of their mediant. -/
theorem descend_mediant {la a lb b : ℕ} (ha : a ≤ la) (hb : b ≤ lb)
    (hdet : (a : ℤ) * lb - b * la = 1) :
    (∀ i < la, descend la a a i = descend (la + lb) (a + b) (a + b) i) ∧
      ∀ i < lb, descend lb b b i = descend (la + lb) (a + b) (a + b) (la + i) := by
  have hlb : 1 ≤ lb := by
    by_contra h
    obtain rfl : lb = 0 := by omega
    obtain rfl : b = 0 := by omega
    simp at hdet
  have hla : 1 ≤ la := by
    by_contra h
    obtain rfl : la = 0 := by omega
    obtain rfl : a = 0 := by omega
    simp at hdet
  set P := (la : ℤ) + lb with hP
  set N := (a : ℤ) + b with hN
  have hPpos : 0 < P := by omega
  constructor <;> intro i hi
  · set c := (-((i : ℤ) * a)) / la
    set ρ := (-((i : ℤ) * a)) % la with hρ
    have hdiv : (la : ℤ) * c + ρ = -((i : ℤ) * a) := Int.mul_ediv_add_emod _ _
    have hρ0 : 0 ≤ ρ := Int.emod_nonneg _ (by omega)
    have hρ1 : ρ < la := Int.emod_lt_of_pos _ (by omega)
    have hr : (-c * P - i * N) * la = ρ * P + i := by
      linear_combination (-P) * hdiv + (i : ℤ) * hdet
    have h0 : 0 ≤ -c * P - i * N :=
      (mul_nonneg_iff_of_pos_right (show (0 : ℤ) < la by omega)).1 (by rw [hr]; positivity)
    have h1 : -c * P - i * N < P :=
      lt_of_mul_lt_mul_right (a := (la : ℤ)) (by nlinarith) (by positivity)
    have hmod : (-((i : ℤ) * ((a + b : ℕ) : ℤ))) % ((la + lb : ℕ) : ℤ) = -c * P - i * N := by
      push_cast
      rw [← hP, ← hN, show -((i : ℤ) * N) = -c * P - i * N + c * P by ring,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]
    rw [descend, descend, hmod, ← hρ, decide_eq_decide]
    push_cast
    rw [← hN]
    constructor
    · intro hlt
      refine lt_of_mul_lt_mul_right (a := (la : ℤ)) ?_ (by positivity)
      nlinarith
    · intro hlt
      by_contra hcon
      nlinarith [mul_lt_mul_of_pos_right hlt (show (0 : ℤ) < la by omega)]
  · set c := (-((i : ℤ) * b)) / lb
    set ρ := (-((i : ℤ) * b)) % lb with hρ
    have hdiv : (lb : ℤ) * c + ρ = -((i : ℤ) * b) := Int.mul_ediv_add_emod _ _
    have hρ0 : 0 ≤ ρ := Int.emod_nonneg _ (by omega)
    have hρ1 : ρ < lb := Int.emod_lt_of_pos _ (by omega)
    have hr : ((a - c) * P - (la + i) * N) * lb = ρ * P + (lb - i) := by
      linear_combination (-P) * hdiv + ((lb : ℤ) - i) * hdet
    have h0 : 0 ≤ ((a : ℤ) - c) * P - (la + i) * N :=
      (mul_nonneg_iff_of_pos_right (show (0 : ℤ) < lb by omega)).1 (by rw [hr]; nlinarith)
    have h1 : ((a : ℤ) - c) * P - (la + i) * N < P :=
      lt_of_mul_lt_mul_right (a := (lb : ℤ)) (by nlinarith) (by positivity)
    have hmod : (-(((la + i : ℕ) : ℤ) * ((a + b : ℕ) : ℤ))) % ((la + lb : ℕ) : ℤ) =
        ((a : ℤ) - c) * P - (la + i) * N := by
      push_cast
      rw [← hP, ← hN, show -(((la : ℤ) + i) * N) =
          ((a : ℤ) - c) * P - (la + i) * N + -((a : ℤ) - c) * P by ring,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]
    rw [descend, descend, hmod, ← hρ, decide_eq_decide]
    push_cast
    rw [← hN]
    constructor
    · intro hlt
      refine lt_of_mul_lt_mul_right (a := (lb : ℤ)) ?_ (by positivity)
      nlinarith
    · intro hlt
      by_contra hcon
      nlinarith [mul_lt_mul_of_pos_right hlt (show (0 : ℤ) < lb by omega)]

variable {G : Type*} [Group G] (z x : G)

/-- The word of a fraction. -/
def christoffel (n a : ℕ) : G := segment z x (descend n a a) 0 n

/-- The pair made by moves consists of the words of the columns of its matrix. -/
theorem subst_eq_segment (o : List Bool) :
    subst o (z, x) = (christoffel z x ((substMatrix o).1 + (substMatrix o).2.2.1) (substMatrix o).1,
      christoffel z x ((substMatrix o).2.1 + (substMatrix o).2.2.2) (substMatrix o).2.1) := by
  induction o using List.reverseRecOn with
  | nil => simp [subst, substMatrix, christoffel, descend, letter]
  | append_singleton o b ih =>
    have hdet := substMatrix_det o
    obtain ⟨a, b', c, d, hm⟩ : ∃ a b' c d, substMatrix o = (a, b', c, d) := ⟨_, _, _, _, rfl⟩
    simp only [hm] at hdet ih
    have hsplit : christoffel z x (a + c + (b' + d)) (a + b') =
        christoffel z x (a + c) a * christoffel z x (b' + d) b' := by
      obtain ⟨h1, h2⟩ := descend_mediant (la := a + c) (a := a) (lb := b' + d) (b := b')
        (by omega) (by omega) (by zify at hdet; push_cast; linarith)
      rw [christoffel, segment_add]
      congr 1
      · exact (segment_congr fun i hi => by rw [Nat.zero_add]; exact h1 i hi).symm
      · exact (segment_congr fun i hi => by rw [Nat.zero_add, Nat.zero_add]; exact h2 i hi).symm
    rw [substMatrix_append, hm, subst, List.foldl_concat, ← subst, ih]
    cases b <;> simp only [move, cond_true, cond_false, ← hsplit, Prod.mk.injEq]
    · exact ⟨trivial, congrArg (fun n => christoffel z x n _) (by omega)⟩
    · exact ⟨congrArg (fun n => christoffel z x n _) (by omega), trivial⟩

/-- Every matrix of natural numbers with determinant one is that of some moves. -/
theorem exists_substMatrix_eq (a b c d : ℕ) (hdet : a * d = b * c + 1) :
    ∃ o, substMatrix o = (a, b, c, d) := by
  induction hn : a + b + c + d using Nat.strong_induction_on generalizing a b c d with
  | _ n ih =>
    obtain ⟨ha, hd⟩ : 0 < a ∧ 0 < d := by
      constructor <;> by_contra hcon <;> simp [Nat.le_zero.1 (not_lt.1 hcon)] at hdet
    by_cases hbase : b = 0 ∧ c = 0
    · obtain ⟨rfl, rfl⟩ := hbase
      simp only [zero_mul, zero_add] at hdet
      exact ⟨[], by rw [Nat.eq_one_of_mul_eq_one_right hdet, Nat.eq_one_of_mul_eq_one_left hdet]; rfl⟩
    rcases Nat.lt_or_ge b a with hab | hab
    · have hdc : d ≤ c := by
        by_contra hcon
        rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp only [zero_mul, zero_add] at hdet
          have := Nat.eq_one_of_mul_eq_one_right hdet
          have := Nat.eq_one_of_mul_eq_one_left hdet
          exact hbase ⟨rfl, by omega⟩
        nlinarith [Nat.mul_le_mul hab (show c + 1 ≤ d by omega)]
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + b := ⟨a - b, by omega⟩
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + d := ⟨c - d, by omega⟩
      obtain ⟨o, ho⟩ := ih (a' + b + c' + d) (by omega) a' b c' d (by linarith) rfl
      exact ⟨o ++ [true], by rw [substMatrix_append, ho]; rfl⟩
    · have hcd : c ≤ d := by
        by_contra hcon
        nlinarith [Nat.mul_le_mul hab (show d ≤ c by omega)]
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + a := ⟨b - a, by omega⟩
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + c := ⟨d - c, by omega⟩
      obtain ⟨o, ho⟩ := ih (a + b' + c + d') (by omega) a b' c d' (by linarith) rfl
      exact ⟨o ++ [false], by
        rw [substMatrix_append, ho]; simp only [cond_false, Nat.add_comm a, Nat.add_comm c]⟩

variable {la a lb b : ℕ}

/-- The rotation word of a sum of neighbours. -/
theorem descend_split (ha : a ≤ la) (hb : b ≤ lb) (hdet : (a : ℤ) * lb - b * la = 1) :
    segment z x (descend (la + lb) (a + b) (a + b)) 0 la = christoffel z x la a ∧
      segment z x (descend (la + lb) (a + b) (a + b)) la lb = christoffel z x lb b := by
  obtain ⟨h1, h2⟩ := descend_mediant ha hb hdet
  exact ⟨(segment_congr fun i hi => by rw [Nat.zero_add]; exact h1 i hi).symm,
    (segment_congr fun i hi => by rw [Nat.zero_add]; exact h2 i hi).symm⟩

/-- Only the last places of the two parts of a period are in `[D, D + 2)`. -/
theorem descend_wider (hdet : (a : ℤ) * lb - b * la = 1) (hlt : a + b + 1 < la + lb) {i : ℕ}
    (hi : i < la + lb) :
    descend (la + lb) (a + b) (a + b + 1) i =
        (descend (la + lb) (a + b) (a + b) i || decide (i + 1 = la + lb)) ∧
      descend (la + lb) (a + b) (a + b + 2) i =
        (descend (la + lb) (a + b) (a + b) i || decide (i + 1 = la + lb ∨ i + 1 = la)) := by
  set P := ((la + lb : ℕ) : ℤ) with hP
  set N := ((a + b : ℕ) : ℤ) with hN
  have hPN : (a : ℤ) * P - la * N = 1 := by rw [hP, hN]; push_cast; linarith
  have hco : IsCoprime P N := ⟨a, -(la : ℤ), by linarith⟩
  have hla : 1 ≤ la := by
    by_contra h
    obtain rfl : la = 0 := by omega
    have : (a : ℤ) * P = 1 := by simpa using hPN
    have := Int.eq_one_of_mul_eq_one_left (show 0 ≤ P by positivity) this
    omega
  have hPpos : 0 < P := by omega
  have hlale : la ≤ la + lb := Nat.le_add_right _ _
  set ρ := (-((i : ℤ) * N)) % P with hρ
  have hρ0 : 0 ≤ ρ := Int.emod_nonneg _ hPpos.ne'
  have hρ1 : ρ < P := Int.emod_lt_of_pos _ hPpos
  have hdiv := Int.mul_ediv_add_emod (-((i : ℤ) * N)) P
  rw [← hρ] at hdiv
  have key : ∀ r : ℕ, r ≤ la + lb → 1 ≤ r → ∀ δ : ℤ, 0 ≤ δ → δ ≤ 1 → P ∣ (r : ℤ) * N + δ →
      (ρ = N + δ ↔ i + 1 = r) := fun r hr hr1 δ hδ hδ1 hd => by
    obtain ⟨c, hc⟩ := hd
    constructor
    · intro h
      have hd' : P ∣ N * ((i : ℤ) + 1 - r) :=
        ⟨-((-((i : ℤ) * N)) / P) - c, by rw [h] at hdiv; linear_combination hdiv - hc⟩
      have := hco.dvd_of_dvd_mul_left hd'
      have := Int.eq_zero_of_abs_lt_dvd this (abs_lt.2 ⟨by omega, by omega⟩)
      omega
    · intro h
      rw [hρ, show -((i : ℤ) * N) = N + δ + P * (-c) by
        rw [show (i : ℤ) = r - 1 by omega]; linear_combination -hc,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have k0 := key (la + lb) le_rfl (by omega) 0 le_rfl zero_le_one
    ⟨N, by rw [hP]; push_cast; ring⟩
  have k1 := key la hlale hla 1 zero_le_one le_rfl ⟨a, by linarith⟩
  rw [add_zero] at k0
  constructor <;> simp only [descend, ← Bool.decide_or, decide_eq_decide] <;>
    rw [← hP, ← hN, ← hρ] <;> omega

/-- The rotation word in the window one wider. -/
theorem descend_one (ha : a ≤ la) (hb : b ≤ lb) (hlb : 0 < lb) (hdet : (a : ℤ) * lb - b * la = 1)
    (hlt : a + b + 1 < la + lb) :
    segment z x (descend (la + lb) (a + b) (a + b + 1)) 0 (la + lb) =
      christoffel z x la a * (christoffel z x lb b * x⁻¹ * z) := by
  obtain ⟨h1, h2⟩ := descend_split z x ha hb hdet
  have hfalse : descend (la + lb) (a + b) (a + b) (la + lb - 1) = false := by
    have h := descend_wider hdet hlt (i := la + lb - 1) (by omega)
    by_contra hcon
    rw [Bool.not_eq_false] at hcon
    simp only [descend, decide_eq_true_iff] at hcon
    rw [show (-(((la + lb - 1 : ℕ) : ℤ) * ((a + b : ℕ) : ℤ))) =
      ((a + b : ℕ) : ℤ) + ((la + lb : ℕ) : ℤ) * (-((a + b : ℕ) : ℤ)) by
      rw [Nat.cast_sub (show 1 ≤ la + lb by omega)]; push_cast; ring,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by omega)] at hcon
    exact lt_irrefl _ hcon
  rw [segment_add, Nat.zero_add]
  congr 1
  · rw [← h1]
    refine segment_congr fun i hi => ?_
    rw [(descend_wider hdet hlt (by omega)).1]
    simp
    omega
  · obtain ⟨n, rfl⟩ : ∃ n, lb = n + 1 := ⟨lb - 1, by omega⟩
    rw [show la + (n + 1) - 1 = la + n by omega] at hfalse
    rw [← h2, segment_eq_of_eq_off (e := descend (la + (n + 1)) (a + b) (a + b + 1))
      (f := descend (la + (n + 1)) (a + b) (a + b)) fun i hi => by
        rw [(descend_wider hdet hlt (by omega)).1]; simp; omega,
      (descend_wider hdet hlt (by omega)).1, hfalse]
    simp [letter, Nat.add_assoc]

/-- The rotation word in the window two wider. -/
theorem descend_two (ha : a ≤ la) (hb : b ≤ lb) (hlb : 0 < lb) (hla : 0 < la)
    (hdet : (a : ℤ) * lb - b * la = 1) (hlt : a + b + 1 < la + lb) :
    segment z x (descend (la + lb) (a + b) (a + b + 2)) 0 la = christoffel z x la a * x⁻¹ * z ∧
      segment z x (descend (la + lb) (a + b) (a + b + 2)) la lb =
        christoffel z x lb b * x⁻¹ * z := by
  obtain ⟨h1, h2⟩ := descend_split z x ha hb hdet
  have hfalse : ∀ i < la + lb, (i + 1 = la + lb ∨ i + 1 = la) →
      descend (la + lb) (a + b) (a + b) i = false := fun i hi hor => by
    have hPN : (a : ℤ) * ((la + lb : ℕ) : ℤ) - la * ((a + b : ℕ) : ℤ) = 1 := by
      push_cast; linarith
    by_contra hcon
    rw [Bool.not_eq_false] at hcon
    simp only [descend, decide_eq_true_iff] at hcon
    rcases hor with h | h
    · rw [show (-((i : ℤ) * ((a + b : ℕ) : ℤ))) =
        ((a + b : ℕ) : ℤ) + ((la + lb : ℕ) : ℤ) * (-((a + b : ℕ) : ℤ)) by
        rw [show (i : ℤ) = ((la + lb : ℕ) : ℤ) - 1 by omega]; ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by omega)] at hcon
      exact lt_irrefl _ hcon
    · rw [show (-((i : ℤ) * ((a + b : ℕ) : ℤ))) =
        ((a + b + 1 : ℕ) : ℤ) + ((la + lb : ℕ) : ℤ) * (-(a : ℤ)) by
        rw [show (i : ℤ) = (la : ℤ) - 1 by omega]; push_cast at hPN ⊢; linear_combination hPN,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by omega)] at hcon
      omega
  constructor
  · obtain ⟨n, rfl⟩ : ∃ n, la = n + 1 := ⟨la - 1, by omega⟩
    rw [← h1, segment_eq_of_eq_off (e := descend (n + 1 + lb) (a + b) (a + b + 2))
      (f := descend (n + 1 + lb) (a + b) (a + b)) fun i hi => by
        rw [(descend_wider hdet hlt (by omega)).2]; simp; omega,
      (descend_wider hdet hlt (by omega)).2, hfalse _ (by omega) (by omega)]
    simp [letter]
  · obtain ⟨n, rfl⟩ : ∃ n, lb = n + 1 := ⟨lb - 1, by omega⟩
    rw [← h2, segment_eq_of_eq_off (e := descend (la + (n + 1)) (a + b) (a + b + 2))
      (f := descend (la + (n + 1)) (a + b) (a + b)) fun i hi => by
        rw [(descend_wider hdet hlt (by omega)).2]; simp; omega,
      (descend_wider hdet hlt (by omega)).2, hfalse _ (by omega) (by omega)]
    simp [letter, Nat.add_assoc]

/-- The rotation by `q` is the descent by `D` for `q + D ≡ 0`. -/
theorem hit_eq_descend {p q D w : ℕ} (h : p ∣ q + D) (i : ℕ) :
    hit p q w i = descend p D w i := by
  obtain ⟨c, hc⟩ := h
  rw [hit, descend, decide_eq_decide, ← @Nat.cast_lt ℤ, Int.natCast_emod, Nat.cast_mul,
    show -((i : ℤ) * D) = (i : ℤ) * q + p * (-(i * c)) by
      rw [show (D : ℤ) = p * c - q by omega]; ring,
    Int.add_mul_emod_self_left]

end FarFloer.BergeWords
