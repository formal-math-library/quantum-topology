/-
The least squares of characteristic covectors of a linear lattice in their classes.
-/
import Canon.Lemmas.FloerApplications.LensSpace.ChainSquare
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Qify

/-!
# Least squares of characteristic covectors of a linear lattice

For a string with numerator `p`, denominator `q` and tail of denominator `r`, the least square of a
characteristic covector whose first pairing is `N` modulo `2 p` is `N² / (p q)` plus that of the
tail at `N + p + r`, for every representative with `|N| ≤ p + q - 1`.  Hence it grows linearly
along the steps of `2 q`.  This is the recursion for the correction terms of lens spaces.

## Main results

* `FarFloer.LensSpace.isLeast_covectorSquare`: the least square in a class.
* `FarFloer.LensSpace.leastSquare_add_two_den`: the difference along a step of `2 q`.
-/

open Finset Greene

noncomputable section

namespace FarFloer.LensSpace

/-- The representative in `[1 - p - q, p - q + 1)` of a class modulo `2 p`. -/
def classRep (p q N : ℤ) : ℤ :=
  (N + (p + q - 1)) % (2 * p) - (p + q - 1)

/-- The recursion for the least square of a characteristic covector in a class. -/
def leastSquare : List ℤ → ℤ → ℚ
  | [], _ => 0
  | a :: t, N => (classRep (num (a :: t)) (num t) N : ℚ) ^ 2 / (num (a :: t) * num t) +
      leastSquare t (classRep (num (a :: t)) (num t) N + num (a :: t) + den t)

/-- The square at a given representative. -/
def leastTerm (a : ℤ) (t : List ℤ) (N : ℤ) : ℚ :=
  (N : ℚ) ^ 2 / (num (a :: t) * num t) + leastSquare t (N + num (a :: t) + den t)

/-- A class is unchanged by `2 p`. -/
theorem classRep_add_mul (p q N k : ℤ) : classRep p q (N + 2 * p * k) = classRep p q N := by
  rw [classRep, classRep, show N + 2 * p * k + (p + q - 1) = N + (p + q - 1) + 2 * p * k by ring,
    Int.add_mul_emod_self_left]

/-- The least square depends only on the class modulo `2 p`. -/
theorem leastSquare_add_mul : ∀ (l : List ℤ) (N k : ℤ),
    leastSquare l (N + 2 * num l * k) = leastSquare l N
  | [], _, _ => rfl
  | a :: t, N, k => by simp only [leastSquare, classRep_add_mul]

/-- The square at the representative in the class. -/
theorem leastSquare_cons (a : ℤ) (t : List ℤ) (N : ℤ) :
    leastSquare (a :: t) N = leastTerm a t (classRep (num (a :: t)) (num t) N) := rfl

/-- The representative is congruent to the class and lies in the range. -/
theorem exists_classRep_eq {p : ℤ} (hp : 0 < p) (q N : ℤ) :
    (∃ k, classRep p q N = N + 2 * p * k) ∧ 1 - p - q ≤ classRep p q N ∧
      classRep p q N ≤ p - q := by
  have h0 := Int.emod_nonneg (N + (p + q - 1)) (show (2 * p : ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (N + (p + q - 1)) (show (0 : ℤ) < 2 * p by omega)
  refine ⟨⟨-((N + (p + q - 1)) / (2 * p)), ?_⟩, by unfold classRep; omega,
    by unfold classRep; omega⟩
  rw [classRep, Int.emod_def]
  ring

/-- The difference of the least square of a string along steps of twice its denominator. -/
def LinearSteps (l : List ℤ) : Prop :=
  ∀ N : ℤ, Even (N + num l + den l + 1) → |N + den l| ≤ num l - 1 →
    leastSquare l (N + 2 * den l) - leastSquare l N = 4 * (N + den l : ℚ) / num l

/-- The numerators of a nonempty string with entries at least two. -/
theorem num_tail_bounds {a : ℤ} {t : List ℤ} (hl : ∀ b ∈ a :: t, (2 : ℤ) ≤ b) :
    0 < num t ∧ num t < num (a :: t) ∧ 0 ≤ den t ∧ den t < num t := by
  have ht : ∀ b ∈ t, (2 : ℤ) ≤ b := fun b hb => hl b (List.mem_cons_of_mem a hb)
  have h := den_nonneg_and_lt_num (a :: t) hl
  rw [den_cons] at h
  exact ⟨num_pos t ht, h.2, den_nonneg_and_lt_num t ht⟩

/-- **One step of `2 p` between representatives.** -/
theorem exists_leastTerm_step {a : ℤ} {t : List ℤ} (hl : ∀ b ∈ a :: t, (2 : ℤ) ≤ b)
    (hC : LinearSteps t) {N : ℤ} (hN : Even (N + num (a :: t) + num t + 1)) :
    ∃ y m : ℤ, |y| ≤ num t - 1 ∧ N + num (a :: t) = y + 2 * num t * m ∧
      leastTerm a t (N + 2 * num (a :: t)) - leastTerm a t N = 8 * (m : ℚ) := by
  obtain ⟨hq, hqp, hr, hrq⟩ := num_tail_bounds hl
  obtain ⟨p, rfl⟩ : ∃ p, num (a :: t) = p := ⟨_, rfl⟩
  have hpr : num (a :: t) = a * num t - den t := num_cons a t
  set q := num t with hqdef
  set r := den t with hrdef
  set u := N + num (a :: t) + q - 1 with hu
  set y := u % (2 * q) - (q - 1) with hy
  set m := u / (2 * q) with hm
  have h0 := Int.emod_nonneg u (show (2 * q : ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos u (show (0 : ℤ) < 2 * q by omega)
  have hdiv := Int.mul_ediv_add_emod u (2 * q)
  have heq : N + num (a :: t) = y + 2 * q * m := by rw [hy, hm]; omega
  have hyq : y ≠ q := by
    intro h
    obtain ⟨j, hj⟩ := hN
    have h3 : (0 : ℤ) = 2 * (q * m + q - j) + 1 := by
      linear_combination heq + h - hj
    omega
  have hya : |y| ≤ q - 1 := abs_le.2 ⟨by omega, by omega⟩
  refine ⟨y, m, hya, heq, ?_⟩
  have e1 : N + num (a :: t) + r = (y + r) + 2 * q * m := by omega
  have e2 : N + 2 * num (a :: t) + num (a :: t) + r = (y - r) + 2 * q * (m + a) := by
    linear_combination heq + 2 * hpr
  have hC' := hC (y - r) (by
    obtain ⟨j, hj⟩ := hN
    exact ⟨j - q * m, by linear_combination hj - heq⟩) (by rw [show y - r + den t = y by omega]; exact hya)
  rw [show y - r + 2 * den t = y + r by ring] at hC'
  push_cast at hC'
  simp only [leastTerm]
  rw [← hrdef, ← hqdef, e1, e2, hqdef, leastSquare_add_mul, leastSquare_add_mul, ← hqdef]
  have hp' : (num (a :: t) : ℚ) ≠ 0 := by exact_mod_cast (hq.trans hqp).ne'
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have heq' : (N : ℚ) + num (a :: t) = y + 2 * q * m := by exact_mod_cast heq
  rw [← hrdef, ← hqdef, show ((y : ℚ) - r + r) = y by ring] at hC'
  rw [eq_add_of_sub_eq hC']
  push_cast
  field_simp
  linear_combination 4 * (num (a :: t) : ℚ) * heq'

/-- A representative in the range is least among those of its class. -/
theorem leastTerm_le_of_mem_range {a : ℤ} {t : List ℤ} (hl : ∀ b ∈ a :: t, (2 : ℤ) ≤ b)
    (hC : LinearSteps t) {N : ℤ} (hN : Even (N + num (a :: t) + num t + 1))
    (hr : |N| ≤ num (a :: t) + num t - 1) (k : ℤ) :
    leastTerm a t N ≤ leastTerm a t (N + 2 * num (a :: t) * k) := by
  obtain ⟨hq, hqp, -, -⟩ := num_tail_bounds hl
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  have hpar : ∀ j : ℤ, Even (N + 2 * num (a :: t) * j + num (a :: t) + num t + 1) := fun j => by
    obtain ⟨i, hi⟩ := hN
    exact ⟨i + num (a :: t) * j, by linear_combination hi⟩
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    refine ih.trans ?_
    obtain ⟨y, m, hy, hm, hd⟩ := exists_leastTerm_step hl hC (hpar i)
    rw [show N + 2 * num (a :: t) * (i : ℤ) + 2 * num (a :: t) =
      N + 2 * num (a :: t) * ((i : ℤ) + 1) by ring] at hd
    have hm0 : 0 ≤ m := by
      by_contra hm0
      push Not at hm0
      have h1 := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (show (0 : ℤ) ≤ 2 * num t by omega)
      have h2 : 0 ≤ 2 * num (a :: t) * (i : ℤ) := mul_nonneg (by omega) (Int.natCast_nonneg i)
      have := (abs_le.1 hy).2
      linarith
    have : (0 : ℚ) ≤ m := by exact_mod_cast hm0
    linarith
  | pred i ih =>
    refine ih.trans ?_
    obtain ⟨y, m, hy, hm, hd⟩ := exists_leastTerm_step hl hC (hpar (-(i : ℤ) - 1))
    rw [show N + 2 * num (a :: t) * (-(i : ℤ) - 1) + 2 * num (a :: t) =
      N + 2 * num (a :: t) * (-(i : ℤ)) by ring] at hd
    have hm0 : m ≤ 0 := by
      by_contra hm0
      push Not at hm0
      have h1 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ m by omega)
        (show (0 : ℤ) ≤ 2 * num t by omega)
      have h2 : 0 ≤ 2 * num (a :: t) * (i : ℤ) := mul_nonneg (by omega) (Int.natCast_nonneg i)
      have := (abs_le.1 hy).1
      linarith
    have : (m : ℚ) ≤ 0 := by exact_mod_cast hm0
    linarith

/-- The parity of the representative of a class. -/
theorem even_classRep_add {p : ℤ} (hp : 0 < p) {q N : ℤ} (h : Even (N + p + q + 1)) :
    Even (classRep p q N + p + q + 1) := by
  obtain ⟨⟨k, hk⟩, -⟩ := exists_classRep_eq hp q N
  obtain ⟨i, hi⟩ := h
  exact ⟨i + p * k, by rw [hk]; linear_combination hi⟩

/-- The least square is at most the square at every representative. -/
theorem leastSquare_le_leastTerm {a : ℤ} {t : List ℤ} (hl : ∀ b ∈ a :: t, (2 : ℤ) ≤ b)
    (hC : LinearSteps t) {N : ℤ} (hN : Even (N + num (a :: t) + num t + 1)) :
    leastSquare (a :: t) N ≤ leastTerm a t N := by
  obtain ⟨hq, hqp, -, -⟩ := num_tail_bounds hl
  obtain ⟨⟨k, hk⟩, h1, h2⟩ := exists_classRep_eq (hq.trans hqp) (num t) N
  rw [leastSquare_cons]
  refine (leastTerm_le_of_mem_range hl hC (even_classRep_add (hq.trans hqp) hN)
    (abs_le.2 ⟨by omega, by omega⟩) (-k)).trans (le_of_eq (congrArg _ ?_))
  rw [hk]
  ring

/-- Every representative in the range gives the least square. -/
theorem leastSquare_eq_leastTerm {a : ℤ} {t : List ℤ} (hl : ∀ b ∈ a :: t, (2 : ℤ) ≤ b)
    (hC : LinearSteps t) {N : ℤ} (hN : Even (N + num (a :: t) + num t + 1))
    (hr : |N| ≤ num (a :: t) + num t - 1) : leastSquare (a :: t) N = leastTerm a t N := by
  obtain ⟨hq, hqp, -, -⟩ := num_tail_bounds hl
  obtain ⟨⟨k, hk⟩, -⟩ := exists_classRep_eq (hq.trans hqp) (num t) N
  refine le_antisymm (leastSquare_le_leastTerm hl hC hN) ?_
  rw [leastSquare_cons, hk]
  exact leastTerm_le_of_mem_range hl hC hN hr k

/-- **The difference along a step of twice the denominator.** -/
theorem linearSteps : ∀ l : List ℤ, (∀ b ∈ l, (2 : ℤ) ≤ b) → LinearSteps l
  | [], _ => fun N _ hN => by
    have : N = 0 := by simpa using hN
    simp [leastSquare, this]
  | a :: t, hl => fun N hpar hN => by
    have hC := linearSteps t fun b hb => hl b (List.mem_cons_of_mem a hb)
    obtain ⟨hq, hqp, -, -⟩ := num_tail_bounds hl
    rw [den_cons] at hpar hN ⊢
    obtain ⟨h1, h2⟩ := abs_le.1 hN
    have hpar' : Even (N + 2 * num t + num (a :: t) + num t + 1) := by
      obtain ⟨i, hi⟩ := hpar
      exact ⟨i + num t, by linear_combination hi⟩
    rw [leastSquare_eq_leastTerm hl hC hpar (abs_le.2 ⟨by omega, by omega⟩),
      leastSquare_eq_leastTerm hl hC hpar' (abs_le.2 ⟨by omega, by omega⟩)]
    simp only [leastTerm]
    rw [show N + 2 * num t + num (a :: t) + den t = N + num (a :: t) + den t + 2 * num t * 1 by
      ring, leastSquare_add_mul]
    have hp' : (num (a :: t) : ℚ) ≠ 0 := by exact_mod_cast (hq.trans hqp).ne'
    have hq' : (num t : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    field_simp
    ring

/-- The difference of the least squares along a step of `2 q`, for `|N + q| ≤ p - 1`. -/
theorem leastSquare_add_two_den {l : List ℤ} (hl : ∀ b ∈ l, (2 : ℤ) ≤ b) {N : ℤ}
    (hN : Even (N + num l + den l + 1)) (hr : |N + den l| ≤ num l - 1) :
    leastSquare l (N + 2 * den l) - leastSquare l N = 4 * (N + den l : ℚ) / num l :=
  linearSteps l hl N hN hr

/-- The least square is at most the square of a characteristic covector of the class. -/
theorem leastSquare_le_covectorSquare : ∀ (l : List ℤ) (_ : ∀ b ∈ l, (2 : ℤ) ≤ b)
    (ξ : Fin l.length → ℤ), IsCharCovector l ξ →
    leastSquare l (firstPairing l ξ) ≤ covectorSquare l ξ
  | [], _, ξ, _ => by simp [leastSquare]
  | a :: t, hl, ξ, h => by
    obtain ⟨x, ξ, rfl⟩ : ∃ x ξ', ξ = Fin.cons x ξ' :=
      ⟨ξ 0, Fin.tail ξ, (Fin.cons_self_tail ξ).symm⟩
    have ht : ∀ b ∈ t, (2 : ℤ) ≤ b := fun b hb => hl b (List.mem_cons_of_mem a hb)
    obtain ⟨hq, hqp, -, -⟩ := num_tail_bounds hl
    have h' : IsCharCovector t ξ := fun i => by
      have := h i.succ
      simp at this
      exact this
    obtain ⟨m, hm⟩ : Even (x + a) := by
      have := h 0
      simp at this
      exact this
    have hpar := even_firstPairing_add (a :: t) _ h
    rw [den_cons] at hpar
    have e : firstPairing (a :: t) (Fin.cons x ξ) + num (a :: t) + den t =
        firstPairing t ξ + 2 * num t * m := by
      rw [firstPairing_cons, num_cons]
      linear_combination num t * hm
    refine (leastSquare_le_leastTerm hl (linearSteps t ht) hpar).trans ?_
    rw [covectorSquare_cons a t (hq.trans hqp).ne' hq.ne', leastTerm, e, leastSquare_add_mul]
    exact add_le_add_right (leastSquare_le_covectorSquare t ht ξ h') _

/-- The least square is attained in every class of the right parity. -/
theorem exists_covectorSquare_eq : ∀ (l : List ℤ) (_ : ∀ b ∈ l, (2 : ℤ) ≤ b) (N : ℤ),
    Even (N + num l + den l + 1) → ∃ ξ : Fin l.length → ℤ, IsCharCovector l ξ ∧
      2 * num l ∣ firstPairing l ξ - N ∧ covectorSquare l ξ = leastSquare l N
  | [], _, N, hN => by
    refine ⟨fun i => i.elim0, fun i => i.elim0, ?_, by simp [leastSquare]⟩
    obtain ⟨i, hi⟩ := hN
    simp only [num_nil, den_nil, add_zero] at hi
    exact ⟨1 - i, by simp; linarith⟩
  | a :: t, hl, N, hN => by
    have ht : ∀ b ∈ t, (2 : ℤ) ≤ b := fun b hb => hl b (List.mem_cons_of_mem a hb)
    obtain ⟨hq, hqp, -, -⟩ := num_tail_bounds hl
    rw [den_cons] at hN
    obtain ⟨⟨k, hk⟩, -⟩ := exists_classRep_eq (hq.trans hqp) (num t) N
    have hR := even_classRep_add (hq.trans hqp) hN
    set R := classRep (num (a :: t)) (num t) N with hRdef
    obtain ⟨ξ, hξ, ⟨j, hj⟩, hs⟩ := exists_covectorSquare_eq t ht (R + num (a :: t) + den t) (by
      obtain ⟨i, hi⟩ := hR
      exact ⟨i + den t, by linear_combination hi⟩)
    have e : firstPairing (a :: t) (Fin.cons (-a - 2 * j) ξ) = R := by
      rw [firstPairing_cons]
      linear_combination hj + num_cons a t
    refine ⟨Fin.cons (-a - 2 * j) ξ, fun i => ?_, ⟨k, by rw [e]; linear_combination hk⟩, ?_⟩
    · cases i using Fin.cases with
      | zero => exact ⟨-j, by simp; ring⟩
      | succ i => simpa using hξ i
    · rw [covectorSquare_cons a t (hq.trans hqp).ne' hq.ne', e, hs, leastSquare_cons, leastTerm,
        ← hRdef]

/-- **The least square of a characteristic covector in a class.** -/
theorem isLeast_covectorSquare {l : List ℤ} (hl : ∀ b ∈ l, (2 : ℤ) ≤ b) {N : ℤ}
    (hN : Even (N + num l + den l + 1)) :
    IsLeast {s | ∃ ξ : Fin l.length → ℤ, IsCharCovector l ξ ∧
      2 * num l ∣ firstPairing l ξ - N ∧ covectorSquare l ξ = s} (leastSquare l N) := by
  refine ⟨exists_covectorSquare_eq l hl N hN, ?_⟩
  rintro s ⟨ξ, hξ, ⟨k, hk⟩, rfl⟩
  have := leastSquare_le_covectorSquare l hl ξ hξ
  rwa [show firstPairing l ξ = N + 2 * num l * k by omega, leastSquare_add_mul] at this

end FarFloer.LensSpace
