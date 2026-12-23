import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Positive functions on rational arcs of the circle

Two integer vectors span an arc of the circle: the vector `(a, b)` stands for the point of the
circle at twice its angle from the second axis.  Along the arc the cosine and the sine are quotients
of polynomials with integer coefficients in a parameter `u ≥ 0`.  An integer polynomial is positive
there if its coefficients are, and these are the digits of one large value as soon as they are
small, so that a single number decides.

## Main definitions and results

* `Clasper.RationalArcs.Sized`: integer polynomials with a bound for their coefficients.
* `Clasper.RationalArcs.Sized.eval_pos`: positivity from one value.
* `Clasper.RationalArcs.arcPoint`, `Clasper.RationalArcs.Covers`: the arcs.
* `Clasper.RationalArcs.exists_covers`: vectors that go around half a turn give arcs which cover
  the circle.
-/

open Polynomial

noncomputable section

namespace Clasper.RationalArcs

/-! ### Polynomials with small coefficients -/

/-- An integer polynomial with a bound for the sum of the absolute values of its coefficients. -/
structure Sized where
  /-- The polynomial. -/
  poly : ℤ[X]
  /-- The bound. -/
  size : ℕ
  exists_major : ∃ q : ℤ[X], (∀ k, |poly.coeff k| ≤ q.coeff k) ∧ q.eval 1 ≤ size

namespace Sized

private theorem eval_one_nonneg {p q : ℤ[X]} (h : ∀ k, |p.coeff k| ≤ q.coeff k) :
    0 ≤ q.eval 1 := by
  rw [eval_eq_sum_range]
  exact Finset.sum_nonneg fun k _ => by simpa using (abs_nonneg _).trans (h k)

instance : Add Sized where
  add P Q := ⟨P.poly + Q.poly, P.size + Q.size, by
    obtain ⟨p, hp, hp'⟩ := P.exists_major
    obtain ⟨q, hq, hq'⟩ := Q.exists_major
    refine ⟨p + q, fun k => ?_, by rw [eval_add]; push_cast; exact add_le_add hp' hq'⟩
    rw [coeff_add, coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (hp k) (hq k))⟩

instance : Sub Sized where
  sub P Q := ⟨P.poly - Q.poly, P.size + Q.size, by
    obtain ⟨p, hp, hp'⟩ := P.exists_major
    obtain ⟨q, hq, hq'⟩ := Q.exists_major
    refine ⟨p + q, fun k => ?_, by rw [eval_add]; push_cast; exact add_le_add hp' hq'⟩
    rw [coeff_sub, coeff_add]
    exact (abs_sub _ _).trans (add_le_add (hp k) (hq k))⟩

instance : Mul Sized where
  mul P Q := ⟨P.poly * Q.poly, P.size * Q.size, by
    obtain ⟨p, hp, hp'⟩ := P.exists_major
    obtain ⟨q, hq, hq'⟩ := Q.exists_major
    refine ⟨p * q, fun k => ?_, ?_⟩
    · rw [coeff_mul, coeff_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hp _) (hq _) (abs_nonneg _) ((abs_nonneg _).trans (hp _))
    · rw [eval_mul]
      push_cast
      exact mul_le_mul hp' hq' (eval_one_nonneg hq) (Int.natCast_nonneg _)⟩

instance : IntCast Sized where
  intCast a := ⟨C a, a.natAbs, C |a|, fun k => by
    rw [coeff_C, coeff_C]
    split_ifs <;> simp, by simp⟩

/-- The polynomial `X`. -/
def X : Sized := ⟨Polynomial.X, 1, Polynomial.X, fun k => by
  rw [coeff_X]
  split_ifs <;> simp, by simp⟩

variable {S : Type*} [CommRing S]

/-- The value of the polynomial at a point. -/
def eval (x : S) (P : Sized) : S := P.poly.eval₂ (Int.castRingHom S) x

variable (x : S) (P Q : Sized)

@[simp] theorem eval_add : (P + Q).eval x = P.eval x + Q.eval x := eval₂_add _ _
@[simp] theorem eval_sub : (P - Q).eval x = P.eval x - Q.eval x := eval₂_sub _
@[simp] theorem eval_mul : (P * Q).eval x = P.eval x * Q.eval x := eval₂_mul _ _
@[simp] theorem eval_intCast (a : ℤ) : (a : Sized).eval x = a := eval₂_C _ _
@[simp] theorem eval_X : X.eval x = x := eval₂_X _ _

/-- The leading bits of nine digits in base `2 ^ 200`. -/
def leadingBits : ℕ := 2 ^ 199 * (((2 ^ 200) ^ 9 - 1) / (2 ^ 200 - 1))

/-- Whether an integer is positive, has at most nine digits in base `2 ^ 200`, all below `2 ^ 199`,
and a last digit other than zero. -/
def hasSmallDigits : ℤ → Bool
  | .ofNat n => n % 2 ^ 200 != 0 && n &&& leadingBits == 0 && n < (2 ^ 200) ^ 9
  | .negSucc _ => false

private theorem digit_lt {n : ℕ} (hm : n &&& leadingBits = 0) (hn : n < (2 ^ 200) ^ 9) (k : ℕ) :
    n / (2 ^ 200) ^ k % 2 ^ 200 < 2 ^ 199 := by
  rcases lt_or_ge k 9 with hk | hk
  · have hd : ∀ j < 9, leadingBits.testBit (200 * j + 199) = true := by decide +kernel
    have hb : (n &&& leadingBits).testBit (200 * k + 199) = false := by rw [hm, Nat.zero_testBit]
    rw [Nat.testBit_and, hd k hk, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq, pow_add,
      pow_mul, ← Nat.div_div_eq_div_mul, decide_eq_false_iff_not] at hb
    omega
  · rw [Nat.div_eq_of_lt (hn.trans_le (Nat.pow_le_pow_right (by positivity) hk))]
    norm_num

/-- Small coefficients are the digits of the value. -/
private theorem coeff_eq_digit {p : ℤ[X]} (hp : ∀ k, |p.coeff k| < 2 ^ 199) {n : ℕ}
    (hn : p.eval (2 ^ 200) = n) (hd : ∀ k, n / (2 ^ 200) ^ k % 2 ^ 200 < 2 ^ 199) (k : ℕ) :
    p.coeff k = (n / (2 ^ 200) ^ k % 2 ^ 200 : ℕ) := by
  have key : ∀ {p : ℤ[X]} {n : ℕ}, |p.coeff 0| < 2 ^ 199 → p.eval (2 ^ 200) = n →
      n % 2 ^ 200 < 2 ^ 199 →
      p.coeff 0 = (n % 2 ^ 200 : ℕ) ∧ p.divX.eval (2 ^ 200) = (n / 2 ^ 200 : ℕ) := by
    intro p n hp hn hd
    have h := congrArg (Polynomial.eval (2 ^ 200)) p.divX_mul_X_add
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, eval_C, hn] at h
    have := abs_lt.1 hp
    constructor <;> omega
  induction k generalizing p n with
  | zero => simpa using (key (hp 0) hn (by simpa using hd 0)).1
  | succ k ih =>
    have hdiv : ∀ j, n / (2 ^ 200) ^ (j + 1) = n / 2 ^ 200 / (2 ^ 200) ^ j := fun j => by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [← coeff_divX, hdiv]
    exact ih (fun j => by rw [coeff_divX]; exact hp _) (key (hp 0) hn (by simpa using hd 0)).2
      fun j => by rw [← hdiv]; exact hd _

/-- A polynomial is positive from `0` on if one value has small digits. -/
theorem eval_pos {P : Sized} (hP : P.size < 2 ^ 199)
    (h : hasSmallDigits (P.eval (2 ^ 200 : ℤ)) = true) {u : ℝ} (hu : 0 ≤ u) : 0 < P.eval u := by
  obtain ⟨q, hq, hq'⟩ := P.exists_major
  have hp : ∀ k, |P.poly.coeff k| < 2 ^ 199 := fun k => by
    have h0 : ∀ j, 0 ≤ q.coeff j := fun j => (abs_nonneg _).trans (hq j)
    refine (hq k).trans_lt (lt_of_le_of_lt ?_ (hq'.trans_lt (by exact_mod_cast hP)))
    rcases le_or_gt k q.natDegree with hk | hk
    · rw [eval_eq_sum_range]
      simpa using Finset.single_le_sum (f := fun j => q.coeff j * 1 ^ j)
        (fun j _ => by simpa using h0 j) (Finset.mem_range_succ_iff.2 hk)
    · rw [coeff_eq_zero_of_natDegree_lt hk]
      exact eval_one_nonneg hq
  match hn : P.eval (2 ^ 200 : ℤ), h with
  | .ofNat n, h =>
    simp only [hasSmallDigits, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
    have hc := coeff_eq_digit hp (n := n) hn (digit_lt h.1.2 h.2)
    rw [eval, eval₂_eq_sum_range]
    simp only [hc, eq_intCast, Int.cast_natCast]
    refine Finset.sum_pos' (fun k _ => by positivity) ⟨0, by simp, ?_⟩
    rw [pow_zero, pow_zero, Nat.div_one, mul_one]
    exact_mod_cast Nat.pos_of_ne_zero h.1.1

/-- The test for a polynomial and its value at `2 ^ 200`. -/
def isPositive (P : Sized) (n : ℤ) : Bool := P.size < 2 ^ 199 && hasSmallDigits n

theorem eval_pos_of_isPositive {P : Sized} {n : ℤ} (h : isPositive P n = true)
    (hn : P.eval (2 ^ 200 : ℤ) = n) {u : ℝ} (hu : 0 ≤ u) : 0 < P.eval u := by
  simp only [isPositive, Bool.and_eq_true, decide_eq_true_eq] at h
  exact eval_pos h.1 (hn ▸ h.2) hu

end Sized

/-! ### Arcs -/

/-- A point of the circle: its cosine and its sine, multiplied by a denominator. -/
structure ArcPoint (R : Type*) where
  /-- The cosine times the denominator. -/
  c : R
  /-- The sine times the denominator. -/
  s : R
  /-- The denominator. -/
  d : R

/-- The point of the circle at twice the angle of the vector `v + u w` from the second axis. -/
def arcPoint {R : Type*} [Add R] [Sub R] [Mul R] [IntCast R] (v w : ℤ × ℤ) (u : R) : ArcPoint R :=
  let a : R := v.1 + w.1 * u
  let b : R := v.2 + w.2 * u
  ⟨b * b - a * a, (2 : ℤ) * (a * b), a * a + b * b⟩

/-- A point of the circle lies on the arc from the vector `v` to the vector `w`. -/
def Covers (v w : ℤ × ℤ) (p : ℝ × ℝ) : Prop :=
  ∃ u : ℝ, 0 ≤ u ∧ 0 < (arcPoint v w u).d ∧
    (arcPoint v w u).c = (arcPoint v w u).d * p.1 ∧ (arcPoint v w u).s = (arcPoint v w u).d * p.2

/-- A multiple of a vector stands for the same point. -/
private theorem covers_of_eq {v w : ℤ × ℤ} {p : ℝ × ℝ} {u l a b : ℝ} (hu : 0 ≤ u) (hl : l ≠ 0)
    (ha : v.1 + w.1 * u = l * a) (hb : v.2 + w.2 * u = l * b) (hd : 0 < a * a + b * b)
    (hc : b * b - a * a = (a * a + b * b) * p.1) (hs : 2 * (a * b) = (a * a + b * b) * p.2) :
    Covers v w p := by
  refine ⟨u, hu, ?_, ?_, ?_⟩ <;> simp only [arcPoint, ha, hb]
  · nlinarith [mul_pos (pow_pos (sq_pos_of_ne_zero hl) 1) hd]
  · linear_combination l ^ 2 * hc
  · push_cast
    linear_combination l ^ 2 * hs

/-- The determinant of two vectors, positive if the second has the larger angle. -/
def det (v w : ℤ × ℤ) : ℤ := w.1 * v.2 - v.1 * w.2

theorem arcPoint_d_pos {v w : ℤ × ℤ} (h : 0 < det v w) (u : ℝ) : 0 < (arcPoint v w u).d := by
  have hdet : (0 : ℝ) < w.1 * v.2 - v.1 * w.2 := by exact_mod_cast h
  simp only [arcPoint]
  by_contra! h0
  have h1 : v.1 + w.1 * u = 0 := by nlinarith [mul_self_nonneg (v.2 + w.2 * u)]
  have h2 : v.2 + w.2 * u = 0 := by nlinarith [mul_self_nonneg (v.1 + w.1 * u)]
  exact hdet.ne' (by linear_combination (w.1 : ℝ) * h2 - (w.2 : ℝ) * h1)

/-- The speed of the point of an arc. -/
theorem exists_hasDerivAt_arcPoint {v w : ℤ × ℤ} (h : 0 < det v w) (u : ℝ) :
    ∃ ω : ℝ, 0 < ω ∧
      HasDerivAt (fun u : ℝ => (arcPoint v w u).c / (arcPoint v w u).d)
        (-(ω * ((arcPoint v w u).s / (arcPoint v w u).d))) u ∧
      HasDerivAt (fun u : ℝ => (arcPoint v w u).s / (arcPoint v w u).d)
        (ω * ((arcPoint v w u).c / (arcPoint v w u).d)) u := by
  have hdet : (0 : ℝ) < w.1 * v.2 - v.1 * w.2 := by exact_mod_cast h
  have hd := arcPoint_d_pos h u
  have ha : HasDerivAt (fun u : ℝ => v.1 + w.1 * u) w.1 u := by
    simpa using ((hasDerivAt_id u).const_mul (w.1 : ℝ)).const_add (v.1 : ℝ)
  have hb : HasDerivAt (fun u : ℝ => v.2 + w.2 * u) w.2 u := by
    simpa using ((hasDerivAt_id u).const_mul (w.2 : ℝ)).const_add (v.2 : ℝ)
  refine ⟨2 * (w.1 * v.2 - v.1 * w.2) / (arcPoint v w u).d, by positivity,
    (((hb.mul hb).sub (ha.mul ha)).div ((ha.mul ha).add (hb.mul hb)) hd.ne').congr_deriv ?_,
    (((ha.mul hb).const_mul ((2 : ℤ) : ℝ)).div ((ha.mul ha).add (hb.mul hb)) hd.ne').congr_deriv
      ?_⟩
  all_goals
    have := hd.ne'
    simp only [arcPoint, Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at this ⊢
    push_cast
    field_simp
    ring

/-- Vectors that go around half a turn give arcs which cover the circle. -/
theorem exists_covers {v : ℕ → ℤ × ℤ} {n : ℕ} (h0 : v 0 = (0, 1)) (hn : v n = (0, -1))
    (hv : ∀ i < n, 0 < det (v i) (v (i + 1))) {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 = 1) :
    ∃ i < n, Covers (v i) (v (i + 1)) p := by
  obtain ⟨c, s⟩ := p
  dsimp only at hp
  rcases (show c ≤ 1 by nlinarith [sq_nonneg s]).lt_or_eq with hc | rfl
  · -- the vector `(1 - c, s)` stands for the point
    obtain ⟨i, hi, h1, h2⟩ : ∃ i < n, 0 ≤ (1 - c) * (v i).2 - (v i).1 * s ∧
        0 < (v (i + 1)).1 * s - (1 - c) * (v (i + 1)).2 := by
      by_contra! hcon
      have : ∀ i ≤ n, 0 ≤ (1 - c) * (v i).2 - (v i).1 * s := fun i => by
        induction i with
        | zero => simp [h0, hc.le]
        | succ i ih => exact fun hi => by linarith [hcon i hi (ih (by omega))]
      simpa [hn, hc.not_ge] using this n le_rfl
    obtain ⟨x, hx⟩ : ∃ x, x = (1 - c) * (v i).2 - (v i).1 * s := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = (v (i + 1)).1 * s - (1 - c) * (v (i + 1)).2 := ⟨_, rfl⟩
    rw [← hx] at h1
    rw [← hy] at h2
    have hd : (0 : ℝ) < (v (i + 1)).1 * (v i).2 - (v i).1 * (v (i + 1)).2 := by
      exact_mod_cast hv i hi
    refine ⟨i, hi, covers_of_eq (a := 1 - c) (b := s) (div_nonneg h1 h2.le) (div_pos hd h2).ne' ?_
      ?_ (by nlinarith [sq_nonneg s]) ?_ ?_⟩
    · field_simp
      rw [hx, hy]
      ring
    · field_simp
      rw [hx, hy]
      ring
    · linear_combination (1 - c) * hp
    · linear_combination -s * hp
  · have hs : s = 0 := by nlinarith
    have : n ≠ 0 := by
      rintro rfl
      simp [h0] at hn
    refine ⟨0, by omega, covers_of_eq (u := 0) (l := 1) (a := 0) (b := 1) le_rfl one_ne_zero ?_ ?_
      ?_ ?_ ?_⟩ <;> simp [h0, hs]

/-- Whether the arc from `v` to `w` lies on that from `v'` to `w'`. -/
def within (v w v' w' : ℤ × ℤ) : Bool :=
  det v w' * det v' w' != 0 && 0 ≤ det v w' * det v' v && 0 ≤ det v w' * det w w' &&
    0 ≤ det v w' * det v' w

theorem Covers.of_within {v w v' w' : ℤ × ℤ} {p : ℝ × ℝ} (h : Covers v w p)
    (hw : within v w v' w' = true) : Covers v' w' p := by
  obtain ⟨u, hu, hd, hc, hs⟩ := h
  simp only [within, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hw
  have h1' : (0 : ℝ) ≤ det v w' * det v' v := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ det v w' * det w w' := by exact_mod_cast h2
  have h3' : (0 : ℝ) ≤ det v w' * det v' w := by exact_mod_cast h3
  obtain ⟨hn, hn'⟩ : (det v w' : ℝ) ≠ 0 ∧ (det v' w' : ℝ) ≠ 0 := by
    constructor <;> exact_mod_cast fun h => h0 (by simp [h])
  have hm : 0 < det v w' * (det v w' + u * det w w' : ℝ) := by
    nlinarith [mul_self_pos.2 hn, mul_nonneg hu h2']
  have hm0 := right_ne_zero_of_mul hm.ne'
  refine covers_of_eq (u := (det v' v + u * det v' w) / (det v w' + u * det w w'))
    (l := det v' w' / (det v w' + u * det w w')) ?_ (div_ne_zero hn' hm0) ?_ ?_ hd ?_ ?_
  · rw [← mul_div_mul_left _ _ hn]
    exact div_nonneg (by nlinarith [mul_nonneg hu h3']) hm.le
  · field_simp
    simp only [det]
    push_cast
    ring
  · field_simp
    simp only [det]
    push_cast
    ring
  · exact hc
  · exact_mod_cast hs

end Clasper.RationalArcs
