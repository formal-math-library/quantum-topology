/-
The Jones polynomial of the closures of the words `coreWord a b` and `blockWord n` from four
values, by the skein relation at the two twist regions.
-/
import Canon.Lemmas.Braid.TrivialJonesWords
import Canon.Lemmas.ColoredJones.JonesSkein
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The skein relation at the two twist regions of the words with trivial Jones polynomial

The words `Braid.TrivialJones.coreWord a b = P σ₄ ^ a σ₅⁻¹ σ₄ ^ (-b) S` have two twist regions.
The coloured Jones polynomial `J a b` of the colour `2` of `coreWord a b` satisfies the skein
relation of the Jones polynomial in each of the two regions,
`T⁻⁴ J (a + 2) b - T⁴ J a b = (T⁻² - T²) J (a + 1) b` and
`T⁻⁴ J a b - T⁴ J a (b + 2) = (T⁻² - T²) J a (b + 1)`, so that it is determined by its four
values for `a, b ≤ 1`.  The function
`(T⁻⁴ + 1 + T⁴) T ^ (2 (a - b)) + (-1) ^ (a + b) T ^ (6 (a - b))` satisfies the same relations.
Hence, once the four values are those of this function, `J a b` is this function for all `a`
and `b`; it depends on `a - b` only, and for `b = a + 1` it is `T² + T⁻²`, the polynomial of the
unlink of two components.

## Main results

* `Braid.TrivialJones.eq_of_two_step`: two functions of two natural numbers with the same
  two-step relation in each variable agree if they agree where both variables are at most `1`.
* `Braid.TrivialJones.normalized_two_coreWord_left`,
  `Braid.TrivialJones.normalized_two_coreWord_right`: the skein relation in the two twist
  regions.
* `Braid.TrivialJones.normalized_two_coreWord`: the closed form of the polynomial of
  `coreWord a b`, from its four values for `a, b ≤ 1`.
* `Braid.TrivialJones.normalized_two_blockWord`: the polynomial of `blockWord n` is `T² + T⁻²`.
-/

open LaurentPolynomial

namespace Braid

namespace TrivialJones

/-- Two functions of two natural numbers that satisfy the same two-step linear relation in each
variable, with leading coefficients that can be cancelled, agree everywhere if they agree at the
four pairs with both entries at most `1`. -/
theorem eq_of_two_step {R : Type*} [CommRing R] {p q z : R} (hp : IsLeftRegular p)
    (hq : IsLeftRegular q) {J K : ℕ → ℕ → R}
    (hJ₁ : ∀ a b, p * J (a + 2) b - q * J a b = z * J (a + 1) b)
    (hJ₂ : ∀ a b, p * J a b - q * J a (b + 2) = z * J a (b + 1))
    (hK₁ : ∀ a b, p * K (a + 2) b - q * K a b = z * K (a + 1) b)
    (hK₂ : ∀ a b, p * K a b - q * K a (b + 2) = z * K a (b + 1))
    (h00 : J 0 0 = K 0 0) (h10 : J 1 0 = K 1 0) (h01 : J 0 1 = K 0 1) (h11 : J 1 1 = K 1 1)
    (a b : ℕ) : J a b = K a b := by
  -- the first variable, for the second variable at most `1`
  have hrow : ∀ b, J 0 b = K 0 b → J 1 b = K 1 b →
      ∀ a, J a b = K a b ∧ J (a + 1) b = K (a + 1) b := by
    intro b h0 h1 a
    induction a with
    | zero => exact ⟨h0, h1⟩
    | succ a ih =>
      refine ⟨ih.2, hp ?_⟩
      have e1 := hJ₁ a b
      have e2 := hK₁ a b
      rw [ih.1, ih.2] at e1
      change p * J (a + 2) b = p * K (a + 2) b
      linear_combination e1 - e2
  have hcol : ∀ a b, J a b = K a b ∧ J a (b + 1) = K a (b + 1) := by
    intro a b
    induction b with
    | zero => exact ⟨(hrow 0 h00 h10 a).1, (hrow 1 h01 h11 a).1⟩
    | succ b ih =>
      refine ⟨ih.2, hq ?_⟩
      have e1 := hJ₂ a b
      have e2 := hK₂ a b
      rw [ih.1, ih.2] at e1
      change q * J a (b + 2) = q * K a (b + 2)
      linear_combination e2 - e1
  exact (hcol a b).1

/-- A positive letter followed by its inverse can be left out of a braid word. -/
theorem mk_append_true_false {n : ℕ} (u w : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) :
    BraidGroup.mk n (FreeGroup.mk (u ++ (i, true) :: (i, false) :: w)) =
      BraidGroup.mk n (FreeGroup.mk (u ++ w)) :=
  congrArg (BraidGroup.mk n) (Quot.sound FreeGroup.Red.Step.not)

/-- A negative letter followed by its inverse can be left out of a braid word. -/
theorem mk_append_false_true {n : ℕ} (u w : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) :
    BraidGroup.mk n (FreeGroup.mk (u ++ (i, false) :: (i, true) :: w)) =
      BraidGroup.mk n (FreeGroup.mk (u ++ w)) :=
  congrArg (BraidGroup.mk n) (Quot.sound FreeGroup.Red.Step.not)

/-- **The skein relation in the first twist region**: the polynomials of the words with
`a + 2`, `a` and `a + 1` positive crossings there. -/
theorem normalized_two_coreWord_left (a b : ℕ) :
    T (-4) * ColoredJones.normalized 2 8 (coreWord (a + 2) b) -
        T 4 * ColoredJones.normalized 2 8 (coreWord a b) =
      (T (-2) - T 2) * ColoredJones.normalized 2 8 (coreWord (a + 1) b) := by
  have h := ColoredJones.normalized_two_skein 8 (headWord ++ List.replicate (a + 1) (4, true))
    ((5, false) :: (List.replicate b (4, false) ++ tailWord)) 4
  have e1 : headWord ++ List.replicate (a + 1) (4, true) ++
      (4, true) :: (5, false) :: (List.replicate b (4, false) ++ tailWord) =
      coreWord (a + 2) b := by
    simp [coreWord, List.replicate_succ']
  have e2 : headWord ++ List.replicate (a + 1) (4, true) ++
      (5, false) :: (List.replicate b (4, false) ++ tailWord) = coreWord (a + 1) b := by
    simp [coreWord]
  have e3 : ColoredJones.normalized 2 8 (headWord ++ List.replicate (a + 1) (4, true) ++
      (4, false) :: (5, false) :: (List.replicate b (4, false) ++ tailWord)) =
      ColoredJones.normalized 2 8 (coreWord a b) := by
    refine ColoredJones.normalized_congr 2 8 ?_
    have e : headWord ++ List.replicate (a + 1) (4, true) ++
        (4, false) :: (5, false) :: (List.replicate b (4, false) ++ tailWord) =
        (headWord ++ List.replicate a (4, true)) ++ (4, true) :: (4, false) ::
          ((5, false) :: (List.replicate b (4, false) ++ tailWord)) := by
      simp [List.replicate_succ']
    rw [e, mk_append_true_false]
    simp [coreWord]
  rw [e1, e2, e3] at h
  exact h

/-- **The skein relation in the second twist region**: the polynomials of the words with `b`,
`b + 2` and `b + 1` negative crossings there. -/
theorem normalized_two_coreWord_right (a b : ℕ) :
    T (-4) * ColoredJones.normalized 2 8 (coreWord a b) -
        T 4 * ColoredJones.normalized 2 8 (coreWord a (b + 2)) =
      (T (-2) - T 2) * ColoredJones.normalized 2 8 (coreWord a (b + 1)) := by
  have h := ColoredJones.normalized_two_skein 8
    (headWord ++ List.replicate a (4, true) ++ [(5, false)] ++ List.replicate (b + 1) (4, false))
    tailWord 4
  have e1 : headWord ++ List.replicate a (4, true) ++ [(5, false)] ++
      List.replicate (b + 1) (4, false) ++ (4, false) :: tailWord = coreWord a (b + 2) := by
    simp [coreWord, List.replicate_succ']
  have e2 : headWord ++ List.replicate a (4, true) ++ [(5, false)] ++
      List.replicate (b + 1) (4, false) ++ tailWord = coreWord a (b + 1) := rfl
  have e3 : ColoredJones.normalized 2 8 (headWord ++ List.replicate a (4, true) ++ [(5, false)] ++
      List.replicate (b + 1) (4, false) ++ (4, true) :: tailWord) =
      ColoredJones.normalized 2 8 (coreWord a b) := by
    refine ColoredJones.normalized_congr 2 8 ?_
    have e : headWord ++ List.replicate a (4, true) ++ [(5, false)] ++
        List.replicate (b + 1) (4, false) ++ (4, true) :: tailWord =
        (headWord ++ List.replicate a (4, true) ++ [(5, false)] ++ List.replicate b (4, false)) ++
          (4, false) :: (4, true) :: tailWord := by
      simp [List.replicate_succ']
    rw [e, mk_append_false_true]
    rfl
  rw [e1, e2, e3] at h
  exact h

/-- The function `(T⁻⁴ + 1 + T⁴) T ^ (2 s) + ε T ^ (6 s)` of an integer `s` and a sign `ε`
satisfies the skein relation of the Jones polynomial in `s`, the sign changing with `s`. -/
theorem closedForm_skein (s : ℤ) (ε : LaurentPolynomial ℤ) :
    T (-4) * ((T (-4) + 1 + T 4) * T (2 * (s + 2)) + ε * T (6 * (s + 2))) -
        T 4 * ((T (-4) + 1 + T 4) * T (2 * s) + ε * T (6 * s)) =
      (T (-2) - T 2) * ((T (-4) + 1 + T 4) * T (2 * (s + 1)) + -ε * T (6 * (s + 1))) := by
  have h1 : (T (2 * (s + 2)) : LaurentPolynomial ℤ) = T (2 * s) * T 4 := by
    rw [← T_add]; congr 1; ring
  have h2 : (T (6 * (s + 2)) : LaurentPolynomial ℤ) = T (6 * s) * T 12 := by
    rw [← T_add]; congr 1; ring
  have h3 : (T (2 * (s + 1)) : LaurentPolynomial ℤ) = T (2 * s) * T 2 := by
    rw [← T_add]; congr 1; ring
  have h4 : (T (6 * (s + 1)) : LaurentPolynomial ℤ) = T (6 * s) * T 6 := by
    rw [← T_add]; congr 1; ring
  have k : ∀ (n : ℕ) (m : ℤ), (T (n * m) : LaurentPolynomial ℤ) = T m ^ n := fun n m =>
    (T_pow m n).symm
  have e4 : (T 4 : LaurentPolynomial ℤ) = T 1 ^ 4 := k 4 1
  have e12 : (T 12 : LaurentPolynomial ℤ) = T 1 ^ 12 := k 12 1
  have e2 : (T 2 : LaurentPolynomial ℤ) = T 1 ^ 2 := k 2 1
  have e6 : (T 6 : LaurentPolynomial ℤ) = T 1 ^ 6 := k 6 1
  have em4 : (T (-4) : LaurentPolynomial ℤ) = T (-1) ^ 4 := by
    rw [T_pow]
    norm_num
  have em2 : (T (-2) : LaurentPolynomial ℤ) = T (-1) ^ 2 := by
    rw [T_pow]
    norm_num
  have hu : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by
    rw [← T_add]
    exact T_zero
  rw [h1, h2, h3, h4, e4, e12, e2, e6, em4, em2]
  generalize (T (2 * s) : LaurentPolynomial ℤ) = x
  generalize (T (6 * s) : LaurentPolynomial ℤ) = y
  generalize (T 1 : LaurentPolynomial ℤ) = u at hu ⊢
  generalize (T (-1) : LaurentPolynomial ℤ) = w at hu ⊢
  linear_combination (x * (u * w) ^ 2 * (u * w + 1) * (1 + u ^ 4 + w ^ 4) +
    ε * y * u ^ 4 * (u * w + 1) +
    ε * y * u ^ 8 * (1 + u * w + (u * w) ^ 2 + (u * w) ^ 3)) * hu

/-- **The polynomial of the words with two twist regions.**  If the coloured Jones polynomials of
the colour `2` of the four words `coreWord a b` with `a, b ≤ 1` are `(T² + T⁻²)²` for `a = b` and
`T² + T⁻²` for `a ≠ b`, then the polynomial of `coreWord a b` is
`(T⁻⁴ + 1 + T⁴) T ^ (2 (a - b)) + (-1) ^ (a + b) T ^ (6 (a - b))` for all `a` and `b`. -/
theorem normalized_two_coreWord
    (h00 : ColoredJones.normalized 2 8 (coreWord 0 0) = (T 2 + T (-2)) ^ 2)
    (h10 : ColoredJones.normalized 2 8 (coreWord 1 0) = T 2 + T (-2))
    (h01 : ColoredJones.normalized 2 8 (coreWord 0 1) = T 2 + T (-2))
    (h11 : ColoredJones.normalized 2 8 (coreWord 1 1) = (T 2 + T (-2)) ^ 2) (a b : ℕ) :
    ColoredJones.normalized 2 8 (coreWord a b) =
      (T (-4) + 1 + T 4) * T (2 * ((a : ℤ) - b)) + (-1) ^ (a + b) * T (6 * ((a : ℤ) - b)) := by
  have hreg : ∀ m : ℤ, IsLeftRegular (T m : LaurentPolynomial ℤ) := fun m =>
    (isUnit_T m).isRegular.left
  have hsq : ((T 2 : LaurentPolynomial ℤ) + T (-2)) ^ 2 = T (-4) + 1 + T 4 + 1 := by
    rw [sq, add_mul, mul_add, mul_add, ← T_add, ← T_add, ← T_add, ← T_add]
    norm_num
    ring
  refine eq_of_two_step (p := T (-4)) (q := T 4) (z := T (-2) - T 2) (hreg _) (hreg _)
    (J := fun a b => ColoredJones.normalized 2 8 (coreWord a b))
    (K := fun a b : ℕ => (T (-4) + 1 + T 4) * T (2 * ((a : ℤ) - b)) +
      (-1) ^ (a + b) * T (6 * ((a : ℤ) - b)))
    normalized_two_coreWord_left normalized_two_coreWord_right (fun a b => ?_) (fun a b => ?_)
    ?_ ?_ ?_ ?_ a b
  · have h := closedForm_skein ((a : ℤ) - b) ((-1) ^ (a + b))
    have e1 : ((a + 2 : ℕ) : ℤ) - b = (a : ℤ) - b + 2 := by push_cast; ring
    have e2 : ((a + 1 : ℕ) : ℤ) - b = (a : ℤ) - b + 1 := by push_cast; ring
    have e3 : ((-1 : LaurentPolynomial ℤ)) ^ (a + 2 + b) = (-1) ^ (a + b) := by
      rw [show a + 2 + b = a + b + 2 by ring, pow_add]
      norm_num
    have e4 : ((-1 : LaurentPolynomial ℤ)) ^ (a + 1 + b) = -(-1) ^ (a + b) := by
      rw [show a + 1 + b = a + b + 1 by ring, pow_succ]
      ring
    change T (-4) * ((T (-4) + 1 + T 4) * T (2 * (((a + 2 : ℕ) : ℤ) - b)) +
        (-1) ^ (a + 2 + b) * T (6 * (((a + 2 : ℕ) : ℤ) - b))) -
      T 4 * ((T (-4) + 1 + T 4) * T (2 * ((a : ℤ) - b)) +
        (-1) ^ (a + b) * T (6 * ((a : ℤ) - b))) =
      (T (-2) - T 2) * ((T (-4) + 1 + T 4) * T (2 * (((a + 1 : ℕ) : ℤ) - b)) +
        (-1) ^ (a + 1 + b) * T (6 * (((a + 1 : ℕ) : ℤ) - b)))
    rw [e1, e2, e3, e4]
    exact h
  · have h := closedForm_skein ((a : ℤ) - b - 2) ((-1) ^ (a + b))
    have e0 : (a : ℤ) - b - 2 + 2 = (a : ℤ) - b := by ring
    have e1 : (a : ℤ) - ((b + 2 : ℕ) : ℤ) = (a : ℤ) - b - 2 := by push_cast; ring
    have e2 : (a : ℤ) - ((b + 1 : ℕ) : ℤ) = (a : ℤ) - b - 2 + 1 := by push_cast; ring
    have e3 : ((-1 : LaurentPolynomial ℤ)) ^ (a + (b + 2)) = (-1) ^ (a + b) := by
      rw [show a + (b + 2) = a + b + 2 by ring, pow_add]
      norm_num
    have e4 : ((-1 : LaurentPolynomial ℤ)) ^ (a + (b + 1)) = -(-1) ^ (a + b) := by
      rw [show a + (b + 1) = a + b + 1 by ring, pow_succ]
      ring
    change T (-4) * ((T (-4) + 1 + T 4) * T (2 * ((a : ℤ) - b)) +
        (-1) ^ (a + b) * T (6 * ((a : ℤ) - b))) -
      T 4 * ((T (-4) + 1 + T 4) * T (2 * ((a : ℤ) - ((b + 2 : ℕ) : ℤ))) +
        (-1) ^ (a + (b + 2)) * T (6 * ((a : ℤ) - ((b + 2 : ℕ) : ℤ)))) =
      (T (-2) - T 2) * ((T (-4) + 1 + T 4) * T (2 * ((a : ℤ) - ((b + 1 : ℕ) : ℤ))) +
        (-1) ^ (a + (b + 1)) * T (6 * ((a : ℤ) - ((b + 1 : ℕ) : ℤ))))
    rw [e1, e2, e3, e4]
    rw [e0] at h
    exact h
  · rw [h00, hsq]
    simp
  · rw [h10]
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero, mul_one, add_zero, pow_one, neg_mul, one_mul]
    rw [add_mul, add_mul, one_mul, ← T_add, ← T_add]
    norm_num
    ring
  · rw [h01]
    simp only [Nat.cast_one, Nat.cast_zero, zero_sub, mul_neg, mul_one, zero_add, pow_one, neg_mul,
      one_mul]
    rw [add_mul, add_mul, one_mul, ← T_add, ← T_add]
    norm_num
    ring
  · rw [h11, hsq]
    simp

/-- The word `C⁻¹ C` is the trivial braid. -/
theorem mk_conjInvWord_append_conjWord :
    BraidGroup.mk 8 (FreeGroup.mk (conjInvWord ++ conjWord)) = 1 := by
  have h : FreeGroup.mk (conjInvWord ++ conjWord) = (1 : FreeGroup (Fin (8 - 1))) :=
    FreeGroup.reduce.exact (L₂ := []) (by decide)
  rw [h, map_one]

/-- The polynomial of `blockWord n` is the polynomial of `coreWord (n + 1) (n + 2)`, of which it
is a conjugate. -/
theorem normalized_blockWord (N n : ℕ) :
    ColoredJones.normalized N 8 (blockWord n) =
      ColoredJones.normalized N 8 (coreWord (n + 1) (n + 2)) := by
  rw [blockWord, ColoredJones.normalized_append_comm]
  refine ColoredJones.normalized_congr N 8 ?_
  rw [← List.append_assoc, ColoredJones.mk_append, mk_conjInvWord_append_conjWord, one_mul]

/-- **The words with the Jones polynomial of the unlink of two components.**  If the coloured
Jones polynomials of the colour `2` of the four words `coreWord a b` with `a, b ≤ 1` are
`(T² + T⁻²)²` for `a = b` and `T² + T⁻²` for `a ≠ b`, then the polynomial of every word
`blockWord n` is `T² + T⁻²`, the polynomial of the unlink of two components. -/
theorem normalized_two_blockWord
    (h00 : ColoredJones.normalized 2 8 (coreWord 0 0) = (T 2 + T (-2)) ^ 2)
    (h10 : ColoredJones.normalized 2 8 (coreWord 1 0) = T 2 + T (-2))
    (h01 : ColoredJones.normalized 2 8 (coreWord 0 1) = T 2 + T (-2))
    (h11 : ColoredJones.normalized 2 8 (coreWord 1 1) = (T 2 + T (-2)) ^ 2) (n : ℕ) :
    ColoredJones.normalized 2 8 (blockWord n) = T 2 + T (-2) := by
  rw [normalized_blockWord, normalized_two_coreWord h00 h10 h01 h11]
  have e1 : ((n + 1 : ℕ) : ℤ) - ((n + 2 : ℕ) : ℤ) = -1 := by push_cast; ring
  have e2 : ((-1 : LaurentPolynomial ℤ)) ^ (n + 1 + (n + 2)) = -1 := by
    rw [show n + 1 + (n + 2) = 2 * (n + 1) + 1 by ring, pow_succ, pow_mul]
    norm_num
  rw [e1, e2, add_mul, add_mul, one_mul, ← T_add, ← T_add]
  norm_num
  ring

end TrivialJones

end Braid
