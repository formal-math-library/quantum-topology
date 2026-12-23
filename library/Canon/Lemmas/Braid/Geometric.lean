import Canon.Braid.Geometric
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# First properties of the geometric braid of a word

The strands of the geometric braid of a word are smooth, they start at the points `0, …, n - 1`
and end at the same points in the order given by the permutation of the word, they never meet,
and they stay in a box.
-/

namespace Braid

open scoped ContDiff

/-! ### The turning angle of a letter -/

/-- Before the half turn the turning angle is `0`. -/
theorem turnAngle_of_nonpos (b : Bool) {s : ℝ} (hs : s ≤ 0) : turnAngle b s = 0 := by
  simp [turnAngle, Real.smoothTransition.zero_of_nonpos hs]

/-- After the half turn of a generator the turning angle is `-π`. -/
theorem turnAngle_true_of_one_le {s : ℝ} (hs : 1 ≤ s) : turnAngle true s = -Real.pi := by
  simp [turnAngle, Real.smoothTransition.one_of_one_le hs]

/-- After the half turn of the inverse of a generator the turning angle is `π`. -/
theorem turnAngle_false_of_one_le {s : ℝ} (hs : 1 ≤ s) : turnAngle false s = Real.pi := by
  simp [turnAngle, Real.smoothTransition.one_of_one_le hs]

/-- Half way through the half turn of a generator the turning angle is `-π / 2`. -/
theorem turnAngle_true_half : turnAngle true (1 / 2) = -(Real.pi / 2) := by
  simp only [turnAngle, cond_true, Real.smoothTransition_half]
  ring

/-- Half way through the half turn of the inverse of a generator the turning angle is `π / 2`. -/
theorem turnAngle_false_half : turnAngle false (1 / 2) = Real.pi / 2 := by
  simp only [turnAngle, cond_false, Real.smoothTransition_half]
  ring

/-- The turning angle is a smooth function of the time. -/
theorem contDiff_turnAngle (b : Bool) : ContDiff ℝ ∞ (turnAngle b) :=
  contDiff_const.mul Real.smoothTransition.contDiff

/-- The exponential of the turning angle at the end of a half turn is `-1`. -/
theorem exp_turnAngle_of_one_le (b : Bool) {s : ℝ} (hs : 1 ≤ s) :
    Complex.exp (turnAngle b s * Complex.I) = -1 := by
  cases b
  · rw [turnAngle_false_of_one_le hs, Complex.exp_pi_mul_I]
  · rw [turnAngle_true_of_one_le hs]
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- The exponential of the turning angle before a half turn is `1`. -/
theorem exp_turnAngle_of_nonpos (b : Bool) {s : ℝ} (hs : s ≤ 0) :
    Complex.exp (turnAngle b s * Complex.I) = 1 := by
  simp [turnAngle_of_nonpos b hs]

/-- The real part of the exponential of the turning angle lies between `-1` and `1`. -/
theorem abs_re_exp_turnAngle_le (b : Bool) (s : ℝ) :
    |(Complex.exp (turnAngle b s * Complex.I)).re| ≤ 1 := by
  rw [Complex.exp_ofReal_mul_I_re]
  exact Real.abs_cos_le_one _

/-- The imaginary part of the exponential of the turning angle lies between `-1` and `1`. -/
theorem abs_im_exp_turnAngle_le (b : Bool) (s : ℝ) :
    |(Complex.exp (turnAngle b s * Complex.I)).im| ≤ 1 := by
  rw [Complex.exp_ofReal_mul_I_im]
  exact Real.abs_sin_le_one _

variable {n : ℕ}

/-! ### The half turn of a letter -/

/-- The path of the point that starts at the left point `i` of the letter `(i, b)`. -/
theorem halfTurn_left (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val = a.1.val) (s : ℝ) :
    halfTurn a k s =
      (a.1.val : ℂ) + 1 / 2 - 1 / 2 * Complex.exp (turnAngle a.2 s * Complex.I) := by
  simp [halfTurn, hk]

/-- The path of the point that starts at the right point `i + 1` of the letter `(i, b)`. -/
theorem halfTurn_right (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val = a.1.val + 1) (s : ℝ) :
    halfTurn a k s =
      (a.1.val : ℂ) + 1 / 2 + 1 / 2 * Complex.exp (turnAngle a.2 s * Complex.I) := by
  simp [halfTurn, hk]

/-- A point that is neither at `i` nor at `i + 1` does not move during the letter `(i, b)`. -/
theorem halfTurn_other (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val ≠ a.1.val)
    (hk' : k.val ≠ a.1.val + 1) (s : ℝ) : halfTurn a k s = (k.val : ℂ) := by
  simp [halfTurn, hk, hk']

/-- The transposition of `i` and `i + 1` sends `i` to `i + 1`. -/
theorem adjSwap_val_left (i : Fin (n - 1)) {k : Fin n} (hk : k.val = i.val) :
    (BraidGroup.adjSwap n i k).val = i.val + 1 := by
  have hi : i.val < n := by have := i.isLt; omega
  have hkk : k = ⟨i.val, hi⟩ := Fin.ext hk
  rw [hkk]
  simp [BraidGroup.adjSwap]

/-- The transposition of `i` and `i + 1` sends `i + 1` to `i`. -/
theorem adjSwap_val_right (i : Fin (n - 1)) {k : Fin n} (hk : k.val = i.val + 1) :
    (BraidGroup.adjSwap n i k).val = i.val := by
  have hi : i.val + 1 < n := by have := i.isLt; omega
  have hkk : k = ⟨i.val + 1, hi⟩ := Fin.ext hk
  rw [hkk]
  simp [BraidGroup.adjSwap]

/-- The transposition of `i` and `i + 1` fixes every other point. -/
theorem adjSwap_val_other (i : Fin (n - 1)) {k : Fin n} (hk : k.val ≠ i.val)
    (hk' : k.val ≠ i.val + 1) : (BraidGroup.adjSwap n i k).val = k.val := by
  have h1 : k ≠ ⟨i.val, by omega⟩ := fun h => hk (by rw [h])
  have h2 : k ≠ ⟨i.val + 1, by omega⟩ := fun h => hk' (by rw [h])
  rw [BraidGroup.adjSwap, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Before its half turn a point is at its starting place. -/
theorem halfTurn_of_nonpos (a : Fin (n - 1) × Bool) (k : Fin n) {s : ℝ} (hs : s ≤ 0) :
    halfTurn a k s = (k.val : ℂ) := by
  by_cases hk : k.val = a.1.val
  · rw [halfTurn_left a hk, exp_turnAngle_of_nonpos _ hs, hk]
    ring
  · by_cases hk' : k.val = a.1.val + 1
    · rw [halfTurn_right a hk', exp_turnAngle_of_nonpos _ hs, hk']
      push_cast
      ring
    · exact halfTurn_other a hk hk' s

/-- After the half turn of the letter `(i, b)` a point is at the place that the transposition of
`i` and `i + 1` assigns to its starting place. -/
theorem halfTurn_of_one_le (a : Fin (n - 1) × Bool) (k : Fin n) {s : ℝ} (hs : 1 ≤ s) :
    halfTurn a k s = ((BraidGroup.adjSwap n a.1 k).val : ℂ) := by
  by_cases hk : k.val = a.1.val
  · rw [halfTurn_left a hk, exp_turnAngle_of_one_le _ hs, adjSwap_val_left a.1 hk]
    push_cast
    ring
  · by_cases hk' : k.val = a.1.val + 1
    · rw [halfTurn_right a hk', exp_turnAngle_of_one_le _ hs, adjSwap_val_right a.1 hk']
      ring
    · rw [halfTurn_other a hk hk', adjSwap_val_other a.1 hk hk']

/-- The path of a point during a half turn is smooth. -/
theorem contDiff_halfTurn (a : Fin (n - 1) × Bool) (k : Fin n) : ContDiff ℝ ∞ (halfTurn a k) := by
  have hexp : ContDiff ℝ ∞ fun s : ℝ => Complex.exp (turnAngle a.2 s * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_turnAngle a.2)).mul contDiff_const).cexp
  by_cases hk : k.val = a.1.val
  · have : halfTurn a k = fun s =>
        (a.1.val : ℂ) + 1 / 2 - 1 / 2 * Complex.exp (turnAngle a.2 s * Complex.I) :=
      funext fun s => halfTurn_left a hk s
    rw [this]
    exact contDiff_const.sub (contDiff_const.mul hexp)
  · by_cases hk' : k.val = a.1.val + 1
    · have : halfTurn a k = fun s =>
          (a.1.val : ℂ) + 1 / 2 + 1 / 2 * Complex.exp (turnAngle a.2 s * Complex.I) :=
        funext fun s => halfTurn_right a hk' s
      rw [this]
      exact contDiff_const.add (contDiff_const.mul hexp)
    · have : halfTurn a k = fun _ => (k.val : ℂ) := funext fun s => halfTurn_other a hk hk' s
      rw [this]
      exact contDiff_const

/-- During the half turn of the letter `(i, b)` the two turning points have real parts between
`i` and `i + 1`. -/
theorem halfTurn_left_re (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val = a.1.val) (s : ℝ) :
    (a.1.val : ℝ) ≤ (halfTurn a k s).re ∧ (halfTurn a k s).re ≤ a.1.val + 1 := by
  have h := abs_le.1 (abs_re_exp_turnAngle_le a.2 s)
  rw [halfTurn_left a hk]
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.one_re, Complex.div_ofNat_im, Complex.one_im]
  constructor <;> nlinarith [h.1, h.2]

/-- During the half turn of the letter `(i, b)` the point that starts at `i + 1` has real part
between `i` and `i + 1`. -/
theorem halfTurn_right_re (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val = a.1.val + 1)
    (s : ℝ) : (a.1.val : ℝ) ≤ (halfTurn a k s).re ∧ (halfTurn a k s).re ≤ a.1.val + 1 := by
  have h := abs_le.1 (abs_re_exp_turnAngle_le a.2 s)
  rw [halfTurn_right a hk]
  simp only [Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.one_re, Complex.div_ofNat_im, Complex.one_im]
  constructor <;> nlinarith [h.1, h.2]


/-- The two turning points of a letter are at distinct places at every time. -/
theorem halfTurn_left_ne_right (a : Fin (n - 1) × Bool) {k k' : Fin n} (hk : k.val = a.1.val)
    (hk' : k'.val = a.1.val + 1) (s : ℝ) : halfTurn a k s ≠ halfTurn a k' s := by
  rw [halfTurn_left a hk, halfTurn_right a hk']
  intro h
  have h0 : Complex.exp (turnAngle a.2 s * Complex.I) = 0 := by linear_combination -h
  exact Complex.exp_ne_zero _ h0

/-- At every time of a half turn distinct points are at distinct places. -/
theorem halfTurn_injective (a : Fin (n - 1) × Bool) (s : ℝ) :
    Function.Injective fun k : Fin n => halfTurn a k s := by
  intro k k' h
  simp only at h
  by_cases hk : k.val = a.1.val
  · by_cases hl : k'.val = a.1.val
    · exact Fin.ext (hk.trans hl.symm)
    · by_cases hl' : k'.val = a.1.val + 1
      · exact absurd h (halfTurn_left_ne_right a hk hl' s)
      · exfalso
        have h1 := halfTurn_left_re a hk s
        rw [h, halfTurn_other a hl hl', Complex.natCast_re] at h1
        have h2 : (a.1.val : ℝ) ≤ k'.val ∧ (k'.val : ℝ) ≤ (a.1.val + 1 : ℕ) := by
          push_cast
          exact h1
        have h3 : a.1.val ≤ k'.val := by exact_mod_cast h2.1
        have h4 : k'.val ≤ a.1.val + 1 := by exact_mod_cast h2.2
        omega
  · by_cases hk' : k.val = a.1.val + 1
    · by_cases hl : k'.val = a.1.val
      · exact absurd h.symm (halfTurn_left_ne_right a hl hk' s)
      · by_cases hl' : k'.val = a.1.val + 1
        · exact Fin.ext (hk'.trans hl'.symm)
        · exfalso
          have h1 := halfTurn_right_re a hk' s
          rw [h, halfTurn_other a hl hl', Complex.natCast_re] at h1
          have h2 : (a.1.val : ℝ) ≤ k'.val ∧ (k'.val : ℝ) ≤ (a.1.val + 1 : ℕ) := by
            push_cast
            exact h1
          have h3 : a.1.val ≤ k'.val := by exact_mod_cast h2.1
          have h4 : k'.val ≤ a.1.val + 1 := by exact_mod_cast h2.2
          omega
    · by_cases hl : k'.val = a.1.val
      · exfalso
        have h1 := halfTurn_left_re a hl s
        rw [← h, halfTurn_other a hk hk', Complex.natCast_re] at h1
        have h2 : (a.1.val : ℝ) ≤ k.val ∧ (k.val : ℝ) ≤ (a.1.val + 1 : ℕ) := by
          push_cast
          exact h1
        have h3 : a.1.val ≤ k.val := by exact_mod_cast h2.1
        have h4 : k.val ≤ a.1.val + 1 := by exact_mod_cast h2.2
        omega
      · by_cases hl' : k'.val = a.1.val + 1
        · exfalso
          have h1 := halfTurn_right_re a hl' s
          rw [← h, halfTurn_other a hk hk', Complex.natCast_re] at h1
          have h2 : (a.1.val : ℝ) ≤ k.val ∧ (k.val : ℝ) ≤ (a.1.val + 1 : ℕ) := by
            push_cast
            exact h1
          have h3 : a.1.val ≤ k.val := by exact_mod_cast h2.1
          have h4 : k.val ≤ a.1.val + 1 := by exact_mod_cast h2.2
          omega
        · rw [halfTurn_other a hk hk', halfTurn_other a hl hl'] at h
          exact Fin.ext (by exact_mod_cast h)

/-- During a half turn every point has real part between `0` and `n - 1`. -/
theorem halfTurn_re_mem (a : Fin (n - 1) × Bool) (k : Fin n) (s : ℝ) :
    0 ≤ (halfTurn a k s).re ∧ (halfTurn a k s).re ≤ (n : ℝ) - 1 := by
  have ha : a.1.val + 1 < n := by have := a.1.isLt; omega
  have ha' : (a.1.val : ℝ) + 1 ≤ (n : ℝ) - 1 := by
    have : (a.1.val : ℝ) + 1 + 1 ≤ n := by exact_mod_cast ha
    linarith
  have h0 : (0 : ℝ) ≤ a.1.val := Nat.cast_nonneg _
  by_cases hk : k.val = a.1.val
  · have h := halfTurn_left_re a hk s
    exact ⟨h0.trans h.1, h.2.trans ha'⟩
  · by_cases hk' : k.val = a.1.val + 1
    · have h := halfTurn_right_re a hk' s
      exact ⟨h0.trans h.1, h.2.trans ha'⟩
    · rw [halfTurn_other a hk hk', Complex.natCast_re]
      have hk2 : k.val + 1 ≤ n := k.isLt
      have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast hk2
      exact ⟨Nat.cast_nonneg _, by linarith⟩

/-- During a half turn every point has imaginary part between `-1 / 2` and `1 / 2`. -/
theorem halfTurn_abs_im_le (a : Fin (n - 1) × Bool) (k : Fin n) (s : ℝ) :
    |(halfTurn a k s).im| ≤ 1 / 2 := by
  have h := abs_le.1 (abs_im_exp_turnAngle_le a.2 s)
  by_cases hk : k.val = a.1.val
  · rw [halfTurn_left a hk]
    simp only [Complex.sub_im, Complex.add_im, Complex.natCast_im, Complex.mul_im,
      Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im]
    rw [abs_le]
    constructor <;> nlinarith [h.1, h.2]
  · by_cases hk' : k.val = a.1.val + 1
    · rw [halfTurn_right a hk']
      simp only [Complex.add_im, Complex.natCast_im, Complex.mul_im,
        Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im]
      rw [abs_le]
      constructor <;> nlinarith [h.1, h.2]
    · rw [halfTurn_other a hk hk', Complex.natCast_im]
      norm_num


/-! ### The strands -/

/-- The strands of the empty word are constant. -/
@[simp]
theorem strand_nil (k : Fin n) (t : ℝ) :
    strand ([] : List (Fin (n - 1) × Bool)) k t = (k.val : ℂ) :=
  rfl

/-- The recursion that defines the strands: down to depth `1` the half turn of the first letter,
then a strand of the rest of the word. -/
theorem strand_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (k : Fin n)
    (t : ℝ) : strand (a :: w) k t =
      if t ≤ 1 then halfTurn a k t else strand w (BraidGroup.adjSwap n a.1 k) (t - 1) :=
  rfl

/-- Down to depth `1` a strand follows the half turn of the first letter. -/
theorem strand_cons_of_le (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (k : Fin n)
    {t : ℝ} (ht : t ≤ 1) : strand (a :: w) k t = halfTurn a k t := by
  rw [strand_cons, if_pos ht]

/-- Above the top a strand stays at its starting point. -/
theorem strand_of_nonpos (w : List (Fin (n - 1) × Bool)) (k : Fin n) {t : ℝ} (ht : t ≤ 0) :
    strand w k t = (k.val : ℂ) := by
  cases w with
  | nil => rfl
  | cons a w => rw [strand_cons_of_le a w k (ht.trans zero_le_one), halfTurn_of_nonpos a k ht]

/-- A strand starts at its starting point. -/
@[simp]
theorem strand_zero (w : List (Fin (n - 1) × Bool)) (k : Fin n) : strand w k 0 = (k.val : ℂ) :=
  strand_of_nonpos w k le_rfl

/-- From depth `1` on a strand of the word `a :: w` is a strand of `w`, one unit lower, that
starts where the first letter has brought the point. -/
theorem strand_cons_of_one_le (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (k : Fin n) {t : ℝ} (ht : 1 ≤ t) :
    strand (a :: w) k t = strand w (BraidGroup.adjSwap n a.1 k) (t - 1) := by
  rcases ht.eq_or_lt with rfl | ht'
  · rw [strand_cons_of_le a w k le_rfl, halfTurn_of_one_le a k le_rfl, sub_self, strand_zero]
  · rw [strand_cons, if_neg (not_le.2 ht')]

/-- A strand of `a :: w` is the sum of the half turn of `a` and of the displacement along a
strand of `w`, one unit lower. -/
theorem strand_cons_eq_add (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (k : Fin n)
    (t : ℝ) : strand (a :: w) k t = halfTurn a k t +
      (strand w (BraidGroup.adjSwap n a.1 k) (t - 1) - ((BraidGroup.adjSwap n a.1 k).val : ℂ)) := by
  rcases le_total t 1 with ht | ht
  · rw [strand_cons_of_le a w k ht, strand_of_nonpos w _ (sub_nonpos.2 ht), sub_self, add_zero]
  · rw [strand_cons_of_one_le a w k ht, halfTurn_of_one_le a k ht]
    ring

/-- The strands of the geometric braid of a word are smooth. -/
theorem contDiff_strand (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    ContDiff ℝ ∞ (strand w k) := by
  induction w generalizing k with
  | nil => exact contDiff_const
  | cons a w ih =>
    have h : strand (a :: w) k = fun t => halfTurn a k t +
        (strand w (BraidGroup.adjSwap n a.1 k) (t - 1) -
          ((BraidGroup.adjSwap n a.1 k).val : ℂ)) :=
      funext fun t => strand_cons_eq_add a w k t
    rw [h]
    exact (contDiff_halfTurn a k).add
      (((ih _).comp (contDiff_id.sub contDiff_const)).sub contDiff_const)

/-- The permutation of the strands of a word: `strandPerm w k` is the point at which the strand
that starts at `k` ends. -/
def strandPerm : List (Fin (n - 1) × Bool) → Equiv.Perm (Fin n)
  | [] => 1
  | a :: w => strandPerm w * BraidGroup.adjSwap n a.1

/-- The empty word does not permute the strands. -/
@[simp]
theorem strandPerm_nil : strandPerm ([] : List (Fin (n - 1) × Bool)) = 1 :=
  rfl

/-- The permutation of the strands of `a :: w`: first the transposition of the letter `a`, then
the permutation of `w`. -/
@[simp]
theorem strandPerm_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    strandPerm (a :: w) = strandPerm w * BraidGroup.adjSwap n a.1 :=
  rfl

/-- The permutation of the strands of a concatenation: first that of the first word, then that of
the second. -/
theorem strandPerm_append (w w' : List (Fin (n - 1) × Bool)) :
    strandPerm (w ++ w') = strandPerm w' * strandPerm w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih, mul_assoc]

/-- The permutation of the strands of a word is the inverse of the permutation of the braid that
the word represents. -/
theorem strandPerm_eq_toPerm_inv (w : List (Fin (n - 1) × Bool)) :
    strandPerm w = (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)))⁻¹ := by
  induction w with
  | nil =>
    have : (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) = 1 := rfl
    simp [this]
  | cons a w ih =>
    have h1 : (FreeGroup.mk (a :: w) : FreeGroup (Fin (n - 1))) =
        FreeGroup.mk [a] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    have h2 : BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk [a])) =
        BraidGroup.adjSwap n a.1 := by
      obtain ⟨i, b⟩ := a
      have h3 : BraidGroup.toPerm n (BraidGroup.σ i) = BraidGroup.adjSwap n i :=
        BraidGroup.lift_σ _ _ _ i
      cases b
      · have : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (n - 1))) = (FreeGroup.of i)⁻¹ := rfl
        rw [this, map_inv, map_inv, BraidGroup.mk_of, h3]
        simp [BraidGroup.adjSwap]
      · have : (FreeGroup.mk [(i, true)] : FreeGroup (Fin (n - 1))) = FreeGroup.of i := rfl
        rw [this, BraidGroup.mk_of, h3]
    rw [strandPerm_cons, ih, h1, map_mul, map_mul, h2, mul_inv_rev]
    rfl

/-- Below the bottom a strand stays at its end point, the image of its starting point under the
permutation of the strands. -/
theorem strand_of_length_le (w : List (Fin (n - 1) × Bool)) (k : Fin n) {t : ℝ}
    (ht : (w.length : ℝ) ≤ t) : strand w k t = ((strandPerm w k).val : ℂ) := by
  induction w generalizing k t with
  | nil => rfl
  | cons a w ih =>
    have h1 : (1 : ℝ) ≤ t := by
      have : (1 : ℝ) ≤ ((a :: w).length : ℝ) := by
        rw [List.length_cons]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) w.length]
      exact this.trans ht
    have h2 : (w.length : ℝ) ≤ t - 1 := by
      rw [List.length_cons] at ht
      push_cast at ht
      linarith
    rw [strand_cons_of_one_le a w k h1, ih _ h2, strandPerm_cons, Equiv.Perm.mul_apply]

/-- A strand ends at the image of its starting point under the permutation of the strands. -/
theorem strand_length (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    strand w k w.length = ((strandPerm w k).val : ℂ) :=
  strand_of_length_le w k le_rfl

/-- At every depth distinct strands are at distinct points: the strands of the geometric braid
of a word never meet. -/
theorem strand_injective (w : List (Fin (n - 1) × Bool)) (t : ℝ) :
    Function.Injective fun k : Fin n => strand w k t := by
  induction w generalizing t with
  | nil =>
    intro k k' h
    simp only [strand_nil] at h
    exact Fin.ext (by exact_mod_cast h)
  | cons a w ih =>
    intro k k' h
    simp only at h
    rcases le_or_gt t 1 with ht | ht
    · rw [strand_cons_of_le a w k ht, strand_cons_of_le a w k' ht] at h
      exact halfTurn_injective a t h
    · rw [strand_cons_of_one_le a w k ht.le, strand_cons_of_one_le a w k' ht.le] at h
      exact (BraidGroup.adjSwap n a.1).injective (ih (t - 1) h)

/-- The real part of a point of a strand lies between `0` and `n - 1`. -/
theorem strand_re_mem (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    0 ≤ (strand w k t).re ∧ (strand w k t).re ≤ (n : ℝ) - 1 := by
  induction w generalizing k t with
  | nil =>
    rw [strand_nil, Complex.natCast_re]
    have hk2 : k.val + 1 ≤ n := k.isLt
    have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast hk2
    exact ⟨Nat.cast_nonneg _, by linarith⟩
  | cons a w ih =>
    rcases le_or_gt t 1 with ht | ht
    · rw [strand_cons_of_le a w k ht]
      exact halfTurn_re_mem a k t
    · rw [strand_cons_of_one_le a w k ht.le]
      exact ih _ _

/-- The imaginary part of a point of a strand lies between `-1 / 2` and `1 / 2`. -/
theorem strand_abs_im_le (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    |(strand w k t).im| ≤ 1 / 2 := by
  induction w generalizing k t with
  | nil =>
    rw [strand_nil, Complex.natCast_im]
    norm_num
  | cons a w ih =>
    rcases le_or_gt t 1 with ht | ht
    · rw [strand_cons_of_le a w k ht]
      exact halfTurn_abs_im_le a k t
    · rw [strand_cons_of_one_le a w k ht.le]
      exact ih _ _

/-- Down to the depth `w.length` a strand of `w ++ w'` is a strand of `w`. -/
theorem strand_append_of_le (w w' : List (Fin (n - 1) × Bool)) (k : Fin n) {t : ℝ}
    (ht : t ≤ w.length) : strand (w ++ w') k t = strand w k t := by
  induction w generalizing k t with
  | nil =>
    rw [List.nil_append, strand_nil]
    exact strand_of_nonpos w' k (by simpa using ht)
  | cons a w ih =>
    rw [List.cons_append]
    rcases le_or_gt t 1 with h1 | h1
    · rw [strand_cons_of_le _ _ k h1, strand_cons_of_le _ _ k h1]
    · rw [strand_cons_of_one_le _ _ k h1.le, strand_cons_of_one_le _ _ k h1.le]
      apply ih
      rw [List.length_cons] at ht
      push_cast at ht
      linarith

/-- From the depth `w.length` on a strand of `w ++ w'` is a strand of `w'`, moved down by
`w.length`, that starts where the strand of `w` ends. -/
theorem strand_append_of_ge (w w' : List (Fin (n - 1) × Bool)) (k : Fin n) {t : ℝ}
    (ht : (w.length : ℝ) ≤ t) :
    strand (w ++ w') k t = strand w' (strandPerm w k) (t - w.length) := by
  induction w generalizing k t with
  | nil => simp
  | cons a w ih =>
    have h1 : (1 : ℝ) ≤ t := by
      have : (1 : ℝ) ≤ ((a :: w).length : ℝ) := by
        rw [List.length_cons]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) w.length]
      exact this.trans ht
    have h2 : (w.length : ℝ) ≤ t - 1 := by
      rw [List.length_cons] at ht
      push_cast at ht
      linarith
    rw [List.cons_append, strand_cons_of_one_le _ _ k h1, ih _ h2, strandPerm_cons,
      Equiv.Perm.mul_apply, List.length_cons]
    congr 1
    push_cast
    ring


/-! ### Flatness at the ends -/

/-- A strand is vertical above the top: its derivative vanishes at every depth `t ≤ 0`. -/
theorem deriv_strand_of_nonpos (w : List (Fin (n - 1) × Bool)) (k : Fin n) {t : ℝ}
    (ht : t ≤ 0) : deriv (strand w k) t = 0 := by
  have hd : HasDerivAt (strand w k) (deriv (strand w k) t) t :=
    ((contDiff_strand w k).differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasDerivWithinAt (strand w k) (deriv (strand w k) t) (Set.Iic t) t :=
    hd.hasDerivWithinAt
  have h2 : HasDerivWithinAt (strand w k) 0 (Set.Iic t) t :=
    (hasDerivWithinAt_const t (Set.Iic t) (k.val : ℂ)).congr
      (fun x hx => strand_of_nonpos w k (le_trans hx ht)) (strand_of_nonpos w k ht)
  exact (uniqueDiffWithinAt_Iic t).eq_deriv _ h1 h2

/-- A strand is vertical below the bottom: its derivative vanishes at every depth
`t ≥ w.length`. -/
theorem deriv_strand_of_length_le (w : List (Fin (n - 1) × Bool)) (k : Fin n) {t : ℝ}
    (ht : (w.length : ℝ) ≤ t) : deriv (strand w k) t = 0 := by
  have hd : HasDerivAt (strand w k) (deriv (strand w k) t) t :=
    ((contDiff_strand w k).differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasDerivWithinAt (strand w k) (deriv (strand w k) t) (Set.Ici t) t :=
    hd.hasDerivWithinAt
  have h2 : HasDerivWithinAt (strand w k) 0 (Set.Ici t) t :=
    (hasDerivWithinAt_const t (Set.Ici t) ((strandPerm w k).val : ℂ)).congr
      (fun x hx => strand_of_length_le w k (le_trans ht hx)) (strand_of_length_le w k ht)
  exact (uniqueDiffWithinAt_Ici t).eq_deriv _ h1 h2

/-! ### The geometric braid as a subset of space -/

/-- A point of space belongs to the geometric braid if it is the point of some strand at some
height between `0` and `1`. -/
theorem mem_geometricBraid {w : List (Fin (n - 1) × Bool)} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ geometricBraid w ↔ ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(strand w k (w.length * s)).re, (strand w k (w.length * s)).im, 1 - s] :=
  Iff.rfl

/-- The point of the strand `k` at height `1 - s` belongs to the geometric braid. -/
theorem strand_mem_geometricBraid (w : List (Fin (n - 1) × Bool)) (k : Fin n) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    !₂[(strand w k (w.length * s)).re, (strand w k (w.length * s)).im, 1 - s] ∈
      geometricBraid w :=
  ⟨k, s, h0, h1, rfl⟩

/-- The point `(x, y, h)` belongs to the geometric braid exactly when `h` lies between `0` and `1`
and some strand is at the point `x + y i` of the plane at the depth that corresponds to the
height `h`. -/
theorem mk_mem_geometricBraid_iff {w : List (Fin (n - 1) × Bool)} {x y h : ℝ} :
    !₂[x, y, h] ∈ geometricBraid w ↔ 0 ≤ h ∧ h ≤ 1 ∧
      ∃ k : Fin n, strand w k (w.length * (1 - h)) = (x : ℂ) + y * Complex.I := by
  constructor
  · rintro ⟨k, s, h0, h1, hp⟩
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hp
    have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) hp
    have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) hp
    simp at e0 e1 e2
    have hs : 1 - h = s := by linarith
    refine ⟨by linarith, by linarith, k, ?_⟩
    rw [hs]
    apply Complex.ext
    · simpa using e0.symm
    · simpa using e1.symm
  · rintro ⟨h0, h1, k, hk⟩
    refine ⟨k, 1 - h, by linarith, by linarith, ?_⟩
    rw [hk]
    simp

/-- The geometric braid of a word on `n` strands lies in the box
`[0, n - 1] × [-1 / 2, 1 / 2] × [0, 1]`. -/
theorem geometricBraid_subset_box {w : List (Fin (n - 1) × Bool)}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ geometricBraid w) :
    (0 ≤ p 0 ∧ p 0 ≤ (n : ℝ) - 1) ∧ |p 1| ≤ 1 / 2 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1 := by
  obtain ⟨k, s, h0, h1, rfl⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using strand_re_mem w k _
  · simpa using strand_abs_im_le w k _
  · simpa using h1
  · simpa using h0

/-- The strands start on the top at the points `(k, 0, 1)`. -/
theorem top_mem_geometricBraid (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    !₂[(k.val : ℝ), 0, 1] ∈ geometricBraid w := by
  refine ⟨k, 0, le_rfl, zero_le_one, ?_⟩
  simp

/-- The strand that starts at `k` ends on the bottom at the point `(strandPerm w k, 0, 0)`. -/
theorem bottom_mem_geometricBraid (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    !₂[((strandPerm w k).val : ℝ), 0, 0] ∈ geometricBraid w := by
  refine ⟨k, 1, zero_le_one, le_rfl, ?_⟩
  simp [strand_length]

/-- The points of the geometric braid on the top plane are the `n` points `(k, 0, 1)`. -/
theorem mem_geometricBraid_top_iff {w : List (Fin (n - 1) × Bool)}
    {p : EuclideanSpace ℝ (Fin 3)} :
    (p ∈ geometricBraid w ∧ p 2 = 1) ↔ ∃ k : Fin n, p = !₂[(k.val : ℝ), 0, 1] := by
  constructor
  · rintro ⟨⟨k, s, h0, h1, rfl⟩, h2⟩
    have hs : s = 0 := by
      have : (1 : ℝ) - s = 1 := by simpa using h2
      linarith
    subst hs
    exact ⟨k, by simp⟩
  · rintro ⟨k, rfl⟩
    exact ⟨top_mem_geometricBraid w k, by simp⟩

/-- The points of the geometric braid on the bottom plane are the `n` points `(k, 0, 0)`. -/
theorem mem_geometricBraid_bottom_iff {w : List (Fin (n - 1) × Bool)}
    {p : EuclideanSpace ℝ (Fin 3)} :
    (p ∈ geometricBraid w ∧ p 2 = 0) ↔ ∃ k : Fin n, p = !₂[(k.val : ℝ), 0, 0] := by
  constructor
  · rintro ⟨⟨k, s, h0, h1, rfl⟩, h2⟩
    have hs : s = 1 := by
      have : (1 : ℝ) - s = 0 := by simpa using h2
      linarith
    subst hs
    exact ⟨strandPerm w k, by simp [strand_length]⟩
  · rintro ⟨k, rfl⟩
    have h := bottom_mem_geometricBraid w ((strandPerm w).symm k)
    rw [Equiv.apply_symm_apply] at h
    exact ⟨h, by simp⟩

/-- A horizontal plane between the bottom and the top meets the geometric braid of a word on
`n` strands in exactly `n` points, one on each strand. -/
theorem geometricBraid_level_bijective (w : List (Fin (n - 1) × Bool)) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) :
    Function.Bijective fun k : Fin n =>
      (⟨!₂[(strand w k (w.length * (1 - h))).re, (strand w k (w.length * (1 - h))).im, h],
        ⟨⟨k, 1 - h, by linarith, by linarith, by simp⟩, by simp⟩⟩ :
        {p : EuclideanSpace ℝ (Fin 3) // p ∈ geometricBraid w ∧ p 2 = h}) := by
  constructor
  · intro k k' hkk
    have h2 := congrArg Subtype.val hkk
    have hre := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h2
    have him := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h2
    simp at hre him
    exact strand_injective w (w.length * (1 - h)) (Complex.ext hre him)
  · rintro ⟨p, ⟨k, s, hs0, hs1, rfl⟩, hp2⟩
    have hs : 1 - h = s := by
      have : (1 : ℝ) - s = h := by simpa using hp2
      linarith
    refine ⟨k, Subtype.ext ?_⟩
    simp only
    rw [hs]
    congr 2
    ext i
    fin_cases i <;> simp
    linarith

/-- The geometric braid of the empty word consists of the `n` vertical segments over the points
`0, …, n - 1`. -/
theorem geometricBraid_nil :
    geometricBraid ([] : List (Fin (n - 1) × Bool)) =
      {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ p = !₂[(k.val : ℝ), 0, 1 - s]} := by
  ext p
  simp [geometricBraid]

end Braid
