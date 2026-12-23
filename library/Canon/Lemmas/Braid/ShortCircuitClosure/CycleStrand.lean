/-
The strands of the geometric braid of the cycle word.
-/
import Canon.Lemmas.Braid.ShortCircuitClosure.CycleWord
import Canon.Lemmas.Braid.ClosedBraid.Reads

/-!
# The strands of the cycle word

The cycle word on `k + 1` strands consists of the letters `k - 1, …, 1, 0` with one exponent.
In its geometric braid the last strand passes across all the others, one in each unit of depth:
between the depths `m` and `m + 1` it exchanges its place with the strand that starts at the
point `k - 1 - m`, and the other strands rest.  This file gives the strands in closed form and
reads off their order.

## Main statements

* `Braid.strand_cycleWord_of_lt`: the strand from a point `x < k` makes the half turn of the
  letter `x`, which starts at the depth `k - 1 - x`.
* `Braid.strand_cycleWord_last`: the strand from the point `k` makes all the half turns in turn.
* `Braid.strand_cycleWord_re_lt`: the strands from the points below `k` keep their order.
* `Braid.strand_cycleWord_false_im_nonpos`, `Braid.strand_cycleWord_false_last_im_pos`: for the
  inverse letters the last strand passes behind the others.
* `Braid.strand_cycleWord_natCast_of_lt`, `Braid.strand_cycleWord_natCast_last`: the places of
  the strands at the integer depths.
-/

namespace Braid

/-- The word of the letters `j - 1, …, 1, 0` on `n` strands begins with the letter `j - 1`. -/
theorem ofFn_descending_succ {n : ℕ} (b : Bool) {j : ℕ} (hj : j + 1 ≤ n - 1) :
    (List.ofFn fun i : Fin (j + 1) =>
      ((⟨j + 1 - 1 - i.val, by have := i.isLt; omega⟩ : Fin (n - 1)), b)) =
      ((⟨j, by omega⟩ : Fin (n - 1)), b) :: List.ofFn fun i : Fin j =>
        ((⟨j - 1 - i.val, by have := i.isLt; omega⟩ : Fin (n - 1)), b) := by
  rw [List.ofFn_succ]
  refine congrArg₂ List.cons (Prod.ext (Fin.ext ?_) rfl) (congrArg List.ofFn (funext fun i =>
    Prod.ext (Fin.ext ?_) rfl))
  · simp only [Fin.val_zero]
    omega
  · simp only [Fin.val_succ]
    omega

/-- The strands of the word of the letters `j - 1, …, 1, 0` on `n` strands: the strand from a
point `x < j` makes the half turn of the letter `x` from the depth `j - 1 - x` on, the strand
from the point `j` makes all the half turns in turn, and the strands from the points above `j`
rest. -/
theorem strand_ofFn_descending {n : ℕ} (b : Bool) {j : ℕ} (hj : j ≤ n - 1) (x : Fin n) (t : ℝ) :
    strand (List.ofFn fun i : Fin j =>
      ((⟨j - 1 - i.val, by have := i.isLt; omega⟩ : Fin (n - 1)), b)) x t =
      if x.val < j then (x.val : ℂ) + 1 / 2 -
          1 / 2 * Complex.exp (turnAngle b (t - ((j - 1 - x.val : ℕ) : ℝ)) * Complex.I)
      else if x.val = j then (j : ℂ) - ∑ m ∈ Finset.range j,
          (1 - Complex.exp (turnAngle b (t - (m : ℝ)) * Complex.I)) / 2
      else (x.val : ℂ) := by
  induction j generalizing x t with
  | zero =>
    rw [List.ofFn_zero, strand_nil, if_neg (Nat.not_lt_zero _)]
    split_ifs with h
    · rw [h, Finset.sum_range_zero, sub_zero]
    · rfl
  | succ j ih =>
    rw [ofFn_descending_succ b hj]
    have hv := adjSwap_val (⟨j, by omega⟩ : Fin (n - 1)) x
    simp only at hv
    rcases le_total t 1 with ht | ht
    · rw [strand_cons_of_le _ _ x ht]
      by_cases h1 : x.val = j
      · rw [halfTurn_left _ (by simpa using h1), if_pos (by omega), h1]
        simp
      · by_cases h2 : x.val = j + 1
        · rw [halfTurn_right _ (by simpa using h2), if_neg (by omega), if_pos h2,
            Finset.sum_range_succ', Finset.sum_eq_zero]
          · simp only [Nat.cast_zero, sub_zero, zero_add]
            push_cast
            ring
          · intro m _
            rw [exp_turnAngle_of_nonpos b (by push_cast; linarith [m.cast_nonneg (α := ℝ)]),
              sub_self, zero_div]
        · rw [halfTurn_other _ (by simpa using h1) (by simpa using h2)]
          by_cases h3 : x.val < j + 1
          · have h4 : (1 : ℝ) ≤ ((j + 1 - 1 - x.val : ℕ) : ℝ) := by
              have : 1 ≤ j + 1 - 1 - x.val := by omega
              exact_mod_cast this
            rw [if_pos h3, exp_turnAngle_of_nonpos b (by linarith)]
            ring
          · rw [if_neg h3, if_neg h2]
    · rw [strand_cons_of_one_le _ _ x ht, ih (by omega), hv]
      by_cases h1 : x.val = j
      · rw [if_pos h1, if_neg (by omega), if_neg (by omega), if_pos (by omega), h1,
          show j + 1 - 1 - j = 0 by omega, Nat.cast_zero, sub_zero,
          exp_turnAngle_of_one_le b ht]
        push_cast
        ring
      · by_cases h2 : x.val = j + 1
        · rw [if_neg h1, if_pos h2, if_neg (lt_irrefl j), if_pos rfl, if_neg (by omega),
            if_pos h2, Finset.sum_range_succ' _ j]
          simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
          rw [exp_turnAngle_of_one_le b ht]
          have e : ∀ m : ℕ, t - 1 - (m : ℝ) = t - ((m : ℝ) + 1) := fun m => by ring
          simp only [e]
          ring
        · rw [if_neg h1, if_neg h2]
          by_cases h3 : x.val < j + 1
          · have h4 : x.val < j := by omega
            have e : t - 1 - ((j - 1 - x.val : ℕ) : ℝ) = t - ((j + 1 - 1 - x.val : ℕ) : ℝ) := by
              have : j + 1 - 1 - x.val = j - 1 - x.val + 1 := by omega
              rw [this]
              push_cast
              ring
            rw [if_pos h4, if_pos h3, e]
          · rw [if_neg (by omega), if_neg (by omega), if_neg h3, if_neg h2]

variable (b : Bool) (k : ℕ)

/-- **The short strands of the cycle word.** The strand from a point `x < k` makes the half turn
of the letter `x`, which starts at the depth `k - 1 - x`. -/
theorem strand_cycleWord_of_lt {x : Fin (k + 1)} (hx : x.val < k) (t : ℝ) :
    strand (cycleWord b k) x t = (x.val : ℂ) + 1 / 2 -
      1 / 2 * Complex.exp (turnAngle b (t - ((k - 1 - x.val : ℕ) : ℝ)) * Complex.I) := by
  have h := strand_ofFn_descending (n := k + 1) b (j := k) le_rfl x t
  rw [if_pos hx] at h
  exact h

/-- **The long strand of the cycle word.** The strand from the point `k` makes the half turns of
all the letters in turn, one in each unit of depth. -/
theorem strand_cycleWord_last {x : Fin (k + 1)} (hx : x.val = k) (t : ℝ) :
    strand (cycleWord b k) x t = (k : ℂ) - ∑ m ∈ Finset.range k,
      (1 - Complex.exp (turnAngle b (t - (m : ℝ)) * Complex.I)) / 2 := by
  have h := strand_ofFn_descending (n := k + 1) b (j := k) le_rfl x t
  rw [if_neg (by omega), if_pos hx] at h
  exact h

/-! ### Coordinates -/

/-- The cosine of the turning angle does not increase with the time. -/
theorem cos_turnAngle_antitone : Antitone fun s => Real.cos (turnAngle b s) := by
  intro s s' h
  simp only [cos_turnAngle]
  exact Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg s))
    (by nlinarith [Real.pi_pos, Real.smoothTransition.le_one s'])
    (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone h) Real.pi_pos.le)

/-- The first coordinate of a short strand of the cycle word. -/
theorem strand_cycleWord_re_of_lt {x : Fin (k + 1)} (hx : x.val < k) (t : ℝ) :
    (strand (cycleWord b k) x t).re = (x.val : ℝ) +
      (1 - Real.cos (turnAngle b (t - ((k - 1 - x.val : ℕ) : ℝ)))) / 2 := by
  rw [strand_cycleWord_of_lt b k hx]
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.mul_re,
    Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
    Complex.exp_ofReal_mul_I_re]
  ring

/-- The second coordinate of a short strand of the cycle word. -/
theorem strand_cycleWord_im_of_lt {x : Fin (k + 1)} (hx : x.val < k) (t : ℝ) :
    (strand (cycleWord b k) x t).im =
      bif b then crossBump (t - ((k - 1 - x.val : ℕ) : ℝ)) / 2
      else -(crossBump (t - ((k - 1 - x.val : ℕ) : ℝ)) / 2) := by
  rw [strand_cycleWord_of_lt b k hx]
  simp only [Complex.sub_im, Complex.add_im, Complex.natCast_im, Complex.mul_im,
    Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
    Complex.exp_ofReal_mul_I_im, sin_turnAngle]
  cases b <;> simp <;> ring

/-- The second coordinate of the long strand of the cycle word. -/
theorem strand_cycleWord_im_last {x : Fin (k + 1)} (hx : x.val = k) (t : ℝ) :
    (strand (cycleWord b k) x t).im =
      bif b then -(∑ m ∈ Finset.range k, crossBump (t - (m : ℝ)) / 2)
      else ∑ m ∈ Finset.range k, crossBump (t - (m : ℝ)) / 2 := by
  rw [strand_cycleWord_last b k hx, Complex.sub_im, Complex.natCast_im, Complex.im_sum]
  have h : ∀ m : ℕ, ((1 - Complex.exp (turnAngle b (t - (m : ℝ)) * Complex.I)) / 2).im =
      -(Real.sin (turnAngle b (t - (m : ℝ))) / 2) := fun m => by
    simp only [Complex.div_ofNat_im, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I_im]
    ring
  simp only [h, sin_turnAngle]
  cases b
  · simp only [cond_false, Finset.sum_neg_distrib]
    ring
  · simp only [cond_true, Finset.sum_neg_distrib]
    simp [neg_div]

/-! ### The order of the strands -/

/-- **The short strands of the cycle word keep their order**: at every depth the strands from
the points below `k` stand from left to right in the order of their starting points. -/
theorem strand_cycleWord_re_lt {x x' : Fin (k + 1)} (hx : x.val < x'.val) (hx' : x'.val < k)
    (t : ℝ) : (strand (cycleWord b k) x t).re < (strand (cycleWord b k) x' t).re := by
  rw [strand_cycleWord_re_of_lt b k (hx.trans hx'), strand_cycleWord_re_of_lt b k hx']
  have h1 : (x.val : ℝ) + 1 ≤ (x'.val : ℝ) := by exact_mod_cast hx
  have h2 : ((k - 1 - x'.val : ℕ) : ℝ) ≤ ((k - 1 - x.val : ℕ) : ℝ) := by
    have : k - 1 - x'.val ≤ k - 1 - x.val := by omega
    exact_mod_cast this
  have h3 := cos_turnAngle_antitone b
    (show t - ((k - 1 - x.val : ℕ) : ℝ) ≤ t - ((k - 1 - x'.val : ℕ) : ℝ) by linarith)
  simp only at h3
  linarith

/-- For the inverse letters the short strands of the cycle word pass on the viewer's side. -/
theorem strand_cycleWord_false_im_nonpos {x : Fin (k + 1)} (hx : x.val < k) (t : ℝ) :
    (strand (cycleWord false k) x t).im ≤ 0 := by
  rw [strand_cycleWord_im_of_lt false k hx, cond_false]
  have := crossBump_nonneg (t - ((k - 1 - x.val : ℕ) : ℝ))
  linarith

/-- For the inverse letters the long strand of the cycle word is strictly behind the plane of
the picture during each of its crossings. -/
theorem strand_cycleWord_false_last_im_pos {x : Fin (k + 1)} (hx : x.val = k) {m : ℕ}
    (hm : m < k) {t : ℝ} (h0 : (m : ℝ) < t) (h1 : t < m + 1) :
    0 < (strand (cycleWord false k) x t).im := by
  rw [strand_cycleWord_im_last false k hx, cond_false]
  exact Finset.sum_pos' (fun m _ => div_nonneg (crossBump_nonneg _) zero_le_two)
    ⟨m, Finset.mem_range.2 hm, div_pos (crossBump_pos (by linarith) (by linarith)) zero_lt_two⟩

/-! ### Integer depths -/

/-- At the depth `m` a short strand of the cycle word is at its starting point `x` if its letter
has not been reached, `m ≤ k - 1 - x`, and at the point `x + 1` otherwise. -/
theorem strand_cycleWord_natCast_of_lt {x : Fin (k + 1)} (hx : x.val < k) (m : ℕ) :
    strand (cycleWord b k) x m = if x.val + m < k then (x.val : ℂ) else (x.val : ℂ) + 1 := by
  rw [strand_cycleWord_of_lt b k hx]
  split_ifs with h
  · have h1 : (m : ℝ) ≤ ((k - 1 - x.val : ℕ) : ℝ) := by
      have : m ≤ k - 1 - x.val := by omega
      exact_mod_cast this
    rw [exp_turnAngle_of_nonpos b (by linarith)]
    ring
  · have h1 : ((k - 1 - x.val : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
      have : k - 1 - x.val + 1 ≤ m := by omega
      exact_mod_cast this
    rw [exp_turnAngle_of_one_le b (by linarith)]
    ring

/-- At the depth `m ≤ k` the long strand of the cycle word is at the point `k - m`. -/
theorem strand_cycleWord_natCast_last {x : Fin (k + 1)} (hx : x.val = k) {m : ℕ} (hm : m ≤ k) :
    strand (cycleWord b k) x m = ((k - m : ℕ) : ℂ) := by
  rw [strand_cycleWord_last b k hx]
  have h : ∀ i ∈ Finset.range k,
      (1 - Complex.exp (turnAngle b ((m : ℝ) - (i : ℝ)) * Complex.I)) / 2 =
        if i < m then 1 else 0 := by
    intro i _
    split_ifs with hi
    · have h1 : (1 : ℝ) ≤ (m : ℝ) - (i : ℝ) := by
        have : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hi
        linarith
      rw [exp_turnAngle_of_one_le b h1]
      norm_num
    · have h1 : (m : ℝ) - (i : ℝ) ≤ 0 := by
        have : (m : ℝ) ≤ (i : ℝ) := by exact_mod_cast not_lt.1 hi
        linarith
      rw [exp_turnAngle_of_nonpos b h1]
      norm_num
  rw [Finset.sum_congr rfl h, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : (Finset.filter (fun i => i < m) (Finset.range k)).card = m := by
    have : Finset.filter (fun i => i < m) (Finset.range k) = Finset.range m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this, Finset.card_range]
  rw [hc, Nat.cast_sub hm]

end Braid
