/-
An inequality between the weights of the labels of a block in two sets of residues.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Arcs of a rotation and their weights

Let `0 < r < p`. The arc `t` consists of the residues modulo `p` of `[t r, (t + 1) r)`, with
indicator `arc p r t`; its distance from the arc `0` is `arcGap p r t`, the number of elements of
the arc `0` outside it.  With `c t = m + arc p r t` the number of labels of the block `t` in a
residue class, the weight of the block `s` in that class is
`2 s (c s)² - c s + 4 c s ∑_{t < s} t (c t)`.  Its total over the arc `0`, scaled by
`m (p - r)`, is at most the total over the other residues scaled by `(m + 1) r`, and less unless
the arc `s` is the arc `0`.

## Main results

* `FarFloer.Cosmetic.arcWeight_le`, `FarFloer.Cosmetic.arcWeight_lt`.
-/

open Finset

namespace FarFloer.Cosmetic

/-- The indicator of the residues modulo `p` of `[t r, (t + 1) r)` at `x`. -/
def arc (p r t x : ℤ) : ℤ :=
  ((t + 1) * r - 1 - x) / p - (t * r - 1 - x) / p

/-- The number of residues of `[0, r)` which are not in the arc `t`, in closed form: the distance
of `t r` to `p ℤ`, cut off at `r` and at `p - r`. -/
def arcGap (p r t : ℤ) : ℤ :=
  min (min (t * r % p) (p - t * r % p)) (min r (p - r))

/-- The weight of the block `s` in the residue class `x`, for `c t = m + arc p r t x`. -/
def arcWeight (p r m : ℤ) (s : ℕ) (x : ℤ) : ℤ :=
  2 * s * (m + arc p r s x) ^ 2 - (m + arc p r s x) +
    4 * (m + arc p r s x) * ∑ t ∈ range s, (t : ℤ) * (m + arc p r t x)

section

variable {p r : ℤ} (hr : 0 < r) (hrp : r < p)

include hr hrp

/-- An indicator takes the values zero and one. -/
theorem arc_nonneg_le_one (t x : ℤ) : 0 ≤ arc p r t x ∧ arc p r t x ≤ 1 := by
  have hp : 0 < p := hr.trans hrp
  have h₁ := Int.emod_add_mul_ediv ((t + 1) * r - 1 - x) p
  have h₂ := Int.emod_add_mul_ediv (t * r - 1 - x) p
  have := Int.emod_nonneg ((t + 1) * r - 1 - x) hp.ne'
  have := Int.emod_lt_of_pos ((t + 1) * r - 1 - x) hp
  have := Int.emod_nonneg (t * r - 1 - x) hp.ne'
  have := Int.emod_lt_of_pos (t * r - 1 - x) hp
  set a := ((t + 1) * r - 1 - x) / p with ha
  set b := (t * r - 1 - x) / p with hb
  refine ⟨?_, ?_⟩ <;> simp only [arc, ← ha, ← hb] <;> nlinarith

/-- The arc `t` is periodic. -/
theorem periodic_arc (t : ℤ) : Function.Periodic (arc p r t) p := fun x => by
  have hp : p ≠ 0 := (hr.trans hrp).ne'
  simp only [arc]
  rw [show (t + 1) * r - 1 - (x + p) = (t + 1) * r - 1 - x + -1 * p by ring,
    show t * r - 1 - (x + p) = t * r - 1 - x + -1 * p by ring,
    Int.add_mul_ediv_right _ _ hp, Int.add_mul_ediv_right _ _ hp]
  ring

omit hr hrp in
/-- The arc `t + u` is the translate by `u r` of the arc `t`. -/
theorem arc_add (t u x : ℤ) : arc p r (t + u) (x + u * r) = arc p r t x := by
  simp only [arc]
  congr 2 <;> ring

/-- The arc `0` consists of the residues less than `r`. -/
theorem arc_zero {x : ℤ} (hx : 0 ≤ x) (hxp : x < p) :
    arc p r 0 x = if x < r then 1 else 0 := by
  have hp : 0 < p := hr.trans hrp
  have h₂ : (0 * r - 1 - x) / p = -1 := by
    rw [show 0 * r - 1 - x = p - 1 - x + -1 * p by ring, Int.add_mul_ediv_right _ _ hp.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    rfl
  simp only [arc, h₂, zero_add, one_mul]
  split_ifs with h
  · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    rfl
  · rw [show r - 1 - x = p + r - 1 - x + -1 * p by ring, Int.add_mul_ediv_right _ _ hp.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    rfl

omit hr hrp in
/-- A sum over a period does not see a translation. -/
theorem sum_range_periodic {f : ℤ → ℤ} {n : ℕ} (hf : Function.Periodic f n) (k : ℤ) :
    ∑ i ∈ range n, f (i + k) = ∑ i ∈ range n, f i := by
  have step : ∀ k : ℤ, ∑ i ∈ range n, f (i + (k + 1)) = ∑ i ∈ range n, f (i + k) := by
    intro k
    have h := (sum_range_succ (fun i : ℕ => f (i + k)) n).symm.trans
      (sum_range_succ' (fun i : ℕ => f (i + k)) n)
    simp only [Nat.cast_zero, zero_add] at h
    rw [show f ((n : ℤ) + k) = f k by rw [add_comm]; exact hf k] at h
    calc ∑ i ∈ range n, f (i + (k + 1)) = ∑ i ∈ range n, f (((i + 1 : ℕ) : ℤ) + k) := by
          refine sum_congr rfl fun i _ => ?_
          push_cast
          ring_nf
      _ = ∑ i ∈ range n, f (i + k) := (add_right_cancel h).symm
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih]
  | pred i ih => rw [← ih, ← step (-i - 1)]; simp

/-- The residues before `k r` in `[0, r)`, counted with the turns. -/
theorem sum_ediv_range (k : ℤ) :
    ∑ i ∈ range r.toNat, (k * r - 1 - i) / p = r * (k * r / p) - max 0 (r - k * r % p) := by
  have hp : 0 < p := hr.trans hrp
  have hv₀ := Int.emod_nonneg (k * r) hp.ne'
  have hv₁ := Int.emod_lt_of_pos (k * r) hp
  set v := k * r % p with hv
  have hk : k * r = v + k * r / p * p := by
    rw [hv, mul_comm (k * r / p) p]
    exact (Int.emod_add_mul_ediv _ _).symm
  have hterm : ∀ i ∈ range r.toNat,
      (k * r - 1 - (i : ℤ)) / p = k * r / p - if (i : ℤ) < v then 0 else 1 := by
    intro i hi
    have : (i : ℤ) < r := by simp at hi; omega
    rw [show k * r - 1 - (i : ℤ) = v - 1 - i + k * r / p * p by linear_combination hk,
      Int.add_mul_ediv_right _ _ hp.ne']
    split_ifs
    · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      ring
    · rw [show v - 1 - (i : ℤ) = p + v - 1 - i + -1 * p by ring,
        Int.add_mul_ediv_right _ _ hp.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      ring
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    Int.toNat_of_nonneg hr.le]
  congr 1
  have : ∀ n : ℕ, ∑ i ∈ range n, (if (i : ℤ) < v then (0 : ℤ) else 1) = max 0 (n - v) := by
    intro n
    induction n with
    | zero => simp; omega
    | succ n ih => rw [sum_range_succ, ih]; push_cast; split_ifs <;> omega
  rw [this, Int.toNat_of_nonneg hr.le]

omit hr hrp in
/-- The residue of `(t + u) r`. -/
theorem emod_add_cases (hp : 0 < p) (t u : ℤ) :
    (t + u) * r % p = t * r % p + u * r % p ∨ (t + u) * r % p = t * r % p + u * r % p - p := by
  have h := Int.add_emod (t * r) (u * r) p
  rw [← add_mul] at h
  have := Int.emod_nonneg (t * r) hp.ne'
  have := Int.emod_lt_of_pos (t * r) hp
  have := Int.emod_nonneg (u * r) hp.ne'
  have := Int.emod_lt_of_pos (u * r) hp
  rcases lt_or_ge (t * r % p + u * r % p) p with hlt | hge
  · exact Or.inl (h.trans (Int.emod_eq_of_lt (by omega) hlt))
  · refine Or.inr (h.trans ?_)
    rw [show t * r % p + u * r % p = t * r % p + u * r % p - p + 1 * p by ring,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    ring

/-- The arcs `t` and `0` share `r - arcGap t` residues. -/
theorem sum_arc (t : ℤ) : ∑ i ∈ range r.toNat, arc p r t i = r - arcGap p r t := by
  have hp : 0 < p := hr.trans hrp
  simp only [arc, sum_sub_distrib]
  rw [sum_ediv_range hr hrp (t + 1), sum_ediv_range hr hrp t]
  have h₁ := Int.emod_add_mul_ediv ((t + 1) * r) p
  have h₂ := Int.emod_add_mul_ediv (t * r) p
  have := Int.emod_nonneg (t * r) hp.ne'
  have := Int.emod_lt_of_pos (t * r) hp
  have h1 : 1 * r % p = r := by rw [one_mul, Int.emod_eq_of_lt hr.le hrp]
  simp only [arcGap]
  rcases emod_add_cases (r := r) hp t 1 with h | h
  · rw [h1] at h
    have hq : (t + 1) * r / p = t * r / p := mul_left_cancel₀ hp.ne' (by linarith)
    have := Int.emod_lt_of_pos ((t + 1) * r) hp
    rw [hq]
    omega
  · rw [h1] at h
    have hq : (t + 1) * r / p = t * r / p + 1 := mul_left_cancel₀ hp.ne' (by linarith)
    have := Int.emod_nonneg ((t + 1) * r) hp.ne'
    rw [hq, mul_add, mul_one]
    omega

/-- The gap vanishes at the arc `0`. -/
theorem arcGap_zero : arcGap p r 0 = 0 := by
  simp [arcGap]
  omega

/-- The gap is not negative. -/
theorem arcGap_nonneg (t : ℤ) : 0 ≤ arcGap p r t := by
  have := Int.emod_nonneg (t * r) (hr.trans hrp).ne'
  have := Int.emod_lt_of_pos (t * r) (hr.trans hrp)
  simp only [arcGap]
  omega

/-- The gap is even. -/
theorem arcGap_neg (t : ℤ) : arcGap p r (-t) = arcGap p r t := by
  have hp : 0 < p := hr.trans hrp
  have := Int.emod_nonneg (t * r) hp.ne'
  have := Int.emod_lt_of_pos (t * r) hp
  have := Int.emod_nonneg (-t * r) hp.ne'
  have := Int.emod_lt_of_pos (-t * r) hp
  have h := emod_add_cases (r := r) hp (-t) t
  simp only [neg_add_cancel, zero_mul, Int.zero_emod] at h
  simp only [arcGap]
  omega

/-- The gap is subadditive. -/
theorem arcGap_add_le (t u : ℤ) : arcGap p r (t + u) ≤ arcGap p r t + arcGap p r u := by
  have hp : 0 < p := hr.trans hrp
  have := Int.emod_nonneg (t * r) hp.ne'
  have := Int.emod_lt_of_pos (t * r) hp
  have := Int.emod_nonneg (u * r) hp.ne'
  have := Int.emod_lt_of_pos (u * r) hp
  have := Int.emod_nonneg ((t + u) * r) hp.ne'
  have := Int.emod_lt_of_pos ((t + u) * r) hp
  have := emod_add_cases (r := r) hp t u
  simp only [arcGap]
  omega

/-- Reflected gaps differ by at most the gap at the centre of reflection. -/
theorem abs_arcGap_sub_le (s t : ℤ) : |arcGap p r t - arcGap p r (s - t)| ≤ arcGap p r s := by
  rw [abs_sub_le_iff]
  have h₁ := arcGap_add_le hr hrp s (t - s)
  have h₂ := arcGap_add_le hr hrp s (-t)
  rw [show s + (t - s) = t by ring, ← arcGap_neg hr hrp (t - s), neg_sub] at h₁
  rw [show s + -t = s - t by ring, arcGap_neg hr hrp t] at h₂
  omega

/-- The first moment of the gaps: the arcs `0, …, s - 1` tile `[0, s r)`. -/
theorem mul_sum_arcGap (s : ℕ) :
    p * ∑ t ∈ range s, arcGap p r t =
      s * r * (p - r) + r * (s * r % p) - p * min r (s * r % p) := by
  have hsum : ∑ t ∈ range s, (r - arcGap p r t) =
      ∑ i ∈ range r.toNat, ((s * r - 1 - i) / p - (0 * r - 1 - i) / p) := by
    refine ((sum_congr (s₁ := range s) rfl fun t _ => (sum_arc hr hrp (t : ℤ)).symm).trans
      sum_comm).trans ?_
    refine sum_congr rfl fun i _ => ?_
    simpa [arc] using sum_range_sub (fun t : ℕ => ((t : ℤ) * r - 1 - i) / p) s
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    sum_ediv_range hr hrp, sum_ediv_range hr hrp] at hsum
  simp only [zero_mul, Int.zero_emod, Int.zero_ediv, mul_zero, sub_zero,
    max_eq_right hr.le] at hsum
  have hv := Int.emod_add_mul_ediv ((s : ℤ) * r) p
  have hmax : max 0 (r - (s : ℤ) * r % p) = r - min r ((s : ℤ) * r % p) := by omega
  rw [hmax] at hsum
  linear_combination (-p) * hsum - r * hv

/-- The gaps weighted by their distance from the middle. -/
theorem two_mul_sum_sub_mul_arcGap_le (n : ℕ) :
    4 * ∑ i ∈ range n, ((n : ℤ) - 1 - 2 * i) * arcGap p r (i + 1) ≤
      arcGap p r (n + 1) * ((n : ℤ) + 1) ^ 2 := by
  set d := arcGap p r (n + 1) with hd
  have hrefl : ∑ i ∈ range n, ((n : ℤ) - 1 - 2 * i) * arcGap p r (i + 1) =
      -∑ i ∈ range n, ((n : ℤ) - 1 - 2 * i) * arcGap p r (n + 1 - (i + 1)) := by
    rw [← sum_range_reflect, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hc : ((n - 1 - i : ℕ) : ℤ) = n - 1 - i := by simp at hi; omega
    rw [hc, show (n : ℤ) - 1 - i + 1 = n + 1 - (i + 1) by ring]
    ring
  have hle : ∑ i ∈ range n,
      ((n : ℤ) - 1 - 2 * i) * (arcGap p r (i + 1) - arcGap p r (n + 1 - (i + 1))) ≤
      ∑ i ∈ range n, |(n : ℤ) - 1 - 2 * i| * d := by
    refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_arcGap_sub_le hr hrp _ _) (abs_nonneg _)
  have habs : ∀ n : ℕ, 2 * ∑ i ∈ range n, |(n : ℤ) - 1 - 2 * i| ≤ ((n : ℤ) + 1) ^ 2 := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih _ =>
      rw [sum_range_succ', sum_range_succ]
      have e : ∀ i : ℕ,
          |((k + 2 : ℕ) : ℤ) - 1 - 2 * ((i + 1 : ℕ) : ℤ)| = |(k : ℤ) - 1 - 2 * i| := by
        intro i
        congr 1
        push_cast
        ring
      simp only [e]
      push_cast
      rw [show (k : ℤ) + 2 - 1 - 0 = k + 1 by ring,
        abs_of_nonneg (show (0 : ℤ) ≤ k + 1 by omega),
        show (k : ℤ) - 1 - 2 * (k : ℤ) = -(k + 1) by ring, abs_neg,
        abs_of_nonneg (show (0 : ℤ) ≤ k + 1 by omega)]
      nlinarith
  rw [← Finset.sum_mul] at hle
  simp only [mul_sub, sum_sub_distrib] at hle
  have := mul_le_mul_of_nonneg_right (habs n) (hd ▸ arcGap_nonneg hr hrp _ : 0 ≤ d)
  linarith

/-- The arcs `s` and `t` share `r - arcGap (s - t)` residues. -/
theorem sum_arc_mul_arc (s t : ℤ) :
    ∑ i ∈ range p.toNat, arc p r s i * arc p r t i = r - arcGap p r (s - t) := by
  have hp : 0 < p := hr.trans hrp
  have hper : Function.Periodic (fun x => arc p r s x * arc p r t x) (p.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hp.le]
    exact (periodic_arc hr hrp s).mul (periodic_arc hr hrp t)
  rw [← sum_range_periodic hper (t * r), ← sum_arc hr hrp (s - t)]
  symm
  refine (sum_subset_zero_on_sdiff (fun i hi => ?_) ?_ ?_)
  · simp only [mem_range] at hi ⊢
    omega
  · intro i hi
    simp only [mem_sdiff, mem_range, not_lt] at hi
    have h0 := arc_zero hr hrp (x := (i : ℤ)) (by omega) (by omega)
    rw [if_neg (by omega)] at h0
    have := arc_add (p := p) (r := r) 0 t i
    rw [zero_add] at this
    rw [this, h0, mul_zero]
  · intro i hi
    rw [mem_range] at hi
    have h0 := arc_zero hr hrp (x := (i : ℤ)) (by omega) (by omega)
    rw [if_pos (by omega)] at h0
    have h1 := arc_add (p := p) (r := r) 0 t i
    have h2 := arc_add (p := p) (r := r) (s - t) t i
    rw [zero_add] at h1
    rw [sub_add_cancel] at h2
    rw [h1, h2, h0, mul_one]

end

variable {p r m : ℤ}

/-- The total weight of a set of classes in terms of the arcs they meet. -/
theorem sum_arcWeight (hr : 0 < r) (hrp : r < p) (s : ℕ) (S : Finset ℕ) :
    ∑ i ∈ S, arcWeight p r m s i =
      (2 * s * m ^ 2 - m) * S.card + (2 * s * (2 * m + 1) - 1) * ∑ i ∈ S, arc p r s i +
      4 * ∑ t ∈ range s, (t : ℤ) * (m ^ 2 * S.card + m * ∑ i ∈ S, arc p r s i +
        m * ∑ i ∈ S, arc p r t i + ∑ i ∈ S, arc p r s i * arc p r t i) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S hi ih =>
    have hsq : arc p r s i ^ 2 = arc p r s i := by
      have := arc_nonneg_le_one hr hrp (s : ℤ) i
      rcases (by omega : arc p r s i = 0 ∨ arc p r s i = 1) with h | h <;> rw [h] <;> rfl
    have hi' : arcWeight p r m s i =
        (2 * s * m ^ 2 - m) + (2 * s * (2 * m + 1) - 1) * arc p r s i +
        4 * ∑ t ∈ range s, (t : ℤ) * (m ^ 2 + m * arc p r s i + m * arc p r t i +
          arc p r s i * arc p r t i) := by
      have h : (m + arc p r s i) * ∑ t ∈ range s, (t : ℤ) * (m + arc p r t i) =
          ∑ t ∈ range s, (t : ℤ) * (m ^ 2 + m * arc p r s i + m * arc p r t i +
            arc p r s i * arc p r t i) := by
        rw [mul_sum]
        exact sum_congr rfl fun t _ => by ring
      rw [arcWeight]
      linear_combination 4 * h + (2 * (s : ℤ)) * hsq
    have hadd : ∑ t ∈ range s, (t : ℤ) * (m ^ 2 * (cons i S hi).card +
          m * ∑ j ∈ cons i S hi, arc p r s j + m * ∑ j ∈ cons i S hi, arc p r t j +
          ∑ j ∈ cons i S hi, arc p r s j * arc p r t j) =
        ∑ t ∈ range s, (t : ℤ) * (m ^ 2 + m * arc p r s i + m * arc p r t i +
          arc p r s i * arc p r t i) +
        ∑ t ∈ range s, (t : ℤ) * (m ^ 2 * S.card + m * ∑ j ∈ S, arc p r s j +
          m * ∑ j ∈ S, arc p r t j + ∑ j ∈ S, arc p r s j * arc p r t j) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      simp only [sum_cons, card_cons]
      push_cast
      ring
    rw [hadd, sum_cons, sum_cons, card_cons, ih, hi']
    push_cast
    ring

/-- The moments of the gaps which the bound for a block uses. -/
theorem sum_mul_arcGap (hr : 0 < r) (hrp : r < p) (n : ℕ) :
    2 * ∑ t ∈ range (n + 1), (t : ℤ) * arcGap p r t =
      (n + 1 : ℕ) * (∑ t ∈ range (n + 1), arcGap p r t) -
        ∑ i ∈ range n, ((n : ℤ) - 1 - 2 * i) * arcGap p r (i + 1) ∧
    ∑ t ∈ range (n + 1), (t : ℤ) * arcGap p r ((n + 1 : ℕ) - t) =
      (n + 1 : ℕ) * (∑ t ∈ range (n + 1), arcGap p r t) -
        ∑ t ∈ range (n + 1), (t : ℤ) * arcGap p r t := by
  simp only [sum_range_succ' _ n, Nat.cast_zero, zero_mul, add_zero, arcGap_zero hr hrp, mul_sum]
  constructor
  · rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by push_cast; ring
  · rw [← sum_range_reflect, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hc : ((n - 1 - i + 1 : ℕ) : ℤ) = n - i := by simp at hi; omega
    rw [hc]
    push_cast
    rw [show (n : ℤ) + 1 - (n - i) = i + 1 by ring]
    ring

/-- The first-order term of the sum of the gaps is at most the last gap. -/
theorem first_order_le_arcGap (hr : 0 < r) (hrp : r < p) (t : ℤ) :
    p * min r (t * r % p) - r * (t * r % p) ≤ p * arcGap p r t := by
  have hp : 0 < p := hr.trans hrp
  have hv₀ := Int.emod_nonneg (t * r) hp.ne'
  have hv₁ := Int.emod_lt_of_pos (t * r) hp
  simp only [arcGap]
  set v := t * r % p
  rcases le_or_gt v r with h | h
  · rw [min_eq_right h]
    rcases le_or_gt v (p - r) with h' | h'
    · rw [show min (min v (p - v)) (min r (p - r)) = v by omega]
      linarith [mul_nonneg hr.le hv₀]
    · rw [show min (min v (p - v)) (min r (p - r)) = p - r by omega]
      linarith [mul_nonneg (show (0 : ℤ) ≤ p - r by omega) (show (0 : ℤ) ≤ p - v by omega)]
  · rw [min_eq_left h.le]
    rcases le_or_gt r (p - v) with h' | h'
    · rw [show min (min v (p - v)) (min r (p - r)) = r by omega]
      linarith [mul_nonneg hr.le hv₀]
    · rw [show min (min v (p - v)) (min r (p - r)) = p - v by omega]
      linarith [mul_nonneg (show (0 : ℤ) ≤ p - r by omega) (show (0 : ℤ) ≤ p - v by omega)]

/-- The bound for the two totals of the weights of a block. -/
theorem arcWeight_sub_le (hr : 0 < r) (hrp : r < p) (hm : 1 ≤ m) {s : ℕ} (hs : 0 < s) :
    2 * (m * (p - r) * ∑ i ∈ range r.toNat, arcWeight p r m s i -
        (m + 1) * r * ∑ i ∈ Ico r.toNat p.toNat, arcWeight p r m s i) ≤
      arcGap p r s * ((s : ℤ) ^ 2 * ((m + 1) * (m * p + 2 * r) - 4 * m * (m * p + r))
        + 2 * (m * p + r) - 4 * s * (m + 1) * r) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  obtain ⟨hD1, hrev⟩ := sum_mul_arcGap hr hrp n
  have hQ := two_mul_sum_sub_mul_arcGap_le hr hrp n
  have hD0 := mul_sum_arcGap hr hrp (n + 1)
  have hp : 0 < p := hr.trans hrp
  have hv := first_order_le_arcGap hr hrp ((n + 1 : ℕ) : ℤ)
  have hT : ∀ t : ℤ, ∑ i ∈ Ico r.toNat p.toNat, arc p r t i = arcGap p r t := fun t => by
    have hall : ∑ i ∈ range p.toNat, arc p r t i = r := by
      have := sum_arc_mul_arc hr hrp t t
      rw [sub_self, arcGap_zero hr hrp, sub_zero] at this
      refine Eq.trans (sum_congr rfl fun i _ => ?_) this
      have := arc_nonneg_le_one hr hrp t i
      rcases (by omega : arc p r t i = 0 ∨ arc p r t i = 1) with h | h <;> rw [h] <;> rfl
    rw [sum_Ico_eq_sub _ (show r.toNat ≤ p.toNat by omega), hall, sum_arc hr hrp]
    ring
  have hTX : ∀ t : ℤ, ∑ i ∈ Ico r.toNat p.toNat, arc p r (n + 1 : ℕ) i * arc p r t i =
      r - arcGap p r ((n + 1 : ℕ) - t) -
        ∑ i ∈ range r.toNat, arc p r (n + 1 : ℕ) i * arc p r t i := fun t => by
    rw [sum_Ico_eq_sub _ (show r.toNat ≤ p.toNat by omega), sum_arc_mul_arc hr hrp]
  have hX : ∀ t : ℤ,
      ∑ i ∈ range r.toNat, arc p r (n + 1 : ℕ) i * arc p r t i ≤ r - arcGap p r t := fun t => by
    rw [← sum_arc hr hrp t]
    refine sum_le_sum fun i _ => ?_
    exact mul_le_of_le_one_left (arc_nonneg_le_one hr hrp t i).1 (arc_nonneg_le_one hr hrp _ i).2
  -- the bracket of one arc, with the shared residues at their greatest
  have hsum : ∑ t ∈ range (n + 1), (t : ℤ) *
      (m * (p - r) * (m ^ 2 * r + m * (r - arcGap p r (n + 1 : ℕ)) + m * (r - arcGap p r t) +
          ∑ i ∈ range r.toNat, arc p r (n + 1 : ℕ) i * arc p r t i) -
        (m + 1) * r * (m ^ 2 * (p - r) + m * arcGap p r (n + 1 : ℕ) + m * arcGap p r t +
          (r - arcGap p r ((n + 1 : ℕ) - t) -
            ∑ i ∈ range r.toNat, arc p r (n + 1 : ℕ) i * arc p r t i))) ≤
      ∑ t ∈ range (n + 1), (t : ℤ) * (-(m * (m * p + r)) * arcGap p r (n + 1 : ℕ) +
        (m + 1) * (m * r * (p - r) - (m * p + r) * arcGap p r t) +
        (m + 1) * r * arcGap p r ((n + 1 : ℕ) - t)) := by
    refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg t)
    have h := mul_le_mul_of_nonneg_left (hX t) (by nlinarith : 0 ≤ m * p + r)
    linarith
  have hbound : ∑ t ∈ range (n + 1), (t : ℤ) * (-(m * (m * p + r)) * arcGap p r (n + 1 : ℕ) +
        (m + 1) * (m * r * (p - r) - (m * p + r) * arcGap p r t) +
        (m + 1) * r * arcGap p r ((n + 1 : ℕ) - t)) =
      (-(m * (m * p + r)) * arcGap p r (n + 1 : ℕ) + (m + 1) * (m * r * (p - r))) *
          (∑ t ∈ range (n + 1), (t : ℤ)) -
        (m + 1) * (m * p + r) * (∑ t ∈ range (n + 1), (t : ℤ) * arcGap p r t) +
        (m + 1) * r * (∑ t ∈ range (n + 1), (t : ℤ) * arcGap p r ((n + 1 : ℕ) - t)) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  have hE : ∀ N : ℕ, 2 * ∑ t ∈ range N, (t : ℤ) = (N : ℤ) * (N - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  have hsplit : ∀ (u v : ℤ) (f g : ℕ → ℤ),
      u * ∑ t ∈ range (n + 1), (t : ℤ) * f t - v * ∑ t ∈ range (n + 1), (t : ℤ) * g t =
        ∑ t ∈ range (n + 1), (t : ℤ) * (u * f t - v * g t) := by
    intro u v f g
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [hbound, hrev, ← hsplit] at hsum
  rw [sum_arcWeight hr hrp, sum_arcWeight hr hrp, card_range, Nat.card_Ico,
    Nat.cast_sub (show r.toNat ≤ p.toNat by omega), Int.toNat_of_nonneg hp.le,
    Int.toNat_of_nonneg hr.le]
  simp only [sum_arc hr hrp, hT, hTX]
  have h₂ := mul_le_mul_of_nonneg_left hv
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℤ) ≤ 4)
      (mul_nonneg (by omega : (0 : ℤ) ≤ m + 1) (by omega : (0 : ℤ) ≤ m)))
      (by omega : (0 : ℤ) ≤ (n : ℤ) + 1))
  have h₃ := mul_le_mul_of_nonneg_left hQ
    (mul_nonneg (by omega : (0 : ℤ) ≤ m + 1) (by nlinarith : (0 : ℤ) ≤ m * p + r + r))
  have e₁ := congrArg (fun x => 4 * (-(m * (m * p + r)) * arcGap p r (n + 1 : ℕ) +
    (m + 1) * (m * r * (p - r))) * x) (hE (n + 1))
  have e₂ := congrArg (fun x => 4 * ((m + 1) * (m * p + r) + (m + 1) * r) * x) hD1
  have e₃ := congrArg (fun x => 4 * (m + 1) * m * ((n + 1 : ℕ) : ℤ) * x) hD0
  push_cast at hsum e₁ e₂ e₃ h₂ h₃ ⊢
  linarith

/-- The factor of the bound is negative. -/
theorem arcWeight_factor_neg (hr : 0 < r) (hrp : r < p) (hm : 1 ≤ m) {s : ℤ} (hs : 1 ≤ s) :
    s ^ 2 * ((m + 1) * (m * p + 2 * r) - 4 * m * (m * p + r)) + 2 * (m * p + r)
      - 4 * s * (m + 1) * r < 0 := by
  set x := (m + 1) * (m * p + 2 * r) - 4 * m * (m * p + r) with hx
  have hx0 : x ≤ 0 := by
    have h₁ : (1 - 3 * m) * (m * p) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by nlinarith)
    have h₂ : (1 - m) * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hr.le
    linarith
  have h₁ : s ^ 2 * x ≤ x := by nlinarith [one_le_pow₀ hs (n := 2)]
  have h₂ : x + 2 * (m * p + r) ≤ 2 * r := by
    have : (1 - m) * (3 * (m * p) + 2 * r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by nlinarith)
    nlinarith
  nlinarith [mul_le_mul hs (show (2 : ℤ) ≤ m + 1 by omega) (by norm_num) (by omega)]

/-- **The weights of a block**: the total over the residues below `r`, relative to `(m + 1) r`,
is at most the total over the others, relative to `m (p - r)`. -/
theorem arcWeight_le (hr : 0 < r) (hrp : r < p) (hm : 1 ≤ m) {s : ℕ} (hs : 0 < s) :
    m * (p - r) * ∑ i ∈ range r.toNat, arcWeight p r m s i ≤
      (m + 1) * r * ∑ i ∈ Ico r.toNat p.toNat, arcWeight p r m s i := by
  have := arcWeight_sub_le hr hrp hm hs
  have := mul_nonpos_of_nonneg_of_nonpos (arcGap_nonneg hr hrp s)
    (arcWeight_factor_neg hr hrp hm (show (1 : ℤ) ≤ s by omega)).le
  linarith

/-- The totals differ when the arc `s` is not the arc `0`. -/
theorem arcWeight_lt (hr : 0 < r) (hrp : r < p) (hm : 1 ≤ m) {s : ℕ} (hs : 0 < s)
    (hps : ¬ p ∣ s * r) :
    m * (p - r) * ∑ i ∈ range r.toNat, arcWeight p r m s i <
      (m + 1) * r * ∑ i ∈ Ico r.toNat p.toNat, arcWeight p r m s i := by
  have := arcWeight_sub_le hr hrp hm hs
  have hpos : 0 < arcGap p r s := by
    have := Int.emod_nonneg ((s : ℤ) * r) (hr.trans hrp).ne'
    have := Int.emod_lt_of_pos ((s : ℤ) * r) (hr.trans hrp)
    have : (s : ℤ) * r % p ≠ 0 := fun h => hps (Int.dvd_of_emod_eq_zero h)
    simp only [arcGap]
    omega
  have := mul_neg_of_pos_of_neg hpos (arcWeight_factor_neg hr hrp hm (show (1 : ℤ) ≤ s by omega))
  linarith

end FarFloer.Cosmetic
