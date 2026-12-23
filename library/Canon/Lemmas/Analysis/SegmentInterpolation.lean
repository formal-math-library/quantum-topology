/-
The interpolation of a first derivative between a function and its second derivative on segments.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interpolation on segments and rates of decay

Along a segment let `φ` be the squared norm of a section and `ψ` that of its covariant derivative.
Then `φ'' ≥ 2 ψ - 2 M B` and `|ψ'| ≤ 2 B √ψ`, where `M` bounds the section and `B` its second
derivative, and this alone bounds `ψ` in the middle by `M B` and `M²`.  Applied to every order of
differentiation this makes the exponential rates of decay concave in the order, so that a rate
which is not negative cannot drop.

## Main results

* `SegmentInterpolation.le_of_deriv2`: the interpolation inequality.
* `SegmentInterpolation.half_rate_all_orders`: rates that interpolate do not drop with the order.
-/

open Set

noncomputable section

namespace SegmentInterpolation

/-- The square root of a function whose derivative is at most `2 B` times that root decreases at
the rate `B` at most. -/
theorem sqrt_sub_le_sqrt {ψ ψ' : ℝ → ℝ} {ρ B : ℝ} (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (hψ : ∀ s ∈ Icc (-ρ) ρ, HasDerivAt ψ (ψ' s) s) (h0 : ∀ s ∈ Icc (-ρ) ρ, 0 ≤ ψ s)
    (hb : ∀ s ∈ Icc (-ρ) ρ, |ψ' s| ≤ 2 * B * Real.sqrt (ψ s)) {s : ℝ} (hs : s ∈ Icc (-ρ) ρ) :
    Real.sqrt (ψ 0) - B * |s| ≤ Real.sqrt (ψ s) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : ∀ u ∈ Icc (-ρ) ρ, 0 < ψ u + ε ^ 2 := fun u hu =>
    lt_add_of_nonneg_of_lt (h0 u hu) (pow_pos hε 2)
  have hd : ∀ u ∈ Icc (-ρ) ρ, HasDerivWithinAt (fun u => Real.sqrt (ψ u + ε ^ 2))
      (ψ' u / (2 * Real.sqrt (ψ u + ε ^ 2))) (Icc (-ρ) ρ) u := fun u hu =>
    (((hψ u hu).add_const _).sqrt (hpos u hu).ne').hasDerivWithinAt
  have hbd : ∀ u ∈ Icc (-ρ) ρ, ‖ψ' u / (2 * Real.sqrt (ψ u + ε ^ 2))‖ ≤ B := by
    intro u hu
    have hr : 0 < Real.sqrt (ψ u + ε ^ 2) := Real.sqrt_pos.2 (hpos u hu)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos two_pos hr),
      div_le_iff₀ (mul_pos two_pos hr)]
    have hle : Real.sqrt (ψ u) ≤ Real.sqrt (ψ u + ε ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
    nlinarith [hb u hu]
  have h0mem : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨neg_nonpos.2 hρ, hρ⟩
  have h := (convex_Icc (-ρ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd h0mem hs
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have h1 : Real.sqrt (ψ 0) ≤ Real.sqrt (ψ 0 + ε ^ 2) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have h2 : Real.sqrt (ψ s + ε ^ 2) ≤ Real.sqrt (ψ s) + ε := by
    refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (h0 s hs), Real.sqrt_nonneg (ψ s)]
  linarith [(abs_le.1 h).1]

/-- **Interpolation on a segment.**  If `0 ≤ φ ≤ M²`, `φ'' ≥ 2 ψ - 2 M B` and `|ψ'| ≤ 2 B √ψ` on
`[-h, h]`, then `ψ 0 ≤ 8 M B + 4 M² / h²`. -/
theorem le_of_deriv2 {φ φ' φ'' ψ ψ' : ℝ → ℝ} {h M B : ℝ} (hh : 0 < h) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hφ : ∀ s ∈ Icc (-h) h, HasDerivAt φ (φ' s) s)
    (hφ' : ∀ s ∈ Icc (-h) h, HasDerivAt φ' (φ'' s) s)
    (hψ : ∀ s ∈ Icc (-h) h, HasDerivAt ψ (ψ' s) s)
    (hφ0 : ∀ s ∈ Icc (-h) h, 0 ≤ φ s ∧ φ s ≤ M ^ 2)
    (hψ0 : ∀ s ∈ Icc (-h) h, 0 ≤ ψ s)
    (hlow : ∀ s ∈ Icc (-h) h, 2 * ψ s - 2 * M * B ≤ φ'' s)
    (hψ' : ∀ s ∈ Icc (-h) h, |ψ' s| ≤ 2 * B * Real.sqrt (ψ s)) :
    ψ 0 ≤ 8 * M * B + 4 * M ^ 2 / h ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc (-h) h := ⟨by linarith, hh.le⟩
  set p := Real.sqrt (ψ 0)
  have hp : p ^ 2 = ψ 0 := Real.sq_sqrt (hψ0 0 h0)
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have key : ∀ r, 0 ≤ r → r ≤ h → B * r ≤ p / 2 → (p ^ 2 / 2 - 2 * M * B) * r ^ 2 ≤ 2 * M ^ 2 := by
    intro r hr hrh hBr
    set c := p ^ 2 / 2 - 2 * M * B
    have hm : ∀ s ∈ Icc (-r) r, s ∈ Icc (-h) h := fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hc : ∀ s ∈ Icc (-r) r, c ≤ φ'' s := by
      intro s hs
      have h1 := sqrt_sub_le_sqrt hh.le hB hψ hψ0 hψ' (hm s hs)
      have hab : B * |s| ≤ p / 2 :=
        (mul_le_mul_of_nonneg_left (abs_le.2 ⟨hs.1, hs.2⟩) hB).trans hBr
      have h2 : p / 2 ≤ Real.sqrt (ψ s) := by linarith
      have h3 : (p / 2) ^ 2 ≤ ψ s := by
        rw [← Real.sq_sqrt (hψ0 s (hm s hs))]
        exact pow_le_pow_left₀ (by linarith) h2 2
      have h4 := hlow s (hm s hs)
      linarith [show (p / 2) ^ 2 = p ^ 2 / 4 by ring, show c = p ^ 2 / 2 - 2 * M * B from rfl]
    have hd : ∀ s ∈ Icc (-r) r, HasDerivAt (fun s => φ s - c / 2 * s ^ 2) (φ' s - c * s) s := by
      intro s hs
      refine ((hφ s (hm s hs)).fun_sub
        (((hasDerivAt_id' s).fun_pow 2).const_mul (c / 2))).congr_deriv ?_
      simp
      ring
    have hd' : ∀ s ∈ Icc (-r) r, HasDerivAt (fun s => φ' s - c * s) (φ'' s - c) s := by
      intro s hs
      simpa using (hφ' s (hm s hs)).fun_sub ((hasDerivAt_id' s).const_mul c)
    have hconv : ConvexOn ℝ (Icc (-r) r) fun s => φ s - c / 2 * s ^ 2 :=
      convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => (hd' s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => by linarith [hc s (interior_subset hs)])
    have hrr : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
    have hrl : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
    have h5 := hconv.2 hrl hrr (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul, mul_neg, neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero, neg_sq] at h5
    nlinarith [(hφ0 0 h0).1, (hφ0 r (hm r hrr)).2, (hφ0 (-r) (hm _ hrl)).2]
  rw [← hp]
  rcases le_or_gt (B * h) (p / 2) with hcase | hcase
  · have h1 := key h hh.le le_rfl hcase
    have h2 : p ^ 2 / 2 - 2 * M * B ≤ 2 * M ^ 2 / h ^ 2 := by
      rwa [le_div_iff₀ (by positivity)]
    have h3 : 4 * M ^ 2 / h ^ 2 = 2 * (2 * M ^ 2 / h ^ 2) := by ring
    nlinarith [mul_nonneg hM hB]
  · have hB0 : 0 < B := pos_of_mul_pos_left ((by linarith : (0 : ℝ) ≤ p / 2).trans_lt hcase) hh.le
    have hr : p / (2 * B) ≤ h := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h1 := key (p / (2 * B)) (by positivity) hr (le_of_eq (by field_simp))
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h1
    have h2 : p ^ 2 ≤ 8 * M * B := by
      nlinarith [mul_nonneg hM hB, sq_nonneg (M * B)]
    have h3 : 0 ≤ 4 * M ^ 2 / h ^ 2 := by positivity
    linarith

/-- **Rates do not drop.**  Let `P k` be the rates of decay of the order `k`, closed downwards,
with `0` a rate of every order and `r₀` one of order zero.  If a rate of an order is half the sum
of rates of its neighbours, and at most the lower one, then `r₀ / 2` is a rate of every order. -/
theorem half_rate_all_orders {P : ℕ → ℝ → Prop} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hmono : ∀ k r r', r' ≤ r → P k r → P k r') (hzero : ∀ k, P k 0) (hbase : P 0 r₀)
    (hstep : ∀ k r s, 0 ≤ r → 0 ≤ s → P k r → P (k + 2) s → P (k + 1) (min r ((r + s) / 2))) :
    ∀ k, P k (r₀ / 2) := by
  set A : ℕ → Set ℝ := fun k => {r | 0 ≤ r ∧ r ≤ r₀ ∧ P k r} with hA
  have hne : ∀ k, (A k).Nonempty := fun k => ⟨0, le_rfl, hr₀.le, hzero k⟩
  have hbd : ∀ k, BddAbove (A k) := fun k => ⟨r₀, fun r hr => hr.2.1⟩
  set R : ℕ → ℝ := fun k => sSup (A k)
  have hR0 : ∀ k, 0 ≤ R k := fun k => le_csSup (hbd k) ⟨le_rfl, hr₀.le, hzero k⟩
  have hRb : R 0 = r₀ :=
    le_antisymm (csSup_le (hne 0) fun r hr => hr.2.1) (le_csSup (hbd 0) ⟨hr₀.le, le_rfl, hbase⟩)
  have hconc : ∀ k, min (R k) ((R k + R (k + 2)) / 2) ≤ R (k + 1) := by
    intro k
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r, hr, hr'⟩ := exists_lt_of_lt_csSup (hne k) (sub_lt_self (R k) hε)
    obtain ⟨s, hs, hs'⟩ := exists_lt_of_lt_csSup (hne (k + 2)) (sub_lt_self (R (k + 2)) hε)
    have h1 : min r ((r + s) / 2) ∈ A (k + 1) :=
      ⟨le_min hr.1 (by linarith [hr.1, hs.1]), (min_le_left _ _).trans hr.2.1,
        hstep k r s hr.1 hs.1 hr.2.2 hs.2.2⟩
    have h2 : min (R k) ((R k + R (k + 2)) / 2) ≤ min r ((r + s) / 2) + ε := by
      rw [← min_add_add_right]
      exact min_le_min (by linarith) (by linarith)
    linarith [le_csSup (hbd (k + 1)) h1]
  have hmon : ∀ k, R k ≤ R (k + 1) := by
    intro k
    by_contra hk
    push Not at hk
    set d := R k - R (k + 1)
    have hlin : ∀ j, R (k + j + 1) ≤ R (k + j) - d := by
      intro j
      induction j with
      | zero => simp [d]
      | succ j ih =>
        have h := hconc (k + j)
        have h' : R (k + j + 2) ≤ R (k + j + 1) - d := by
          rcases min_le_iff.1 h with h | h
          · exfalso
            linarith
          · linarith
        simpa [Nat.add_assoc] using h'
    have hdrop : ∀ j : ℕ, R (k + j) ≤ R k - j * d := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        push_cast
        rw [← Nat.add_assoc]
        linarith [hlin j]
    obtain ⟨j, hj⟩ := exists_nat_gt (R k / d)
    rw [div_lt_iff₀ (by linarith)] at hj
    linarith [hdrop j, hR0 (k + j)]
  intro k
  have hk : r₀ ≤ R k := hRb ▸ monotone_nat_of_le_succ hmon (Nat.zero_le k)
  obtain ⟨r, hr, hr'⟩ := exists_lt_of_lt_csSup (hne k) (show r₀ / 2 < R k by linarith)
  exact hmono k r _ hr'.le hr.2.2

end SegmentInterpolation

end
