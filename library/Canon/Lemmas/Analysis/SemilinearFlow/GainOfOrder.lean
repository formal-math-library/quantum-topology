/-
Flow lines of semilinear equations gain orders.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Basic

/-!
# Flow lines in higher orders

Let `y' + D y + N y = 0` be a semilinear equation in a Hilbert space, read in the coefficients of an
eigenbasis of `D`.  Its flow lines are in the domain of `D`: in the mean this follows from the
equation, so that the flow line is Hölder continuous with the exponent `1 / 2`.  Then so is `N y`,
and `D y` exists at each time and is continuous.  Hence the flow line lies in each order which is
not higher than the domain.

## Main results

* `SemilinearFlow.norm_sub_sq_le_of_isSolution`: solutions are Hölder continuous.
* `SemilinearFlow.exists_lift_of_isSolution`: a solution at one time, in an order.
* `SemilinearFlow.IsFlowLine.exists_lift`: the flow line in an order.
-/

open Filter Topology Set MeasureTheory
open FarTopology.InstantonClosed.Cylinder (IsSolution norm_le_of_sum_sq_le sum_inner_sq_le)
open FurtherProofs.InstantonKnot (IsDiagonal eq_of_forall_inner_basis)
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace SemilinearFlow

/-- Solutions of a scalar equation are Hölder continuous.  The constant does not depend on the
eigenvalue. -/
private theorem sq_sub_le {u h : ℝ → ℝ} {l : ℝ} (hh : Continuous h)
    (hu : ∀ t, HasDerivAt u (h t - l * u t) t) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    (u t - u 0) ^ 2 ≤ t * ∫ s in (-2 : ℝ)..2, 10 * (u s ^ 2 + h s ^ 2) := by
  have hc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hi {g : ℝ → ℝ} (hg : Continuous g) (r s : ℝ) : IntervalIntegrable g volume r s :=
    hg.intervalIntegrable r s
  -- the eigenvalue times the solution, in the mean
  let G : ℝ → ℝ := fun s => 2 * h s ^ 2 + 2 / 9 * ((4 - s ^ 2) * (l * u s)) ^ 2
  let D : ℝ → ℝ := fun s => 2 * (4 - s ^ 2) * -(2 * s) * (l * u s ^ 2) +
    (4 - s ^ 2) ^ 2 * (l * (2 * u s * (h s - l * u s)))
  have hG : Continuous G := by fun_prop
  have hD : Continuous D := by fun_prop
  have h1 : ∫ s in (-2 : ℝ)..2, G s ≤ ∫ s in (-2 : ℝ)..2, 10 * (u s ^ 2 + h s ^ 2) := by
    have h2 (s : ℝ) : HasDerivAt (fun s => (4 - s ^ 2) ^ 2 * (l * u s ^ 2)) (D s) s :=
      ((((hasDerivAt_id s).pow 2).const_sub 4).pow 2).mul (((hu s).pow 2).const_mul l)
        |>.congr_deriv (by simp [D])
    have h3 : ∫ s in (-2 : ℝ)..2, D s = 0 :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h2 s) (hi hD _ _)).trans
        (by norm_num)
    have h4 : ∫ s in (-2 : ℝ)..2, G s = ∫ s in (-2 : ℝ)..2, (G s + 2 / 9 * D s) := by
      rw [intervalIntegral.integral_add (hi hG _ _) ((hi hD _ _).const_mul _),
        intervalIntegral.integral_const_mul, h3, mul_zero, add_zero]
    rw [h4]
    refine intervalIntegral.integral_mono_on (by norm_num) (hi (by fun_prop) _ _)
      (hi (by fun_prop) _ _) fun s hs => ?_
    have h5 : s ^ 2 ≤ 4 := by nlinarith [hs.1, hs.2]
    have h6 : s ^ 2 * u s ^ 2 ≤ 4 * u s ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
    have h7 : (4 - s ^ 2) ^ 2 * h s ^ 2 ≤ 16 * h s ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg s]) (sq_nonneg _)
    simp only [G, D]
    nlinarith [sq_nonneg ((4 - s ^ 2) * (l * u s) + 2 * s * u s - (4 - s ^ 2) * h s),
      sq_nonneg (2 * s * u s + (4 - s ^ 2) * h s), sq_nonneg (h s), sq_nonneg (u s)]
  set c := (u t - u 0) / t
  have hct : u t - u 0 = c * t := (div_mul_cancel₀ _ ht.1.ne').symm
  have h2 : ∫ s in 0..t, 2 * c * (h s - l * u s) = 2 * c * (u t - u 0) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hu s) (hi (by fun_prop) _ _)]
  have h3 : ∫ s in 0..t, 2 * c * (h s - l * u s) ≤ ∫ s in 0..t, (c ^ 2 + G s) := by
    refine intervalIntegral.integral_mono_on ht.1.le (hi (by fun_prop) _ _)
      (hi (by fun_prop) _ _) fun s hs => ?_
    have h4 : 3 ≤ 4 - s ^ 2 := by nlinarith [hs.1, hs.2, ht.2]
    have h5 : 3 ^ 2 * (l * u s) ^ 2 ≤ ((4 - s ^ 2) * (l * u s)) ^ 2 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h4 2) (sq_nonneg _)).trans_eq
        (mul_pow _ _ 2).symm
    simp only [G]
    nlinarith [sq_nonneg (c - (h s - l * u s)), sq_nonneg (h s + l * u s)]
  have h4 : ∫ s in 0..t, G s ≤ ∫ s in (-2 : ℝ)..2, G s :=
    intervalIntegral.integral_mono_interval (by norm_num) ht.1.le (by linarith [ht.2])
      (ae_of_all _ fun s => by simp only [G, Pi.zero_apply]; positivity) (hi hG _ _)
  rw [intervalIntegral.integral_add (hi continuous_const _ _) (hi hG _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h3
  rw [hct]
  have h5 : c ^ 2 * t ≤ ∫ s in (-2 : ℝ)..2, 10 * (u s ^ 2 + h s ^ 2) := by
    rw [h2, hct] at h3
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h5 ht.1.le]

/-- The size of `l u` for a solution of a scalar equation, by the modulus of continuity of the right
hand side. -/
private theorem sq_mul_sub_le {u h : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l) (hh : Continuous h)
    (hu : ∀ t, HasDerivAt u (h t - l * u t) t) :
    (l * u 0 - h 0) ^ 2 ≤ 8 * u (-1) ^ 2 + 2 * h 0 ^ 2 +
      ∫ s in (0 : ℝ)..1, l * Real.exp (-(l * s)) * (h (-s) - h 0) ^ 2 := by
  have hc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hi {g : ℝ → ℝ} (hg : Continuous g) (r s : ℝ) : IntervalIntegrable g volume r s :=
    hg.intervalIntegrable r s
  let D : ℝ → ℝ := fun s => Real.exp (-(l * s)) * -l * (l * u (-s) - h 0) ^ 2 +
    Real.exp (-(l * s)) * (2 * (l * u (-s) - h 0) * (l * -(h (-s) - l * u (-s))))
  have hD : Continuous D := by fun_prop
  have h1 (s : ℝ) : HasDerivAt (fun s => Real.exp (-(l * s)) * (l * u (-s) - h 0) ^ 2) (D s) s := by
    have h2 : HasDerivAt (fun s => u (-s)) (-(h (-s) - l * u (-s))) s :=
      ((hu (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
    exact ((((hasDerivAt_id s).const_mul l).neg.exp).mul
      (((h2.const_mul l).sub_const (h 0)).pow 2)).congr_deriv (by simp [D])
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => h1 s)
    (hi hD _ _)
  have h3 : -∫ s in (0 : ℝ)..1, D s ≤
      ∫ s in (0 : ℝ)..1, l * Real.exp (-(l * s)) * (h (-s) - h 0) ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on zero_le_one (hi (by fun_prop) _ _)
      (hi (by fun_prop) _ _) fun s _ => ?_
    have h4 : 0 ≤ l * Real.exp (-(l * s)) := by positivity
    have h5 := mul_le_mul_of_nonneg_left (show (l * u (-s) - h 0) ^ 2 +
      2 * (l * u (-s) - h 0) * (h (-s) - l * u (-s)) ≤ (h (-s) - h 0) ^ 2 by
        nlinarith [sq_nonneg (l * u (-s) - h (-s))]) h4
    simp only [D]
    linarith
  have h4 : l ^ 2 * Real.exp (-l) ≤ 4 := by
    have h5 := Real.add_one_le_exp (l / 2)
    have h6 : Real.exp l = Real.exp (l / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos l), h6]
    nlinarith
  have h5 : Real.exp (-l) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hl)
  have h6 : Real.exp (-l) * (l * u (-1) - h 0) ^ 2 ≤ 8 * u (-1) ^ 2 + 2 * h 0 ^ 2 := by
    have h7 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (u (-1)))
    have h8 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (h 0))
    have h9 := mul_nonneg (Real.exp_pos (-l)).le (sq_nonneg (l * u (-1) + h 0))
    nlinarith
  simp only [mul_one, mul_zero, neg_zero, Real.exp_zero, one_mul] at h2
  linarith

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {f v : ℝ → H}

/-- **Solutions are Hölder continuous**, with a constant which depends on bounds only. -/
theorem norm_sub_sq_le_of_isSolution (hs : IsSolution b lam f v) (hf : Continuous f)
    (hv : Continuous v) {C s t : ℝ} (hC : ∀ r, |r - s| ≤ 3 → ‖v r‖ ≤ C ∧ ‖f r‖ ≤ C)
    (hst : |t - s| ≤ 1) : ‖v t - v s‖ ^ 2 ≤ 80 * C ^ 2 * |t - s| := by
  have key {s t : ℝ} (h : s < t) (hst : t - s ≤ 1)
      (hC : ∀ r, |r - s| ≤ 2 → ‖v r‖ ≤ C ∧ ‖f r‖ ≤ C) :
      ‖v t - v s‖ ^ 2 ≤ 80 * C ^ 2 * (t - s) := by
    have hi {g : ℝ → ℝ} (hg : Continuous g) (r s : ℝ) : IntervalIntegrable g volume r s :=
      hg.intervalIntegrable r s
    have h0 : 0 ≤ 80 * C ^ 2 * (t - s) := mul_nonneg (by positivity) (sub_pos.2 h).le
    rw [← Real.sqrt_le_sqrt_iff h0, Real.sqrt_sq (norm_nonneg _)]
    refine norm_le_of_sum_sq_le (b := b) (Real.sqrt_nonneg _) fun F => ?_
    rw [Real.sq_sqrt h0]
    have h1 (k : ι) := sq_sub_le (u := fun r => ⟪b k, v (s + r)⟫) (l := lam k)
      (h := fun r => ⟪b k, f (s + r)⟫) (by fun_prop) (fun r => (hs k (s + r)).comp_const_add s r)
        (t := t - s) ⟨sub_pos.2 h, hst⟩
    simp only [add_sub_cancel, add_zero, ← inner_sub_right] at h1
    refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun k _ => hi (by fun_prop) _ _,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sub_pos.2 h).le
    refine (intervalIntegral.integral_mono_on (g := fun _ => 20 * C ^ 2) (by norm_num)
      (hi (by fun_prop) _ _) (hi continuous_const _ _) fun r hr => ?_).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h2 := hC (s + r) (by rwa [add_sub_cancel_left, abs_le])
    have h3 := (sum_inner_sq_le (b := b) F (v (s + r))).trans
      (pow_le_pow_left₀ (norm_nonneg _) h2.1 2)
    have h4 := (sum_inner_sq_le (b := b) F (f (s + r))).trans
      (pow_le_pow_left₀ (norm_nonneg _) h2.2 2)
    linarith
  obtain h | rfl | h := lt_trichotomy s t
  · rw [abs_of_pos (sub_pos.2 h)] at hst ⊢
    exact key h hst fun r hr => hC r (hr.trans (by norm_num))
  · simp
  · rw [norm_sub_rev, abs_sub_comm]
    rw [abs_sub_comm] at hst
    rw [abs_of_pos (sub_pos.2 h)] at hst ⊢
    refine key h hst fun r hr => hC r ?_
    rw [abs_le] at hr ⊢
    constructor <;> linarith

private theorem ne_zero_of_le {c r l : ℝ} (hc : 0 < c) (h : c ≤ |r| * (1 + |l|)) : r ≠ 0 := by
  rintro rfl
  rw [abs_zero, zero_mul] at h
  exact h.not_gt hc

section Lift

variable {R : H →L[ℝ] H} {ρ : ι → ℝ} (hR : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) {c : ℝ} (hc : 0 < c)
  (hρ : ∀ k, c ≤ |ρ k| * (1 + |lam k|))
include hR hc hρ

/-- **Orders of a solution** at the time zero, with a bound by the modulus of continuity of the
right hand side. -/
theorem exists_lift_of_isSolution (hs : IsSolution b lam f v) (hf : Continuous f) {ε A : ℝ}
    (hA : 0 ≤ A) (h1 : ∀ r, |r| ≤ 1 → ‖v r‖ ≤ ε ∧ ‖f r‖ ≤ ε)
    (h2 : ∀ r, |r| ≤ 1 → ‖f r - f 0‖ ≤ A * √|r|) :
    ∃ w, R w = v 0 ∧ ‖w‖ ^ 2 ≤ 60 / c ^ 2 * (ε * (ε + A)) := by
  have hi {g : ℝ → ℝ} (hg : Continuous g) (r s : ℝ) : IntervalIntegrable g volume r s :=
    hg.intervalIntegrable r s
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h1 0 (by simp)).1
  have hρ0 (k : ι) : ρ k ≠ 0 := ne_zero_of_le hc (hρ k)
  have hF (F : Finset ι) {x : H} (hx : ‖x‖ ≤ ε) : ∑ k ∈ F, ⟪b k, x⟫ ^ 2 ≤ ε ^ 2 :=
    (sum_inner_sq_le F x).trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  let g : ι → ℝ → ℝ := fun k s => |lam k| * Real.exp (-(|lam k| * s)) *
    (⟪b k, f (-s) - f 0⟫ ^ 2 + ⟪b k, f s - f 0⟫ ^ 2)
  have hg (k : ι) : Continuous (g k) := by fun_prop
  -- one mode
  have h3 (k : ι) : (lam k * ⟪b k, v 0⟫ - ⟪b k, f 0⟫) ^ 2 ≤
      8 * (⟪b k, v (-1)⟫ ^ 2 + ⟪b k, v 1⟫ ^ 2) + 2 * ⟪b k, f 0⟫ ^ 2 + ∫ s in (0 : ℝ)..1, g k s := by
    obtain ⟨e, he, hl⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e * lam k = |lam k| :=
      (le_total 0 (lam k)).elim (fun h => ⟨1, .inl rfl, by rw [one_mul, abs_of_nonneg h]⟩)
        fun h => ⟨-1, .inr rfl, by rw [neg_one_mul, abs_of_nonpos h]⟩
    have he' : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    have h4 := sq_mul_sub_le (abs_nonneg (lam k)) (u := fun s => e * ⟪b k, v (e * s)⟫)
      (h := fun s => ⟪b k, f (e * s)⟫) (by fun_prop) fun t =>
        (((hs k (e * t)).comp t ((hasDerivAt_id t).const_mul e)).const_mul e).congr_deriv (by
          rw [← hl]
          linear_combination ⟪b k, f (e * t)⟫ * he')
    have h5 : |lam k| * (e * ⟪b k, v 0⟫) = lam k * ⟪b k, v 0⟫ := by
      rw [← hl]
      linear_combination lam k * ⟪b k, v 0⟫ * he'
    simp only [mul_zero, h5] at h4
    refine h4.trans (add_le_add (add_le_add_left ?_ _)
      (intervalIntegral.integral_mono_on zero_le_one (hi (by fun_prop) _ _) (hi (hg k) _ _)
        fun s _ => ?_))
    · rcases he with rfl | rfl <;> norm_num <;> linarith [sq_nonneg ⟪b k, v (-1)⟫,
        sq_nonneg ⟪b k, v 1⟫]
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases he with rfl | rfl <;> simp [inner_sub_right, sq_nonneg]
  -- all modes
  have h4 (F : Finset ι) : ∑ k ∈ F, (lam k * ⟪b k, v 0⟫ - ⟪b k, f 0⟫) ^ 2 ≤
      18 * ε ^ 2 + 8 * (ε * A) := by
    have h5 : ∑ k ∈ F, ∫ s in (0 : ℝ)..1, g k s ≤ 8 * (ε * A) := by
      have h6 : ∫ s in (0 : ℝ)..1, 4 * (ε * A) * s ^ (-(1 / 2) : ℝ) = 8 * (ε * A) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (.inl (by norm_num))]
        norm_num
        ring
      rw [← intervalIntegral.integral_finsetSum fun k _ => hi (hg k) _ _, ← h6]
      refine intervalIntegral.integral_mono_on zero_le_one (hi (by fun_prop) _ _)
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _) fun s hs => ?_
      obtain rfl | hs0 := hs.1.eq_or_lt
      · simp [g]
      have h7 {r : ℝ} (hr : |r| = s) : ∑ k ∈ F, ⟪b k, f r - f 0⟫ ^ 2 ≤ 2 * ε * (A * √s) := by
        have h8 : |r| ≤ 1 := hr.trans_le hs.2
        refine (sum_inner_sq_le F _).trans ?_
        rw [sq]
        refine mul_le_mul ((norm_sub_le _ _).trans ?_) (hr ▸ h2 r h8) (norm_nonneg _)
          (by positivity)
        linarith [(h1 r h8).2, (h1 0 (by simp)).2]
      have h8 : ∑ k ∈ F, g k s ≤
          s⁻¹ * ∑ k ∈ F, (⟪b k, f (-s) - f 0⟫ ^ 2 + ⟪b k, f s - f 0⟫ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div,
          le_div_iff₀ hs0]
        linarith [Real.add_one_le_exp (|lam k| * s)]
      refine h8.trans ?_
      rw [Finset.sum_add_distrib, Real.rpow_neg hs0.le, ← Real.sqrt_eq_rpow]
      have h9 : (√s)⁻¹ = s⁻¹ * √s := by
        nth_rw 2 [← Real.mul_self_sqrt hs0.le]
        field_simp
      rw [h9, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hs0.le)
      linarith [h7 (r := -s) (by rw [abs_neg, abs_of_pos hs0]), h7 (r := s) (abs_of_pos hs0)]
    refine (Finset.sum_le_sum fun k _ => h3 k).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib]
    linarith [hF F (h1 (-1) (by simp)).1, hF F (h1 1 (by simp)).1, hF F (h1 0 (by simp)).2]
  have h5 (F : Finset ι) : ∑ k ∈ F, ((ρ k)⁻¹ * ⟪b k, v 0⟫) ^ 2 ≤ 60 / c ^ 2 * (ε * (ε + A)) := by
    have h6 (k : ι) : c ^ 2 * ((ρ k)⁻¹ * ⟪b k, v 0⟫) ^ 2 ≤
        3 * (⟪b k, v 0⟫ ^ 2 + (lam k * ⟪b k, v 0⟫ - ⟪b k, f 0⟫) ^ 2 + ⟪b k, f 0⟫ ^ 2) := by
      have h7 : c * |(ρ k)⁻¹ * ⟪b k, v 0⟫| ≤ (1 + |lam k|) * |⟪b k, v 0⟫| := by
        refine (mul_le_mul_of_nonneg_right (hρ k) (abs_nonneg _)).trans_eq ?_
        rw [abs_mul, abs_inv, mul_right_comm, mul_inv_cancel_left₀ (abs_ne_zero.2 (hρ0 k)),
          mul_comm]
      have h8 := abs_add_le (lam k * ⟪b k, v 0⟫ - ⟪b k, f 0⟫) ⟪b k, f 0⟫
      rw [sub_add_cancel, abs_mul] at h8
      have h9 := pow_le_pow_left₀ (by positivity) (h7.trans (show _ ≤ |⟪b k, v 0⟫| +
        (|lam k * ⟪b k, v 0⟫ - ⟪b k, f 0⟫| + |⟪b k, f 0⟫|) by linarith)) 2
      rw [mul_pow, sq_abs] at h9
      refine h9.trans ?_
      rw [← sq_abs ⟪b k, v 0⟫, ← sq_abs (_ - _), ← sq_abs ⟪b k, f 0⟫]
      nlinarith [sq_nonneg (|⟪b k, v 0⟫| - |lam k * ⟪b k, v 0⟫ - ⟪b k, f 0⟫|),
        sq_nonneg (|⟪b k, v 0⟫| - |⟪b k, f 0⟫|),
        sq_nonneg (|lam k * ⟪b k, v 0⟫ - ⟪b k, f 0⟫| - |⟪b k, f 0⟫|)]
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ => h6 k).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith [hF F (h1 0 (by simp)).1, hF F (h1 0 (by simp)).2, h4 F, mul_nonneg hε hA]
  let w : H := b.repr.symm ⟨fun k => (ρ k)⁻¹ * ⟪b k, v 0⟫, memℓp_gen' fun F => by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using h5 F⟩
  have hw (k : ι) : ⟪b k, w⟫ = (ρ k)⁻¹ * ⟪b k, v 0⟫ := by
    rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨w, eq_of_forall_inner_basis (b := b) fun k => ?_, ?_⟩
  · rw [hR, hw, mul_inv_cancel_left₀ (hρ0 k)]
  · have h6 : 0 ≤ 60 / c ^ 2 * (ε * (ε + A)) := by positivity
    rw [← Real.sqrt_le_sqrt_iff h6, Real.sqrt_sq (norm_nonneg _)]
    refine norm_le_of_sum_sq_le (b := b) (Real.sqrt_nonneg _) fun F => ?_
    rw [Real.sq_sqrt h6]
    simpa only [hw] using h5 F

end Lift

/-- The limit of a solution at an end of the line is a rest point. -/
private theorem isDiagonal_of_tendsto {l : Filter ℝ} [l.NeBot]
    (hl : ∀ {P : ℝ → Prop}, (∀ᶠ t in l, P t) → ∀ᶠ t in l, ∀ r, |r| ≤ 1 → P (t + r))
    (hs : IsSolution b lam f v) {x p : H} (hx : Tendsto v l (𝓝 x)) (hp : Tendsto f l (𝓝 p)) :
    IsDiagonal b lam x p := by
  intro k
  have hu : Tendsto (fun t => ⟪b k, v t⟫) l (𝓝 ⟪b k, x⟫) := tendsto_const_nhds.inner hx
  have hd : Tendsto (fun t => ⟪b k, f t⟫ - lam k * ⟪b k, v t⟫) l
      (𝓝 (⟪b k, p⟫ - lam k * ⟪b k, x⟫)) :=
    (tendsto_const_nhds.inner hp).sub (hu.const_mul (lam k))
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨t, ht⟩ := (hl ((Metric.tendsto_nhds.1 hu _ hε3).and
    (Metric.tendsto_nhds.1 hd _ hε3))).exists
  obtain ⟨r, hr, hr'⟩ := exists_hasDerivAt_eq_slope (fun t => ⟪b k, v t⟫) _ (lt_add_one t)
    (continuous_iff_continuousAt.2 fun t => (hs k t).continuousAt).continuousOn fun r _ => hs k r
  have h1 := ht 0 (by simp)
  have h2 := ht 1 (by simp)
  have h3 := ht (r - t) (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  rw [add_sub_cancel, hr'] at h3
  simp only [Real.dist_eq, add_zero, add_sub_cancel_left, div_one, abs_lt] at h1 h2 h3
  rw [abs_le]
  constructor <;> linarith

/-- **Flow lines gain orders.**  The orders are the images of an operator `R`, which is diagonal as
well, and the map `N` is `N'` in the order of `R`.  A flow line then lies in this order, as a flow
line of `N'`. -/
theorem IsFlowLine.exists_lift {R : H →L[ℝ] H} {ρ : ι → ℝ}
    (hR : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ k, c ≤ |ρ k| * (1 + |lam k|)) {U : Set H} (hU : IsOpen U) {N N' : H → H}
    (hN : ContDiffOn ℝ ∞ N U) (hNR : ∀ x, R x ∈ U → R (N' x) = N (R x)) {x x' : H} {y : ℝ → H}
    (hy : IsFlowLine b lam N x x' y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U) :
    ∃ z z' w, R z = x ∧ R z' = x' ∧ (∀ t, R (w t) = y t) ∧ IsFlowLine b lam N' z z' w := by
  have hρ0 (k : ι) : ρ k ≠ 0 := ne_zero_of_le hc (hρ k)
  have hinj : Function.Injective R := fun a a' h => eq_of_forall_inner_basis (b := b) fun k =>
    mul_left_cancel₀ (hρ0 k) (by rw [← hR, ← hR, h])
  -- the flow line lies in a compact set
  let K := insert x' (range fun t : ℝ => y ‖t‖) ∪ insert x (range fun t : ℝ => y (-‖t‖))
  have hK : IsCompact K :=
    ((hy.tendsto_atTop.comp tendsto_norm_cocompact_atTop).isCompact_insert_range_of_cocompact
      (hy.continuous.comp continuous_norm)).union
    ((hy.tendsto_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_norm_cocompact_atTop))
      |>.isCompact_insert_range_of_cocompact (hy.continuous.comp continuous_norm.neg))
  have hyK (t : ℝ) : y t ∈ K := by
    obtain h | h := le_total 0 t
    · exact .inl (.inr ⟨t, congrArg y (Real.norm_of_nonneg h)⟩)
    · exact .inr (.inr ⟨t, congrArg y (by rw [Real.norm_of_nonpos h, neg_neg])⟩)
  have hKU : K ⊆ U := by
    rintro a ((rfl | ⟨t, rfl⟩) | rfl | ⟨t, rfl⟩)
    exacts [hx', hyU _, hx, hyU _]
  have hxK : x ∈ K := .inr (.inl rfl)
  have hxK' : x' ∈ K := .inl (.inl rfl)
  obtain ⟨L, hL⟩ : ∃ L, LipschitzOnWith L N K :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK fun a ha => by
      obtain ⟨L, s, hs, hL⟩ := ((hN.contDiffAt (hU.mem_nhds (hKU ha))).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
      exact ⟨L, s, mem_nhdsWithin_of_mem_nhds hs, hL⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuousOn_id.prodMk hL.continuousOn)
  let f : ℝ → H := fun t => -N (y t)
  have hf : Continuous f := (hL.continuousOn.comp_continuous hy.continuous hyK).neg
  have hCK {a : H} (ha : a ∈ K) : ‖a‖ ≤ C ∧ ‖-N a‖ ≤ C :=
    ⟨(norm_fst_le (a, N a)).trans (hC a ha),
      (norm_neg _).trans_le ((norm_snd_le (a, N a)).trans (hC a ha))⟩
  -- it is Hölder continuous
  let A : ℝ := (1 + L) * √(80 * C ^ 2)
  have hA0 : 0 ≤ A := by positivity
  have hA {s t : ℝ} (hst : |t - s| ≤ 1) :
      ‖y t - y s‖ ≤ A * √|t - s| ∧ ‖f t - f s‖ ≤ A * √|t - s| := by
    have h1 : ‖y t - y s‖ ≤ √(80 * C ^ 2) * √|t - s| := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le
        (norm_sub_sq_le_of_isSolution hy.isSolution hf hy.continuous (fun t _ => hCK (hyK t)) hst)
    have h2 : ‖f t - f s‖ ≤ L * ‖y t - y s‖ := by
      rw [neg_sub_neg, norm_sub_rev]
      exact hL.norm_sub_le (hyK t) (hyK s)
    have h3 : 0 ≤ √(80 * C ^ 2) * √|t - s| := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 L.2
    constructor
    · simp only [A]
      nlinarith [mul_nonneg L.2 h3]
    · simp only [A]
      nlinarith
  -- the lifts at each time
  have hs (t : ℝ) : IsSolution b lam (fun r => f (t + r)) fun r => y (t + r) :=
    fun k r => (hy.isSolution k (t + r)).comp_const_add t r
  choose w hw _ using fun t => exists_lift_of_isSolution hR hc hρ (hs t) (by fun_prop) hA0
    (fun r _ => hCK (hyK (t + r))) fun r hr => by
      simpa using (hA (s := t + 0) (t := t + r) (by simpa using hr)).2
  have key {l : Filter ℝ} {f' v' : ℝ → H} {w' : H} (hs' : IsSolution b lam f' v')
      (hf' : Continuous f') (hw' : R w' = v' 0) (hA' : ∀ r, |r| ≤ 1 → ‖f' r - f' 0‖ ≤ A * √|r|)
      (hl : ∀ ε > 0, ∀ᶠ t in l, ∀ r, |r| ≤ 1 → ‖y (t + r) - v' r‖ ≤ ε ∧ ‖f (t + r) - f' r‖ ≤ ε) :
      Tendsto w l (𝓝 w') := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    obtain ⟨ε, hε, h⟩ : ∃ ε > 0, 60 / c ^ 2 * (ε * (ε + 2 * A)) < δ ^ 2 := by
      have h1 : Continuous fun ε : ℝ => 60 / c ^ 2 * (ε * (ε + 2 * A)) := by fun_prop
      have h2 : 60 / c ^ 2 * (0 * (0 + 2 * A)) < δ ^ 2 := by simpa using pow_pos hδ 2
      obtain ⟨ε, h2, h3⟩ := ((((h1.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const
        h2).and (self_mem_nhdsWithin (s := Ioi 0))).exists
      exact ⟨ε, h3, h2⟩
    filter_upwards [hl ε hε] with t ht
    obtain ⟨u, hu, hu'⟩ := exists_lift_of_isSolution hR hc hρ ((hs t).sub hs') (by fun_prop)
      (A := 2 * A) (by positivity) ht fun r hr => by
        have h1 := (hA (s := t + 0) (t := t + r) (by simpa using hr)).2
        have h2 := norm_sub_le (f (t + r) - f (t + 0)) (f' r - f' 0)
        rw [add_sub_add_left_eq_sub, sub_zero] at h1
        simp only [Pi.sub_apply]
        rw [sub_sub_sub_comm]
        linarith [hA' r hr]
    obtain rfl : u = w t - w' := hinj (by rw [hu, map_sub, hw, hw', Pi.sub_apply])
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (hu'.trans_lt h)
  have hlim {l : Filter ℝ} [l.NeBot]
      (hl : ∀ {P : ℝ → Prop}, (∀ᶠ t in l, P t) → ∀ᶠ t in l, ∀ r, |r| ≤ 1 → P (t + r)) {a : H}
      (ha : a ∈ K) (hya : Tendsto y l (𝓝 a)) : ∃ z, R z = a ∧ Tendsto w l (𝓝 z) := by
    have hfa : Tendsto f l (𝓝 (-N a)) :=
      ((hN.continuousOn.continuousAt (hU.mem_nhds (hKU ha))).tendsto.comp hya).neg
    have h1 := isDiagonal_of_tendsto hl hy.isSolution hya hfa
    have h2 : IsSolution b lam (fun _ => -N a) fun _ => a := fun k t =>
      (hasDerivAt_const t _).congr_deriv (by rw [h1 k, sub_self])
    have h3 (r : ℝ) : ‖-N a - -N a‖ ≤ A * √|r| := by
      rw [sub_self, norm_zero]
      positivity
    obtain ⟨z, hz, -⟩ := exists_lift_of_isSolution hR hc hρ h2 continuous_const hA0
      (fun _ _ => hCK ha) fun r _ => h3 r
    refine ⟨z, hz, key h2 continuous_const hz (fun r _ => h3 r) fun ε hε =>
      hl (P := fun t => ‖y t - a‖ ≤ ε ∧ ‖f t - -N a‖ ≤ ε) ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 hya ε hε, Metric.tendsto_nhds.1 hfa ε hε] with t h4 h5
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact ⟨h4.le, h5.le⟩
  obtain ⟨z, hz, hwz⟩ := hlim (l := atBot) (fun {P} hP => by
    obtain ⟨a, ha⟩ := eventually_atBot.1 hP
    filter_upwards [eventually_le_atBot (a - 1)] with t ht r hr using
      ha _ (by linarith [(abs_le.1 hr).2])) hxK hy.tendsto_atBot
  obtain ⟨z', hz', hwz'⟩ := hlim (l := atTop) (fun {P} hP => by
    obtain ⟨a, ha⟩ := eventually_atTop.1 hP
    filter_upwards [eventually_ge_atTop (a + 1)] with t ht r hr using
      ha _ (by linarith [(abs_le.1 hr).1])) hxK' hy.tendsto_atTop
  have hwy (t : ℝ) : R (w t) = y t := (hw t).trans (congrArg y (add_zero t))
  refine ⟨z, z', w, hz, hz', hwy, continuous_iff_continuousAt.2 fun s => ?_, fun k t => ?_, hwz,
    hwz'⟩
  · refine key (hs s) (by fun_prop) (hw s) (fun r hr => by
      simpa using (hA (s := s + 0) (t := s + r) (by simpa using hr)).2) fun ε hε => ?_
    have h1 : Continuous fun t => A * √|t - s| := by fun_prop
    have h2 : A * √|s - s| < ε := by simpa
    filter_upwards [(h1.tendsto s).eventually_lt_const h2, Metric.closedBall_mem_nhds s one_pos]
      with t h3 h4 r _
    have h5 := hA (s := s + r) (t := t + r) (by rwa [add_sub_add_right_eq_sub])
    rw [add_sub_add_right_eq_sub] at h5
    exact ⟨h5.1.trans h3.le, h5.2.trans h3.le⟩
  · have h1 (v : H) : ⟪b k, v⟫ = (ρ k)⁻¹ * ⟪b k, R v⟫ := by
      rw [hR, inv_mul_cancel_left₀ (hρ0 k)]
    simp only [h1 (w _), h1 (-N' _), map_neg, hwy, hNR (w t) (hwy t ▸ hyU t)]
    exact ((hy.isSolution k t).const_mul (ρ k)⁻¹).congr_deriv (by ring)

end SemilinearFlow
