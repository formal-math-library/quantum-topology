/-
The leading term of Witten's invariant as the sum over the classes of flat connections.
-/
import Canon.Bridge.Proofs.WRT.StarSurgery.Blocks
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Regrouping

/-!
# Witten's invariant and the classes of flat connections

The leading term of the surgery formula of a star of three chains, a sum over a box and over poles,
is half `exp (-3 π i / 4)` times the sum over the classes, as long as no tuple of half traces lies
on the boundary of the triangle condition. So Witten's invariant of a manifold with Seifert blocks
is asymptotic to the sum over the classes.

## Main results

* `WRT.IsWittenValue.tendsto_sub_sum_summand`
-/

noncomputable section

open Finset Filter Canon Gauge.SeifertLeadingTerm
open scoped FourierTransform Manifold ContDiff Real Topology

namespace WRT

/-- The pole summand is the term of the regrouped sum. -/
theorem starLeadingSum_eq_sum_boxTerm (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (q : Fin 3 → ℤ)
    (r : ℕ) : starLeadingSum p q r =
      Complex.I * ∑ x ∈ Fintype.piFinset (fun i => range (p i)), ∑ m ∈ range (2 * ∏ i, p i),
        (-1) ^ m * boxTerm p q r (fun i => m + 2 * x i) := by
  rw [starLeadingSum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have hpR : ∀ i, (p i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hp i).ne'
  simp only [starPole, boxTerm]
  rw [QuadraticPhaseSum.log_one_sub_sub]
  have hphase : (𝐞 (-(∑ i, (q i : ℝ) * (x i : ℝ) ^ 2 / p i) * r) : ℂ) *
      (𝐞 ((-(∑ i, (q i : ℝ) / p i) / 4 * (m : ℝ) ^ 2 +
        -(∑ i, (q i : ℝ) * x i / p i) * m) * r) : ℂ) =
      (𝐞 (-(∑ i, (q i : ℝ) * ((m + 2 * x i : ℕ) : ℝ) ^ 2 / (4 * p i)) * r) : ℂ) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 2
    simp only [Fin.sum_univ_three]
    push_cast
    have := hpR 0
    have := hpR 1
    have := hpR 2
    field_simp
    ring
  have hlin : 2 * (-(∑ i, (q i : ℝ) / p i) / 4) * m + -(∑ i, (q i : ℝ) * x i / p i) =
      -∑ i, (q i : ℝ) * ((m + 2 * x i : ℕ) : ℝ) / (2 * p i) := by
    simp only [Fin.sum_univ_three]
    push_cast
    have := hpR 0
    have := hpR 1
    have := hpR 2
    field_simp
    ring
  rw [hlin, ← hphase]
  have hsin : ∏ i, Complex.sin ((π : ℂ) * (((m : ℂ) + 2 * x i) / p i)) =
      ((∏ i, Real.sin (π * ((m + 2 * x i : ℕ) : ℝ) / p i) : ℝ) : ℂ) := by
    push_cast
    exact prod_congr rfl fun i _ => by rw [mul_div_assoc]
  rw [hsin]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  unfold Int.sawtooth
  split_ifs
  · simp
  · push_cast
    field_simp
    ring

/-- The leading term of the surgery formula in the sum over the classes, at the level `k + 2`. -/
theorem starLeadingTerm_eq_sum_summand (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (q : Fin 3 → ℤ)
    (hH : eulerSum p q ≠ 0) (hco : ∀ i, IsCoprime (q i) (p i))
    (hnd : ∀ (m : ℕ) (v : Fin 3 → ℕ), (∀ i, 0 < v i ∧ v i < p i ∧ v i % 2 = m) →
      ∑ i, halfTrace p q v i ^ 2 ≠ 1 + 2 * ∏ i, halfTrace p q v i) (k : ℕ) :
    Complex.I * ((SignType.sign (eulerSum p q) : SignType) : ℤ) *
        Complex.exp (π * Complex.I / 4 * ((SignType.sign (eulerSum p q) : SignType) : ℤ)) /
        ((∏ i, (p i : ℂ)) * (Real.sqrt (∏ i, p i : ℕ) : ℂ)) * starLeadingSum p q (k + 2) =
      1 / 2 * Complex.exp (-3 * π * Complex.I / 4) *
        ∑ d ∈ classes p q, summand p q d (k + 2) := by
  have hD : (∏ i, (p i : ℂ)) * (Real.sqrt (∏ i, p i : ℕ) : ℂ) ≠ 0 := by
    refine mul_ne_zero (prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (hp i).ne') ?_
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero', Nat.cast_pos]
    exact prod_pos fun i _ => hp i
  rw [starLeadingSum_eq_sum_boxTerm p hp q]
  have hS := sum_boxTerm_eq hp hco hnd (k + 2)
  push_cast at hS hD ⊢
  set S := ∑ x ∈ Fintype.piFinset (fun i => range (p i)), ∑ m ∈ range (2 * ∏ i, p i),
    (-1) ^ m * boxTerm p q (k + 2) (fun i => m + 2 * x i)
  rw [← mul_right_inj' hD]
  obtain ⟨hP, hR⟩ := mul_ne_zero_iff.1 hD
  rcases lt_or_gt_of_ne hH with hneg | hpos
  · rw [sign_neg hneg]
    rw [if_neg hneg.not_gt, zpow_zero, mul_one] at hS
    have hexp : Complex.exp (-3 * π * Complex.I / 4) =
        -Complex.I * Complex.exp (π * Complex.I / 4 * -1) := by
      rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add]
      congr 1
      ring
    rw [hexp]
    simp only [SignType.coe_neg_one]
    field_simp
    linear_combination -hS
  · rw [sign_pos hpos]
    rw [if_pos hpos, zpow_one] at hS
    have hexp : Complex.exp (-3 * π * Complex.I / 4) =
        -Complex.exp (π * Complex.I / 4) := by
      rw [show -Complex.exp (π * Complex.I / 4) =
        Complex.exp (-(π * Complex.I)) * Complex.exp (π * Complex.I / 4) by
          rw [Complex.exp_neg_pi_mul_I, neg_one_mul], ← Complex.exp_add]
      congr 1
      ring
    rw [hexp]
    simp only [SignType.coe_one, mul_one]
    field_simp
    linear_combination -hS

/-- **Witten's invariant of a manifold with Seifert blocks is asymptotic to the sum over the
classes.** -/
theorem IsWittenValue.tendsto_sub_sum_summand {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
    (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i)
    (hH : eulerSum (fun i => (β i).toNat) (fun i => -α i) ≠ 0)
    (hnd : ∀ (m : ℕ) (v : Fin 3 → ℕ), (∀ i, 0 < v i ∧ v i < (β i).toNat ∧ v i % 2 = m) →
      ∑ i, halfTrace (fun i => (β i).toNat) (fun i => -α i) v i ^ 2 ≠
        1 + 2 * ∏ i, halfTrace (fun i => (β i).toNat) (fun i => -α i) v i)
    {F : ℕ → ℂ} (hF : ∀ k, 1 ≤ k → IsWittenValue (k + 2) M o (F k)) :
    Tendsto (fun k : ℕ => F k - 1 / 2 * Complex.exp (-3 * π * Complex.I / 4) *
      ∑ d ∈ classes (fun i => (β i).toNat) (fun i => -α i),
        summand (fun i => (β i).toNat) (fun i => -α i) d (k + 2)) atTop (𝓝 0) := by
  have hnat : (fun i => (β i).natAbs) = fun i => (β i).toNat := funext fun i => by
    have := hβ i
    omega
  have hsum : -∑ i, (α i : ℚ) / β i = eulerSum (fun i => (β i).toNat) (fun i => -α i) := by
    rw [eulerSum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← Int.cast_natCast (Int.toNat _), Int.toNat_of_nonneg (hβ i).le, Int.cast_neg, neg_div]
  have h := IsWittenValue.tendsto_sub_starLeadingTerm_of_seifertBlocks B hβ
    (fun e => hH (by rw [← hsum, e, neg_zero])) (Z := fun r => F (r - 2))
    (by filter_upwards [eventually_ge_atTop 3] with r hr
        simpa [show r - 2 + 2 = r by omega] using hF (r - 2) (by omega))
  rw [hsum] at h
  simp only [funext_iff] at hnat
  simp only [hnat] at h
  refine (h.comp (tendsto_add_atTop_nat 2)).congr fun k => ?_
  simp only [Function.comp_apply, Nat.add_sub_cancel]
  rw [← starLeadingTerm_eq_sum_summand _ (fun i => Int.pos_iff_toNat_pos.1 (hβ i)) _ hH
    (fun i => by
      rw [Int.toNat_of_nonneg (hβ i).le]
      exact B.isCoprime_neg i |>.symm) hnd k]

end WRT

end
