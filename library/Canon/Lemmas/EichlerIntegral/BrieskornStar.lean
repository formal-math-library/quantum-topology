import Canon.Lemmas.EichlerIntegral.BrieskornGauss.StarSum
import Canon.Lemmas.EichlerIntegral.GaussianLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Gauss sum with poles of three hyperbolic fibres

For pairwise coprime `a, b, c` with `1/a + 1/b + 1/c < 1`, put `P = a b c` and `L = 2 P N`. The
eight representatives of `EichlerIntegral.starResidue` lie in `(0, 2P)`, so the Gauss sum with
poles of `EichlerIntegral.mul_starGaussSum` at `exp (π i / L)` is the quadratic Gauss sum times
the radial value at `1/N` of the Eichler integral of the odd `2P`-periodic function
`brieskornChi a b c`.

## Main results

* `EichlerIntegral.sum_gaussPole_eq`
* `EichlerIntegral.tendsto_brieskornEichler`
-/

noncomputable section

open Complex Filter Topology Finset
open scoped Real

namespace EichlerIntegral

/-- The odd function of period `2 a b c` with the value `e₁ e₂ e₃` at the representative of the
triple of signs `e`. -/
def brieskornChi (a b c : ℕ) (n : ℤ) : ℂ :=
  ∑ e ∈ starSigns,
    if (2 * (a * b * c : ℕ) : ℤ) ∣ n - starResidue a b c e
      then ((e.1 * e.2.1 * e.2.2 : ℤ) : ℂ) else 0

/-- `brieskornChi` has period `2 a b c`. -/
theorem brieskornChi_periodic (a b c : ℕ) :
    Function.Periodic (brieskornChi a b c) (2 * (a * b * c : ℕ) : ℕ) := fun n => by
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show n + ((2 * (a * b * c) : ℕ) : ℤ) - starResidue a b c e =
    n - starResidue a b c e + (2 * (a * b * c : ℕ) : ℤ) by push_cast; ring]
  exact if_congr dvd_add_self_right rfl rfl

/-- `brieskornChi` is odd. -/
theorem brieskornChi_neg (a b c : ℕ) (n : ℤ) :
    brieskornChi a b c (-n) = -brieskornChi a b c n := by
  have h : ∀ x y z : ℤ, ((2 * (a * b * c : ℕ) : ℤ) ∣ -n - starResidue a b c (x, y, z)) ↔
      (2 * (a * b * c : ℕ) : ℤ) ∣ n - starResidue a b c (-x, -y, -z) := fun x y z => by
    rw [← dvd_neg, ← dvd_sub_self_right]
    refine iff_of_eq (congrArg _ ?_)
    simp [starResidue]
    ring
  simp only [brieskornChi, sum_starSigns, h, neg_neg]
  push_cast
  split_ifs <;> ring

variable {a b c N : ℕ}

/-- The representatives lie strictly between `0` and `2 a b c` in the hyperbolic case. -/
theorem starResidue_mem (h : b * c + a * c + a * b < a * b * c) {e : ℤ × ℤ × ℤ}
    (he : e ∈ starSigns) :
    0 < starResidue a b c e ∧ starResidue a b c e < 2 * (a * b * c : ℕ) := by
  have h' : (b : ℤ) * c + a * c + a * b < a * b * c := by exact_mod_cast h
  have := mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg c)
  have := mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg c)
  have := mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg b)
  simp only [starSigns, mem_product, mem_insert, mem_singleton] at he
  obtain ⟨h1 | h1, h2 | h2, h3 | h3⟩ := he <;>
    simp only [starResidue, h1, h2, h3] <;> push_cast <;> constructor <;> linarith

/-- A sum over the multiples of a period shifted by a residue. -/
theorem sum_range_ite_dvd {K : ℕ} {r : ℤ} (hr : 0 ≤ r) (hrK : r < K) (F : ℤ → ℂ) (N : ℕ) :
    ∑ n ∈ range (K * N), (if (K : ℤ) ∣ n - r then F n else 0) =
      ∑ k ∈ range N, F (r + K * k) := by
  lift r to ℕ using hr
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single r]
    · have e : ((K * N + r : ℕ) : ℤ) = (r : ℤ) + K * N := by push_cast; ring
      rw [e, if_pos (by rw [add_sub_cancel_left]; exact dvd_mul_right _ _)]
    · intro x hx hxr
      rw [if_neg]
      intro hd
      rw [show ((K * N + x : ℕ) : ℤ) - r = (K : ℤ) * N + ((x : ℤ) - r) by push_cast; ring,
        dvd_add_right (dvd_mul_right _ _)] at hd
      have := Finset.mem_range.1 hx
      exact hxr (by
        have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
        omega)
    · intro hr'
      exact absurd (Finset.mem_range.2 (by exact_mod_cast hrK)) hr'

/-- A sum against `brieskornChi` over `N` periods. -/
theorem sum_mul_brieskornChi (h : b * c + a * c + a * b < a * b * c) (F : ℤ → ℂ) (N : ℕ) :
    ∑ n ∈ range (2 * (a * b * c) * N), F n * brieskornChi a b c n =
      ∑ e ∈ starSigns, ((e.1 * e.2.1 * e.2.2 : ℤ) : ℂ) *
        ∑ k ∈ range N, F (starResidue a b c e + (2 * (a * b * c) : ℕ) * k) := by
  simp only [brieskornChi, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2⟩ := starResidue_mem h he
  have e' := sum_range_ite_dvd (K := 2 * (a * b * c)) h1.le (by push_cast at h2 ⊢; linarith)
    (fun n => ((e.1 * e.2.1 * e.2.2 : ℤ) : ℂ) * F n) N
  push_cast at e' ⊢
  rw [← e']
  exact Finset.sum_congr rfl fun n _ => by split_ifs <;> ring

/-- The quotient of the three fibre factors by the factor of the base. -/
def poleQuotient (a b c N m : ℕ) : ℂ :=
  (cexp (π * I * m / (N * a)) - cexp (-(π * I * m / (N * a)))) *
      (cexp (π * I * m / (N * b)) - cexp (-(π * I * m / (N * b)))) *
      (cexp (π * I * m / (N * c)) - cexp (-(π * I * m / (N * c)))) /
    (cexp (π * I * m / N) - cexp (-(π * I * m / N)))

/-- **The Gauss sum with poles in the hyperbolic case.** -/
theorem sum_gaussPole_eq (hab : Nat.Coprime a b) (hbc : Nat.Coprime b c) (hac : Nat.Coprime a c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : b * c + a * c + a * b < a * b * c) (hN : 0 < N) :
    ∑ m ∈ range (2 * (a * b * c) * N) with ¬ N ∣ m,
        cexp (-(π * I * (m : ℂ) ^ 2 / (2 * (a * b * c) * N : ℕ))) * poleQuotient a b c N m =
      (∑ m ∈ range (2 * (a * b * c) * N),
          cexp (-(π * I * (m : ℂ) ^ 2 / (2 * (a * b * c) * N : ℕ)))) *
        (-(∑ n ∈ range (2 * (a * b * c) * N), (n : ℂ) * (brieskornChi a b c n *
            cexp (π * I * (n : ℂ) ^ 2 / (2 * (a * b * c) * N : ℕ)))) /
          (2 * (a * b * c) * N : ℕ)) := by
  set L := 2 * (a * b * c) * N with hL
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  set ρ := cexp (π * I / L) with hρdef
  have hρ : IsPrimitiveRoot ρ (2 * L) := by
    convert Complex.isPrimitiveRoot_exp (2 * L) (by positivity) using 1
    rw [hρdef]
    congr 1
    push_cast
    field_simp
  have hzpow : ∀ x : ℤ, ρ ^ x = cexp (π * I * x / L) := fun x => by
    rw [hρdef, ← Complex.exp_int_mul]
    ring_nf
  have key := mul_starGaussSum hab hac hbc (by positivity : 0 < a * b * c) hN hρ
  rw [← hL] at key
  have ha' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hG : ∑ m ∈ range L with ¬ N ∣ m,
      cexp (-(π * I * (m : ℂ) ^ 2 / L)) * poleQuotient a b c N m = starGaussSum ρ a b c N := by
    rw [starGaussSum, ← hL, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Int.natCast_dvd_natCast, ite_not, hzpow, poleQuotient, mul_div_assoc]
    refine if_congr Iff.rfl rfl ?_
    simp only [hL]
    push_cast
    field_simp
  have hC : ∑ m ∈ range L, ρ ^ (-(m : ℤ) ^ 2) = ∑ m ∈ range L, cexp (-(π * I * (m : ℂ) ^ 2 / L)) :=
    Finset.sum_congr rfl fun m _ => by
      rw [hzpow]
      push_cast
      ring_nf
  have e := sum_mul_brieskornChi h (fun n : ℤ => (n : ℂ) * cexp (π * I * (n : ℂ) ^ 2 / L)) N
  simp only [Int.cast_natCast] at e
  rw [hG, show ∑ n ∈ range L, (n : ℂ) * (brieskornChi a b c n * cexp (π * I * (n : ℂ) ^ 2 / L)) =
      ∑ n ∈ range L, (n : ℂ) * cexp (π * I * (n : ℂ) ^ 2 / L) * brieskornChi a b c n from
    Finset.sum_congr rfl fun n _ => by ring, ← mul_div_assoc, eq_div_iff hL0, mul_comm,
    key, hC, hL, e, mul_neg, neg_mul, neg_inj]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => congrArg _ (Finset.sum_congr rfl fun k _ => ?_))
  rw [hzpow]
  push_cast
  ring_nf

/-- **The radial value at `1/N`.** -/
theorem tendsto_brieskornEichler (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hN : 0 < N) :
    Tendsto (fun t : ℝ => ∑' n : ℕ, brieskornChi a b c n *
        cexp (π * I * (n : ℂ) ^ 2 * ((N : ℂ)⁻¹ + t * I) / (2 * (a * b * c) : ℕ))) (𝓝[>] 0)
      (𝓝 (-(∑ n ∈ range (2 * (a * b * c) * N), (n : ℂ) * (brieskornChi a b c n *
            cexp (π * I * (n : ℂ) ^ 2 / (2 * (a * b * c) * N : ℕ)))) /
          (2 * (a * b * c) * N : ℕ))) := by
  set L := 2 * (a * b * c) * N with hL
  set u : ℕ → ℂ := fun n => brieskornChi a b c n * cexp (π * I * (n : ℂ) ^ 2 / L) with hu
  have hL0 : 0 < L := by positivity
  have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL0.ne'
  have ha' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hχ : ∀ n : ℤ, brieskornChi a b c (n + L) = brieskornChi a b c n := fun n => by
    rw [hL, Nat.cast_mul, mul_comm]
    exact (brieskornChi_periodic a b c).nat_mul N n
  have hper : Function.Periodic u L := fun n => by
    simp only [hu]
    congr 1
    · rw [Nat.cast_add, hχ]
    · rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(n + (a * b * c) * N : ℕ), ?_⟩
      simp only [hL]
      push_cast
      field_simp
      ring
  have h0 : ∑ n ∈ range L, u n = 0 := by
    have hrefl : ∀ n ∈ range L, u (L - n) = -u n := fun n hn => by
      have hn' := (Finset.mem_range.1 hn).le
      simp only [hu, Nat.cast_sub hn', sub_eq_neg_add, hχ, brieskornChi_neg, neg_mul]
      congr 2
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(((a * b * c) * N : ℕ) : ℤ) - n, ?_⟩
      field_simp
      simp only [hL]
      push_cast
      ring
    have h1 := Finset.sum_range_reflect u L
    have h2 : ∑ n ∈ range L, u (L - n) = ∑ n ∈ range L, u n := by
      have e1 := Finset.sum_range_succ' (fun n => u (L - n)) L
      have e2 := Finset.sum_range_succ (fun n => u (L - n)) L
      rw [e1, Nat.sub_zero, Nat.sub_self, show u L = u 0 by simpa using hper 0] at e2
      rw [← add_right_cancel e2, ← h1]
      exact Finset.sum_congr rfl fun n _ => congrArg u (by omega)
    rw [Finset.sum_congr rfl hrefl, Finset.sum_neg_distrib] at h2
    linear_combination (-1 / 2 : ℂ) * h2
  have hs : Tendsto (fun t : ℝ => ((π * t / (2 * (a * b * c) : ℕ) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun t : ℝ =>
      ((π * t / (2 * (a * b * c) : ℕ) : ℝ) : ℂ)).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
  refine (tendsto_tsum_mul_exp_sq hL0 hper h0 one_pos hs ?_).congr fun t => ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    have h : 0 < π * t / (2 * (a * b * c) : ℕ) := by positivity
    rw [Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg h.le, one_mul]
    exact ⟨h, le_rfl⟩
  · refine tsum_congr fun n => ?_
    simp only [hu, mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [hL]
    push_cast
    field_simp
    linear_combination (-((n : ℂ) ^ 2 * t * N)) * I_sq

end EichlerIntegral
