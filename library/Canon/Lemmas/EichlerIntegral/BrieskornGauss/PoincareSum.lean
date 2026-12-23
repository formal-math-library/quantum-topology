/-
The finite sum of the Poincaré sphere as the value at zero of the signs of period sixty.
-/
import Canon.Lemmas.EichlerIntegral.BrieskornGauss.StarSum
import Canon.Lemmas.EichlerIntegral.BrieskornGauss.TrefoilSum
import Mathlib.Algebra.BigOperators.Field

/-!
# The Poincaré sphere at every root of unity

Let `ρ` be a primitive root of unity of order `120 r`, `a = ρ^30`, `q = ρ^120` and
`W = -q ∑_{j<r} q^j ∏_{i=j+1}^{2j+1} (1 - q^i)`.  The twisted values of the cyclotomic series of the
trefoil turn `W` into a Gaussian sum over the star with weights `2, 3, 5`, and this sum is the
value at `0` of the `L`-series of `χ n ρ^(n²)`, with `χ` the signs of period `60`.

* `EichlerIntegral.poincareSign`: the signs;
* `EichlerIntegral.starGaussSum_poincare`: `W = ρ⁻¹ S / (2 G)`;
* `EichlerIntegral.mul_two_mul_one_sub_poincareSum`: the value at `0`.
-/

open Finset

namespace EichlerIntegral

variable {K : Type*} [Field K] {ρ : K} {r : ℕ}

/-- The signs of period `60`. -/
def poincareSign (R : Type*) [Zero R] [One R] [Neg R] (n : ℕ) : R :=
  if n % 60 = 1 ∨ n % 60 = 11 ∨ n % 60 = 19 ∨ n % 60 = 29 then 1
  else if n % 60 = 31 ∨ n % 60 = 41 ∨ n % 60 = 49 ∨ n % 60 = 59 then -1 else 0

/-- The sum of `ρ^(-n²)` over the six residues modulo `60 r` above a residue modulo `10 r`. -/
def sixSum (ρ : K) (r : ℕ) (w : ℤ) : K :=
  ∑ i ∈ range 6, ρ ^ (-(w + 10 * (r : ℤ) * (i : ℤ)) ^ 2)

/-- The six-term sum depends only on the residue modulo `10 r`. -/
theorem sixSum_periodic (hρ : IsPrimitiveRoot ρ (120 * r)) (hr : 0 < r) :
    Function.Periodic (sixSum ρ r) ((10 * r : ℕ) : ℤ) := fun w => by
  have hp : Function.Periodic (fun i : ℤ => ρ ^ (-(w + 10 * (r : ℤ) * i) ^ 2)) ((6 : ℕ) : ℤ) :=
    fun i => zpow_eq_of_dvd_sub hρ (by omega)
      ⟨-w - 10 * r * i - 30 * r, by push_cast; ring⟩
  rw [sixSum, sixSum, ← sum_range_add_of_periodic hp 1]
  exact sum_congr rfl fun i _ => by push_cast; ring_nf

/-- The six-term sum is even. -/
theorem sixSum_neg (hρ : IsPrimitiveRoot ρ (120 * r)) (hr : 0 < r) (w : ℤ) :
    sixSum ρ r (-w) = sixSum ρ r w := by
  have hp : Function.Periodic (fun i : ℤ => ρ ^ (-(w + 10 * (r : ℤ) * i) ^ 2)) ((6 : ℕ) : ℤ) :=
    fun i => zpow_eq_of_dvd_sub hρ (by omega)
      ⟨-w - 10 * r * i - 30 * r, by push_cast; ring⟩
  rw [sixSum, sixSum, ← sum_range_neg_of_periodic hp]
  exact sum_congr rfl fun i _ => by ring_nf

/-- The six-term sum is the quadratic sum over a progression modulo `6`, up to `ρ^(u²)`. -/
theorem six_mul_residueSum (hρ : IsPrimitiveRoot ρ (120 * r)) (hr : 0 < r) (u : ℤ) :
    6 * residueSum (ρ ^ (-5 : ℤ)) 3 (2 * r) u =
      (∑ n ∈ range (2 * 3 * (2 * r)), (ρ ^ (-5 : ℤ)) ^ ((n : ℤ) ^ 2)) *
        (ρ ^ (u ^ 2) * sixSum ρ r u) := by
  have h0 : ρ ≠ 0 := hρ.ne_zero (by omega)
  have h5 : IsPrimitiveRoot (ρ ^ (-5 : ℤ)) (2 * (2 * 3 * (2 * r))) := by
    have h : IsPrimitiveRoot (ρ ^ 5) (2 * (2 * 3 * (2 * r))) := hρ.pow (by omega) (by ring)
    simpa [zpow_neg, zpow_ofNat] using h.inv
  have h := two_mul_residueSum h5 (by norm_num) (by omega) u
  rw [show ((2 * 3 : ℕ) : K) = 6 by norm_num] at h
  rw [h]
  congr 1
  rw [sixSum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← zpow_add₀ h0, ← zpow_mul]
  exact zpow_eq_of_dvd_sub hρ (by omega) ⟨(r : ℤ) * i ^ 2 + 0, by push_cast; ring⟩

/-- Shifting by `6` moves the six-term sum only by a power of `ρ`. -/
theorem sixSum_add_six (hρ : IsPrimitiveRoot ρ (120 * r)) (hr : 0 < r) (w k : ℤ) :
    sixSum ρ r (w + 6 * k) = ρ ^ (w ^ 2 - (w + 6 * k) ^ 2) * sixSum ρ r w := by
  rw [sixSum, sixSum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← zpow_add₀ (hρ.ne_zero (by omega))]
  exact zpow_eq_of_dvd_sub hρ (by omega) ⟨-(k * i), by push_cast; ring⟩

/-- The Fourier transform of the recursion's right-hand side, through the six-term sums. -/
theorem six_mul_sum_trefoilStep (hρ : IsPrimitiveRoot ρ (120 * r)) (hr : 0 < r) (t : ℤ) :
    6 * ∑ N ∈ range (2 * r), trefoilStep (ρ ^ 30) (N : ℤ) * (ρ ^ 30) ^ (2 * t * (N : ℤ)) =
      (∑ n ∈ range (2 * 3 * (2 * r)), (ρ ^ (-5 : ℤ)) ^ ((n : ℤ) ^ 2)) *
        (ρ ^ (6 * (t + 5) ^ 2 - 240) * sixSum ρ r (t + 5) -
          ρ ^ (6 * (t + 1) ^ 2 - 120) * sixSum ρ r (t + 1)) := by
  have h0 : ρ ≠ 0 := hρ.ne_zero (by omega)
  have key : ∀ u e : ℤ, 6 * ∑ N ∈ range (2 * r), ρ ^ (e - 180 * (N : ℤ) ^ 2 + 60 * u * (N : ℤ)) =
      (∑ n ∈ range (2 * 3 * (2 * r)), (ρ ^ (-5 : ℤ)) ^ ((n : ℤ) ^ 2)) *
        (ρ ^ (e + 6 * u ^ 2) * sixSum ρ r u) := by
    intro u e
    have h := six_mul_residueSum hρ hr u
    have h5 : IsPrimitiveRoot (ρ ^ (-5 : ℤ)) (2 * (2 * 3 * (2 * r))) := by
      have h : IsPrimitiveRoot (ρ ^ 5) (2 * (2 * 3 * (2 * r))) := hρ.pow (by omega) (by ring)
      simpa [zpow_neg, zpow_ofNat] using h.inv
    rw [← residueSum_neg h5 (by norm_num) (by omega), residueSum] at h
    calc 6 * ∑ N ∈ range (2 * r), ρ ^ (e - 180 * (N : ℤ) ^ 2 + 60 * u * (N : ℤ))
        = ρ ^ (e + 5 * u ^ 2) * (6 * ∑ m ∈ range (2 * r),
            (ρ ^ (-5 : ℤ)) ^ ((2 * ((3 : ℕ) : ℤ) * (m : ℤ) + -u) ^ 2)) := by
          rw [mul_left_comm, mul_sum (2 * r |> range) _ (ρ ^ (e + 5 * u ^ 2))]
          refine congrArg _ (sum_congr rfl fun N _ => ?_)
          rw [← zpow_mul, ← zpow_add₀ h0]
          congr 1
          push_cast
          ring
      _ = _ := by
          rw [h, mul_left_comm, ← mul_assoc (ρ ^ (e + 5 * u ^ 2)), ← zpow_add₀ h0]
          ring_nf
  have e : ∀ N : ℤ, trefoilStep (ρ ^ 30) N * (ρ ^ 30) ^ (2 * t * N) =
      ρ ^ (-240 - 180 * N ^ 2 + 60 * (t + 5) * N) -
        ρ ^ (-120 - 180 * N ^ 2 + 60 * (t + 1) * N) := fun N => by
    simp only [trefoilStep, ← zpow_natCast ρ 30, ← zpow_mul, sub_mul, ← zpow_add₀ h0]
    push_cast
    ring_nf
  simp only [e, sum_sub_distrib, mul_sub, key]
  ring_nf

/-- The even part of the numerator of the star, summed over a residue class modulo `10 r`. -/
def starKernel (ρ : K) (r : ℕ) (t : ℤ) : K :=
  ρ ^ (625 : ℤ) * (sixSum ρ r (t - 25) + sixSum ρ r (t + 25)) -
    ρ ^ (25 : ℤ) * (sixSum ρ r (t - 5) + sixSum ρ r (t + 5))

/-- The kernel is even. -/
theorem starKernel_neg (hρ : IsPrimitiveRoot ρ (120 * r)) (hr : 0 < r) (t : ℤ) :
    starKernel ρ r (-t) = starKernel ρ r t := by
  simp only [starKernel, show -t - 25 = -(t + 25) by ring, show -t + 25 = -(t - 25) by ring,
    show -t - 5 = -(t + 5) by ring, show -t + 5 = -(t - 5) by ring, sixSum_neg hρ hr]
  ring

/-- The summand of the average, through the kernel. -/
theorem six_mul_gauss_mul_sum_trefoilStep (hρ : IsPrimitiveRoot ρ (120 * r)) (hr : 0 < r)
    (t : ℤ) :
    6 * (ρ ^ (-6 * (t - 1) ^ 2) * (1 - ρ ^ (-60 * t)) *
        ∑ N ∈ range (2 * r), trefoilStep (ρ ^ 30) (N : ℤ) * (ρ ^ 30) ^ (2 * t * (N : ℤ))) =
      (∑ n ∈ range (2 * 3 * (2 * r)), (ρ ^ (-5 : ℤ)) ^ ((n : ℤ) ^ 2)) *
        (ρ ^ (12 * t - 121) * starKernel ρ r t) := by
  have h0 : ρ ≠ 0 := hρ.ne_zero (by omega)
  rw [mul_left_comm, six_mul_sum_trefoilStep hρ hr, mul_left_comm, starKernel,
    show t - 25 = t + 5 + 6 * (-5) by ring, show t + 25 = t + 1 + 6 * 4 by ring,
    show t - 5 = t + 1 + 6 * (-1) by ring, sixSum_add_six hρ hr, sixSum_add_six hρ hr,
    sixSum_add_six hρ hr]
  congr 1
  simp only [mul_sub, sub_mul, mul_one, mul_add, ← mul_assoc, ← zpow_add₀ h0]
  ring_nf

/-- The average against the sextic Gaussian. -/
theorem sum_gauss_mul_sum_twist (hρ : IsPrimitiveRoot ρ (120 * r)) (hr : 0 < r) :
    (∑ m ∈ range (10 * r), ρ ^ (-6 * (m : ℤ) ^ 2)) *
      (∑ N ∈ range (2 * r), (ρ ^ 30) ^ (5 * (N : ℤ) ^ 2) *
        ((ρ ^ 30) ^ (2 * (N : ℤ)) - (ρ ^ 30) ^ (-2 * (N : ℤ))) *
          trefoilTwist (ρ ^ 30) r N) =
      2 * ∑ t ∈ range (10 * r),
        ρ ^ (-6 * ((t : ℤ) - 1) ^ 2) * trefoilFourier (ρ ^ 30) r t := by
  have h0 : ρ ≠ 0 := hρ.ne_zero (by omega)
  have hpos : 0 < 120 * r := by omega
  have ha : IsPrimitiveRoot (ρ ^ 30) (4 * r) := hρ.pow hpos (by ring)
  have hp : Function.Periodic (fun m : ℤ => ρ ^ (-6 * m ^ 2)) ((10 * r : ℕ) : ℤ) := fun m =>
    zpow_eq_of_dvd_sub hρ hpos ⟨-m - 5 * r, by push_cast; ring⟩
  have hF : ∀ s : ℤ, Function.Periodic
      (fun t : ℤ => ρ ^ (-6 * (t + s) ^ 2) * trefoilFourier (ρ ^ 30) r t) ((10 * r : ℕ) : ℤ) :=
    fun s t => by
      simp only [trefoilFourier]
      congr 1
      · exact zpow_eq_of_dvd_sub hρ hpos ⟨-t - s - 5 * r, by push_cast; ring⟩
      · exact sum_congr rfl fun N _ => congrArg _ (zpow_eq_of_dvd_sub ha (by omega)
          ⟨5 * (N : ℤ), by push_cast; ring⟩)
  have hm : ∀ N : ℕ, (∑ m ∈ range (10 * r), ρ ^ (-6 * (m : ℤ) ^ 2)) *
      ((ρ ^ 30) ^ (5 * (N : ℤ) ^ 2) *
        ((ρ ^ 30) ^ (2 * (N : ℤ)) - (ρ ^ 30) ^ (-2 * (N : ℤ))) * trefoilTwist (ρ ^ 30) r N) =
      ∑ m ∈ range (10 * r), ρ ^ (-6 * (m : ℤ) ^ 2) *
        (trefoilTwist (ρ ^ 30) r N * (ρ ^ 30) ^ (2 * ((m : ℤ) + 1) * N) -
          trefoilTwist (ρ ^ 30) r N * (ρ ^ 30) ^ (2 * ((m : ℤ) + -1) * N)) := fun N => by
    rw [← sum_range_add_of_periodic hp (-5 * N), sum_mul]
    refine sum_congr rfl fun m _ => ?_
    simp only [← zpow_natCast ρ 30, ← zpow_mul, mul_sub, sub_mul, ← mul_assoc, ← zpow_add₀ h0,
      mul_right_comm _ (trefoilTwist (ρ ^ ((30 : ℕ) : ℤ)) r N)]
    push_cast
    ring_nf
  rw [mul_sum, sum_congr rfl fun N _ => hm N, sum_comm]
  simp only [← mul_sum, sum_sub_distrib, mul_sub]
  have e : ∀ s : ℤ, ∑ m ∈ range (10 * r), ρ ^ (-6 * (m : ℤ) ^ 2) *
      ∑ N ∈ range (2 * r), trefoilTwist (ρ ^ 30) r N * (ρ ^ 30) ^ (2 * ((m : ℤ) + s) * N) =
      ∑ t ∈ range (10 * r), ρ ^ (-6 * ((t : ℤ) + -s) ^ 2) * trefoilFourier (ρ ^ 30) r t :=
    fun s => by
      rw [← sum_range_add_of_periodic (hF (-s)) s]
      exact sum_congr rfl fun m _ => by
        simp only [trefoilFourier]
        ring_nf
  rw [e, e, ← sum_range_neg_of_periodic (hF (- -1))]
  have hodd : ∀ t : ℤ, trefoilFourier (ρ ^ 30) r (-t) = -trefoilFourier (ρ ^ 30) r t := fun t => by
    have hq : Function.Periodic (fun N : ℤ => trefoilTwist (ρ ^ 30) r N *
        (ρ ^ 30) ^ (2 * t * N)) ((2 * r : ℕ) : ℤ) := fun N => by
      simp only
      rw [trefoilTwist_periodic ha hr]
      exact congrArg _ (zpow_eq_of_dvd_sub ha (by omega) ⟨t, by push_cast; ring⟩)
    rw [trefoilFourier, trefoilFourier, ← sum_range_neg_of_periodic hq, ← sum_neg_distrib]
    refine sum_congr rfl fun N _ => ?_
    rw [trefoilTwist_neg]
    ring_nf
  simp only [hodd, mul_neg, sum_neg_distrib, sub_neg_eq_add, two_mul]
  congr 1
  all_goals exact sum_congr rfl fun t _ => by ring_nf

/-- The product of the quadratic sums. -/
theorem six_mul_gauss_mul_gauss (hρ : IsPrimitiveRoot ρ (120 * r)) (hr : 0 < r) :
    6 * ((∑ N ∈ range (2 * r), (ρ ^ 30) ^ (-(N : ℤ) ^ 2)) *
        ∑ m ∈ range (10 * r), ρ ^ (-6 * (m : ℤ) ^ 2)) =
      (∑ n ∈ range (2 * 3 * (2 * r)), (ρ ^ (-5 : ℤ)) ^ ((n : ℤ) ^ 2)) *
        ∑ n ∈ range (60 * r), ρ ^ (-(n : ℤ) ^ 2) := by
  have h0 : ρ ≠ 0 := hρ.ne_zero (by omega)
  have hpos : 0 < 120 * r := by omega
  have hp : Function.Periodic (fun m : ℤ => ρ ^ (-6 * m ^ 2)) ((10 * r : ℕ) : ℤ) := fun m =>
    zpow_eq_of_dvd_sub hρ hpos ⟨-m - 5 * r, by push_cast; ring⟩
  have h5 : IsPrimitiveRoot (ρ ^ (-5 : ℤ)) (2 * (2 * 3 * (2 * r))) := by
    have h : IsPrimitiveRoot (ρ ^ 5) (2 * (2 * 3 * (2 * r))) := hρ.pow (by omega) (by ring)
    simpa [zpow_neg, zpow_ofNat] using h.inv
  have e1 : (∑ N ∈ range (2 * r), (ρ ^ 30) ^ (-(N : ℤ) ^ 2)) *
      ∑ m ∈ range (10 * r), ρ ^ (-6 * (m : ℤ) ^ 2) =
      ∑ t ∈ range (10 * r), ρ ^ (-(t : ℤ) ^ 2) *
        residueSum (ρ ^ (-5 : ℤ)) 3 (2 * r) (-(t : ℤ)) := by
    simp only [sum_mul, residueSum]
    rw [sum_congr rfl fun (N : ℕ) (_ : N ∈ range (2 * r)) => congrArg ((ρ ^ 30) ^ (-(N : ℤ) ^ 2) * ·)
      (sum_range_add_of_periodic hp (-5 * (N : ℤ))).symm]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun N _ => ?_
    simp only [← zpow_natCast ρ 30, ← zpow_mul, ← zpow_add₀ h0]
    push_cast
    ring_nf
  have hGsplit := sum_range_mul_eq (fun n : ℤ => ρ ^ (-n ^ 2)) (10 * r) 6
  rw [show 10 * r * 6 = 60 * r by ring] at hGsplit
  rw [e1, hGsplit, mul_sum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [residueSum_neg h5 (by norm_num) (by omega), mul_left_comm, six_mul_residueSum hρ hr,
    mul_left_comm, ← mul_assoc (ρ ^ (-(t : ℤ) ^ 2)), ← zpow_add₀ h0, neg_add_cancel, zpow_zero,
    one_mul, sixSum]
  push_cast
  ring_nf

/-- The sum of the star with weights `2, 3, 5` over residues modulo `10 r`. -/
theorem starGaussSum_two_three_five (hρ : IsPrimitiveRoot ρ (120 * r)) (hr : 0 < r) :
    starGaussSum ρ 2 3 5 r =
      2 * ∑ t ∈ range (10 * r), if (r : ℤ) ∣ (t : ℤ) then 0 else
        ρ ^ (12 * (t : ℤ)) * starKernel ρ r t / (ρ ^ (60 * (t : ℤ)) - ρ ^ (-60 * (t : ℤ))) := by
  have h0 : ρ ≠ 0 := hρ.ne_zero (by omega)
  have hpos : 0 < 120 * r := by omega
  set T : ℤ → K := fun t => if (r : ℤ) ∣ t then 0 else
    ρ ^ (12 * t) * starKernel ρ r t / (ρ ^ (60 * t) - ρ ^ (-60 * t)) with hT
  have hper : Function.Periodic T ((10 * r : ℕ) : ℤ) := fun t => by
    have hd : (r : ℤ) ∣ t + ((10 * r : ℕ) : ℤ) ↔ (r : ℤ) ∣ t :=
      dvd_add_left ⟨10, by push_cast; ring⟩
    simp only [hT, hd, starKernel, show t + ((10 * r : ℕ) : ℤ) - 25 = t - 25 + (10 * r : ℕ) by ring,
      show t + ((10 * r : ℕ) : ℤ) + 25 = t + 25 + (10 * r : ℕ) by ring,
      show t + ((10 * r : ℕ) : ℤ) - 5 = t - 5 + (10 * r : ℕ) by ring,
      show t + ((10 * r : ℕ) : ℤ) + 5 = t + 5 + (10 * r : ℕ) by ring, sixSum_periodic hρ hr _]
    rw [zpow_eq_of_dvd_sub hρ hpos (x := 12 * (t + ((10 * r : ℕ) : ℤ))) (y := 12 * t)
        ⟨1, by push_cast; ring⟩,
      zpow_eq_of_dvd_sub hρ hpos (x := 60 * (t + ((10 * r : ℕ) : ℤ))) (y := 60 * t)
        ⟨5, by push_cast; ring⟩,
      zpow_eq_of_dvd_sub hρ hpos (x := -60 * (t + ((10 * r : ℕ) : ℤ))) (y := -60 * t)
        ⟨-5, by push_cast; ring⟩]
  rw [two_mul]
  nth_rewrite 2 [show ∑ t ∈ range (10 * r), (if (r : ℤ) ∣ (t : ℤ) then 0 else
      ρ ^ (12 * (t : ℤ)) * starKernel ρ r t / (ρ ^ (60 * (t : ℤ)) - ρ ^ (-60 * (t : ℤ)))) =
    ∑ t ∈ range (10 * r), T (-(t : ℤ)) from (sum_range_neg_of_periodic hper).symm]
  rw [starGaussSum, show 2 * (2 * 3 * 5) * r = 10 * r * 6 by ring, ← sum_add_distrib,
    sum_range_mul_eq (fun n : ℤ => if (r : ℤ) ∣ n then 0 else ρ ^ (-n ^ 2) *
      ((ρ ^ (2 * n * ((3 : ℕ) * (5 : ℕ) : ℤ)) - ρ ^ (-(2 * n * ((3 : ℕ) * (5 : ℕ) : ℤ)))) *
        (ρ ^ (2 * n * ((2 : ℕ) * (5 : ℕ) : ℤ)) - ρ ^ (-(2 * n * ((2 : ℕ) * (5 : ℕ) : ℤ)))) *
        (ρ ^ (2 * n * ((2 : ℕ) * (3 : ℕ) : ℤ)) - ρ ^ (-(2 * n * ((2 : ℕ) * (3 : ℕ) : ℤ))))) /
      (ρ ^ (2 * n * ((2 : ℕ) * (3 : ℕ) * (5 : ℕ) : ℤ)) -
        ρ ^ (-(2 * n * ((2 : ℕ) * (3 : ℕ) * (5 : ℕ) : ℤ))))) (10 * r) 6]
  refine sum_congr rfl fun t _ => ?_
  simp only [hT, dvd_neg, starKernel_neg hρ hr]
  by_cases h : (r : ℤ) ∣ (t : ℤ)
  · rw [if_pos h, if_pos h, add_zero]
    exact sum_eq_zero fun i _ => if_pos (dvd_add h ⟨10 * i, by push_cast; ring⟩)
  · rw [if_neg h, if_neg h]
    have hni : ∀ i : ℕ, ¬(r : ℤ) ∣ (t : ℤ) + ((10 * r : ℕ) : ℤ) * i := fun i hd =>
      h ((dvd_add_left (show (r : ℤ) ∣ ((10 * r : ℕ) : ℤ) * i from
        ⟨10 * i, by push_cast; ring⟩)).1 hd)
    simp only [hni, if_false]
    push_cast
    have hz : ∀ (i : ℕ) (k : ℤ), (120 : ℤ) * r ∣ k * (10 * r) →
        ρ ^ (k * ((t : ℤ) + 10 * r * i)) = ρ ^ (k * t) := fun i k ⟨c, hc⟩ =>
      zpow_eq_of_dvd_sub hρ hpos ⟨c * i, by push_cast; linear_combination (i : ℤ) * hc⟩
    have z1 : ∀ i : ℕ, ρ ^ (2 * ((t : ℤ) + 10 * r * i) * 6) = ρ ^ (12 * (t : ℤ)) := fun i =>
      by rw [← hz i 12 ⟨1, by ring⟩]; ring_nf
    have z2 : ∀ i : ℕ, ρ ^ (-(2 * ((t : ℤ) + 10 * r * i) * 6)) = ρ ^ (-12 * (t : ℤ)) :=
      fun i => by rw [← hz i (-12) ⟨-1, by ring⟩]; ring_nf
    have z3 : ∀ i : ℕ, ρ ^ (2 * ((t : ℤ) + 10 * r * i) * 30) = ρ ^ (60 * (t : ℤ)) :=
      fun i => by rw [← hz i 60 ⟨5, by ring⟩]; ring_nf
    have z4 : ∀ i : ℕ, ρ ^ (-(2 * ((t : ℤ) + 10 * r * i) * 30)) = ρ ^ (-60 * (t : ℤ)) :=
      fun i => by rw [← hz i (-60) ⟨-5, by ring⟩]; ring_nf
    simp only [z1, z2, z3, z4, ← sum_div]
    have hker : starKernel ρ r t * (ρ ^ (12 * (t : ℤ)) - ρ ^ (-12 * (t : ℤ))) =
        ∑ i ∈ range 6, ρ ^ (-((t : ℤ) + 10 * r * i) ^ 2) *
          ((ρ ^ (2 * ((t : ℤ) + 10 * r * i) * 15) -
              ρ ^ (-(2 * ((t : ℤ) + 10 * r * i) * 15))) *
            (ρ ^ (2 * ((t : ℤ) + 10 * r * i) * 10) -
              ρ ^ (-(2 * ((t : ℤ) + 10 * r * i) * 10))) *
            (ρ ^ (12 * (t : ℤ)) - ρ ^ (-12 * (t : ℤ)))) := by
      simp only [starKernel, sixSum, ← sum_add_distrib, mul_sum, ← sum_sub_distrib, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      simp only [mul_sub, sub_mul, mul_add, add_mul, ← mul_assoc, ← zpow_add₀ h0]
      ring_nf
    rw [← hker, show -60 * -(t : ℤ) = 60 * t by ring, show 60 * -(t : ℤ) = -60 * t by ring,
      show 12 * -(t : ℤ) = -12 * t by ring,
      ← neg_sub (ρ ^ (60 * (t : ℤ))) (ρ ^ (-60 * (t : ℤ))), div_neg, ← sub_eq_add_neg, ← sub_div]
    ring_nf

/-- **The finite sum of the Poincaré sphere as a Gaussian sum.** -/
theorem starGaussSum_poincare [CharZero K] (hρ : IsPrimitiveRoot ρ (120 * r)) (hr : 0 < r) :
    starGaussSum ρ 2 3 5 r = 2 * ρ * (∑ n ∈ range (60 * r), ρ ^ (-(n : ℤ) ^ 2)) *
      (-ρ ^ 120 * ∑ j ∈ range r, (ρ ^ 120) ^ j *
        ∏ i ∈ Icc (j + 1) (2 * j + 1), (1 - (ρ ^ 120) ^ i)) := by
  have h0 : ρ ≠ 0 := hρ.ne_zero (by omega)
  have ha : IsPrimitiveRoot (ρ ^ 30) (4 * r) := hρ.pow (by omega) (by ring)
  have hA := sum_gauss_mul_sum_twist hρ hr
  rw [sum_gauss_mul_trefoilTwist ha hr, ← pow_mul ρ 30 4] at hA
  have hG := six_mul_gauss_mul_gauss hρ hr
  set G5 := ∑ n ∈ range (2 * 3 * (2 * r)), (ρ ^ (-5 : ℤ)) ^ ((n : ℤ) ^ 2) with hG5
  have hG50 : G5 ≠ 0 := by
    have h5 : IsPrimitiveRoot (ρ ^ 5) (2 * (2 * 3 * (2 * r))) := hρ.pow (by omega) (by ring)
    have h := sum_zpow_neg_sq_ne_zero h5 (by omega) ⟨3 * (2 * r), by ring⟩
    simpa [hG5, zpow_neg, inv_zpow, zpow_ofNat] using h
  have hterm : ∀ t : ℕ, 6 * (ρ ^ (-6 * ((t : ℤ) - 1) ^ 2) * trefoilFourier (ρ ^ 30) r t) =
      G5 * ρ ^ (-121 : ℤ) * if (r : ℤ) ∣ (t : ℤ) then 0 else
        ρ ^ (12 * (t : ℤ)) * starKernel ρ r t / (ρ ^ (60 * (t : ℤ)) - ρ ^ (-60 * (t : ℤ))) := by
    intro t
    split_ifs with h
    · rw [trefoilFourier_eq_zero ha hr h]
      simp
    · have hd : ρ ^ (60 * (t : ℤ)) - ρ ^ (-60 * (t : ℤ)) ≠ 0 := fun e => h (by
        have e' : ρ ^ (120 * (t : ℤ)) = 1 := by
          rw [show (120 : ℤ) * t = 60 * t + 60 * t by ring, zpow_add₀ h0]
          nth_rewrite 1 [sub_eq_zero.1 e]
          rw [← zpow_add₀ h0]
          ring_nf
          simp
        rw [hρ.zpow_eq_one_iff_dvd, Nat.cast_mul, Nat.cast_ofNat,
          mul_dvd_mul_iff_left (by norm_num)] at e'
        exact e')
      have hH := one_add_zpow_mul_trefoilFourier ha hr (t : ℤ)
      have hK := six_mul_gauss_mul_sum_trefoilStep hρ hr (t : ℤ)
      rw [← hH] at hK
      have e60 : (ρ ^ 30) ^ (2 * (t : ℤ)) = ρ ^ (60 * (t : ℤ)) := by
        rw [← zpow_natCast ρ 30, ← zpow_mul]; push_cast; ring_nf
      have e1 : ρ ^ (12 * (t : ℤ) - 121) = ρ ^ (12 * (t : ℤ)) * ρ ^ (-121 : ℤ) := by
        rw [← zpow_add₀ h0]; ring_nf
      have e2 : ρ ^ (-60 * (t : ℤ)) * ρ ^ (60 * (t : ℤ)) = 1 := by
        rw [← zpow_add₀ h0]; ring_nf; simp
      rw [e60, e1] at hK
      rw [mul_div, eq_div_iff hd]
      linear_combination hK + 6 * ρ ^ (-6 * ((t : ℤ) - 1) ^ 2) *
        trefoilFourier (ρ ^ 30) r t * e2
  have hS := starGaussSum_two_three_five hρ hr
  set S := starGaussSum ρ 2 3 5 r with hS'
  have hA' : 6 * ((∑ m ∈ range (10 * r), ρ ^ (-6 * (m : ℤ) ^ 2)) *
      (-2 * (∑ N ∈ range (2 * r), (ρ ^ 30) ^ (-(N : ℤ) ^ 2)) *
        ∑ j ∈ range r, (ρ ^ 120) ^ j * ∏ i ∈ Icc (j + 1) (2 * j + 1), (1 - (ρ ^ 120) ^ i))) =
      G5 * ρ ^ (-121 : ℤ) * S := by
    rw [hA, hS, mul_left_comm (6 : K), mul_sum, sum_congr rfl fun t _ => hterm t, ← mul_sum,
      mul_left_comm]
  have e121 : ρ ^ (-121 : ℤ) * (ρ * ρ ^ 120) = 1 := by
    rw [← pow_succ', ← zpow_natCast ρ (120 + 1), ← zpow_add₀ h0]
    norm_num
  refine mul_left_cancel₀ hG50 ?_
  linear_combination (-(ρ * ρ ^ 120)) * hA' + (-(G5 * S)) * e121 +
    (-2 * ρ * ρ ^ 120 * ∑ j ∈ range r, (ρ ^ 120) ^ j *
      ∏ i ∈ Icc (j + 1) (2 * j + 1), (1 - (ρ ^ 120) ^ i)) * hG

/-- The sum of `n ρ^(n²)` over a progression moves by `60 r ρ^(s²)` when shifted by `60`. -/
theorem sum_mul_zpow_sq_add_sixty (hρ : IsPrimitiveRoot ρ (120 * r)) (hr : 0 < r) (s : ℤ) :
    ∑ m ∈ range r, ((60 * (m : ℤ) + (s + 60) : ℤ) : K) * ρ ^ ((60 * (m : ℤ) + (s + 60)) ^ 2) =
      (∑ m ∈ range r, ((60 * (m : ℤ) + s : ℤ) : K) * ρ ^ ((60 * (m : ℤ) + s) ^ 2)) +
        ((60 * r : ℕ) : K) * ρ ^ (s ^ 2) := by
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
  set g : ℕ → K := fun m => ((60 * (m : ℤ) + s : ℤ) : K) * ρ ^ ((60 * (m : ℤ) + s) ^ 2) with hg
  rw [sum_congr rfl fun (m : ℕ) (_ : m ∈ range r) => show
    ((60 * (m : ℤ) + (s + 60) : ℤ) : K) * ρ ^ ((60 * (m : ℤ) + (s + 60)) ^ 2) -
      ((60 * (m : ℤ) + s : ℤ) : K) * ρ ^ ((60 * (m : ℤ) + s) ^ 2) = g (m + 1) - g m by
    simp only [hg]; push_cast; ring_nf, sum_range_sub]
  simp only [hg]
  rw [zpow_eq_of_dvd_sub hρ (by omega) (x := (60 * (r : ℤ) + s) ^ 2) (y := s ^ 2)
    ⟨30 * r + s, by push_cast; ring⟩]
  push_cast
  ring_nf

/-- **The value at zero of the signs of period sixty.** -/
theorem mul_two_mul_one_sub_poincareSum [CharZero K] (hρ : IsPrimitiveRoot ρ (120 * r))
    (hr : 0 < r) :
    ((60 * r : ℕ) : K) * (2 * ρ * (1 - (-ρ ^ 120 * ∑ j ∈ range r, (ρ ^ 120) ^ j *
        ∏ i ∈ Icc (j + 1) (2 * j + 1), (1 - (ρ ^ 120) ^ i)))) =
      -∑ n ∈ range (60 * r), (n : K) * (poincareSign K n * ρ ^ ((n : ℤ) ^ 2)) := by
  have hv := mul_starGaussSum (p₁ := 2) (p₂ := 3) (p₃ := 5) (N := r) (by decide) (by decide)
    (by decide) (by norm_num) hr (ρ := ρ) (by convert hρ using 1; ring)
  rw [starGaussSum_poincare hρ hr, show 2 * (2 * 3 * 5) * r = 60 * r by ring] at hv
  have hG : ∑ n ∈ range (60 * r), ρ ^ (-(n : ℤ) ^ 2) ≠ 0 :=
    sum_zpow_neg_sq_ne_zero (by convert hρ using 1; ring) (by omega) ⟨30 * r, by ring⟩
  set W := -ρ ^ 120 * ∑ j ∈ range r, (ρ ^ 120) ^ j *
    ∏ i ∈ Icc (j + 1) (2 * j + 1), (1 - (ρ ^ 120) ^ i)
  set V : ℤ → K := fun s =>
    ∑ m ∈ range r, ((60 * (m : ℤ) + s : ℤ) : K) * ρ ^ ((60 * (m : ℤ) + s) ^ 2) with hV
  have hsum : ∑ n ∈ range (60 * r), (n : K) * (poincareSign K n * ρ ^ ((n : ℤ) ^ 2)) =
      ∑ t ∈ range 60, poincareSign K t * V t := by
    have h := sum_range_mul_eq (fun n : ℤ => (n : K) * (poincareSign K n.toNat * ρ ^ (n ^ 2))) 60 r
    simp only [Int.cast_natCast, Int.toNat_natCast] at h
    rw [h]
    refine sum_congr rfl fun t _ => ?_
    simp only [hV, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have et : ((t : ℤ) + ((60 : ℕ) : ℤ) * i).toNat = t + 60 * i := by omega
    have ep : poincareSign K (t + 60 * i) = poincareSign K t := by
      simp only [poincareSign, Nat.add_mul_mod_self_left]
    rw [et, ep]
    push_cast
    ring_nf
  have key : ∑ e ∈ starSigns, ((e.1 * e.2.1 * e.2.2 : ℤ) : K) * ∑ m ∈ range r,
      ((2 * ((2 : ℕ) * (3 : ℕ) * (5 : ℕ) : ℤ) * m + starResidue 2 3 5 e : ℤ) : K) *
        ρ ^ ((2 * ((2 : ℕ) * (3 : ℕ) * (5 : ℕ) : ℤ) * (m : ℤ) + starResidue 2 3 5 e) ^ 2) =
      V (-1) - V 11 - V 19 + V 31 - V 29 + V 41 + V 49 - V 61 := by
    rw [sum_starSigns]
    simp only [hV, starResidue]
    norm_num
    ring
  have s1 : V 59 = V (-1) + ((60 * r : ℕ) : K) * ρ := by
    simpa [hV] using sum_mul_zpow_sq_add_sixty hρ hr (-1)
  have s2 : V 61 = V 1 + ((60 * r : ℕ) : K) * ρ := by
    simpa [hV] using sum_mul_zpow_sq_add_sixty hρ hr 1
  rw [key] at hv
  rw [hsum]
  simp [sum_range_succ, poincareSign]
  refine mul_left_cancel₀ hG ?_
  push_cast at hv s1 s2 ⊢
  linear_combination -hv + (∑ n ∈ range (60 * r), ρ ^ (-(n : ℤ) ^ 2)) * (-s2 - s1)

end EichlerIntegral
