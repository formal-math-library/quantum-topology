/-
The Gaussian sum of a star with three pairwise coprime weights.
-/
import Canon.Lemmas.EichlerIntegral.BrieskornGauss.QuadraticSum
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Tactic.FieldSimp

/-!
# The Gaussian sum of a star with three coprime weights

Let `p₁, p₂, p₃` be pairwise coprime, `P` their product, `L = 2 P N` and `ρ` a primitive root of
unity of order `2 L`.  With `z = ρ^(2n)` the sum of

`ρ^(-n²) ∏ᵢ (z^(P/pᵢ) - z^(-P/pᵢ)) / (z^P - z^(-P))`

over the `n` modulo `L` not divisible by `N` is, up to the quadratic sum `∑_n ρ^(-n²)`, a sum of
`n ρ^(n²)` over the eight progressions `n ≡ P ± P/p₁ ± P/p₂ ± P/p₃ (mod 2P)`.  The proof expands
the denominator in a finite geometric series and uses that `∑_m ρ^((2Pm + a)²)` depends on `a`
only up to multiplication by the square roots of `1` modulo `4 P`.

* `EichlerIntegral.residueSum_mul_eq`: this invariance;
* `EichlerIntegral.mul_starGaussSum`: the value of the sum.
-/

open Finset

namespace EichlerIntegral

/-- A sum over a period is unchanged by multiplication with a square root of `1`. -/
theorem sum_range_mul_of_periodic {M : Type*} [AddCommMonoid M] {f : ℤ → M} {p : ℕ}
    (hf : Function.Periodic f (p : ℤ)) (hp : 0 < p) {u : ℤ} (hu : (p : ℤ) ∣ u ^ 2 - 1) :
    ∑ t ∈ range p, f (u * t) = ∑ t ∈ range p, f t := by
  have hp' : (p : ℤ) ≠ 0 := by omega
  have hmem : ∀ t : ℕ, ((u * t) % (p : ℤ)).toNat ∈ range p := fun t => mem_range.2 (by
    have := Int.emod_lt_of_pos (u * t) (by omega : (0 : ℤ) < p)
    omega)
  have hinv : ∀ t ∈ range p, ((u * (((u * t) % (p : ℤ)).toNat : ℤ)) % (p : ℤ)).toNat = t := by
    intro t ht
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp'), Int.mul_emod, Int.emod_emod,
      ← Int.mul_emod]
    obtain ⟨k, hk⟩ := hu
    rw [show u * (u * t) = (t : ℤ) + p * (k * t) by linear_combination (t : ℤ) * hk,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by simpa using ht)]
    simp
  refine sum_nbij' (fun t => ((u * t) % (p : ℤ)).toNat) (fun t => ((u * t) % (p : ℤ)).toNat)
    (fun t _ => hmem t) (fun t _ => hmem t) hinv hinv fun t _ => ?_
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp'), Int.emod_def, mul_comm (p : ℤ)]
  exact (hf.sub_int_mul_eq _).symm

/-- `(1 - w) ∑_{m<n} m w^m` in closed form. -/
theorem one_sub_mul_sum_range_mul_pow {R : Type*} [CommRing R] (w : R) (n : ℕ) :
    (1 - w) * ∑ m ∈ range n, (m : R) * w ^ m = w * ∑ m ∈ range n, w ^ m - n * w ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih]
    push_cast
    ring

variable {K : Type*} [Field K] {ρ : K} {P N : ℕ}

/-- The quadratic sum over the residues `2 P m + a` modulo `2 P N`. -/
def residueSum (ρ : K) (P N : ℕ) (a : ℤ) : K :=
  ∑ m ∈ range N, ρ ^ ((2 * (P : ℤ) * (m : ℤ) + a) ^ 2)

/-- The summand of the quadratic sum has the period `N`. -/
theorem residueTerm_periodic (hρ : IsPrimitiveRoot ρ (2 * (2 * P * N))) (hP : 0 < P) (hN : 0 < N)
    (a : ℤ) : Function.Periodic (fun m : ℤ => ρ ^ ((2 * (P : ℤ) * m + a) ^ 2)) (N : ℤ) := fun m =>
  zpow_eq_of_dvd_sub hρ (by positivity) ⟨2 * P * m + a + P * N, by push_cast; ring⟩

/-- The quadratic sum depends only on the class of `a` modulo `2 P`. -/
theorem residueSum_periodic (hρ : IsPrimitiveRoot ρ (2 * (2 * P * N))) (hP : 0 < P) (hN : 0 < N) :
    Function.Periodic (residueSum ρ P N) (2 * P : ℤ) := fun a => by
  rw [residueSum, residueSum, ← sum_range_add_of_periodic (residueTerm_periodic hρ hP hN a) 1]
  exact sum_congr rfl fun m _ => by ring_nf

/-- The quadratic sum is even in `a`. -/
theorem residueSum_neg (hρ : IsPrimitiveRoot ρ (2 * (2 * P * N))) (hP : 0 < P) (hN : 0 < N)
    (a : ℤ) : residueSum ρ P N (-a) = residueSum ρ P N a := by
  rw [residueSum, residueSum, ← sum_range_neg_of_periodic (residueTerm_periodic hρ hP hN (-a))]
  exact sum_congr rfl fun m _ => by ring_nf

/-- The Fourier expansion of the quadratic sum. -/
theorem two_mul_residueSum (hρ : IsPrimitiveRoot ρ (2 * (2 * P * N))) (hP : 0 < P) (hN : 0 < N)
    (a : ℤ) :
    ((2 * P : ℕ) : K) * residueSum ρ P N a =
      (∑ n ∈ range (2 * P * N), ρ ^ ((n : ℤ) ^ 2)) *
        ∑ t ∈ range (2 * P), ρ ^ (2 * (N : ℤ) * t * a - (N : ℤ) ^ 2 * (t : ℤ) ^ 2) := by
  have h0 : ρ ≠ 0 := hρ.ne_zero (by positivity)
  have hL : 0 < 2 * P * N := by positivity
  have hper : Function.Periodic (fun n : ℤ => ρ ^ (n ^ 2)) ((2 * P * N : ℕ) : ℤ) := by
    simpa using zpow_mul_sq_periodic hρ hL ⟨P * N, by ring⟩ 1
  have hord : IsPrimitiveRoot (ρ ^ (2 * N)) (2 * P) := hρ.pow (by positivity) (by ring)
  have h : ∀ t : ℕ, (∑ n ∈ range (2 * P * N), ρ ^ ((n : ℤ) ^ 2)) *
      ρ ^ (2 * (N : ℤ) * t * a - (N : ℤ) ^ 2 * (t : ℤ) ^ 2) =
      ∑ n ∈ range (2 * P * N), ρ ^ (((n : ℤ) + a) ^ 2) * (ρ ^ (2 * N)) ^ (-(n : ℤ) * t) := by
    intro t
    rw [← sum_range_add_of_periodic hper (a - N * t), sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [← zpow_natCast ρ (2 * N), ← zpow_mul, ← zpow_add₀ h0, ← zpow_add₀ h0]
    congr 1
    push_cast
    ring
  rw [mul_sum _ _ (∑ n ∈ range (2 * P * N), ρ ^ ((n : ℤ) ^ 2)), sum_congr rfl fun t _ => h t,
    sum_comm]
  simp only [← mul_sum, sum_zpow_mul_eq_ite hord, dvd_neg]
  rw [sum_range_mul_eq (fun n => ρ ^ ((n + a) ^ 2) *
    if ((2 * P : ℕ) : ℤ) ∣ n then ((2 * P : ℕ) : K) else 0) (2 * P) N, sum_eq_single 0,
    residueSum, mul_sum]
  · refine sum_congr rfl fun m _ => ?_
    simp only [Nat.cast_zero, zero_add, dvd_mul_right, if_true]
    rw [mul_comm]
    congr 2
  · intro t ht h0'
    refine sum_eq_zero fun i _ => ?_
    rw [if_neg, mul_zero]
    intro hd
    rw [dvd_add_left (dvd_mul_right _ _), Int.natCast_dvd_natCast] at hd
    exact h0' (Nat.eq_zero_of_dvd_of_lt hd (mem_range.1 ht))
  · intro h'
    exact absurd (mem_range.2 (by positivity)) h'

/-- **The quadratic sum is invariant under the square roots of `1` modulo `4 P`.** -/
theorem residueSum_mul_eq [CharZero K] (hρ : IsPrimitiveRoot ρ (2 * (2 * P * N))) (hP : 0 < P)
    (hN : 0 < N) {u : ℤ} (hu : (4 * P : ℤ) ∣ u ^ 2 - 1) (a : ℤ) :
    residueSum ρ P N (u * a) = residueSum ρ P N a := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (show 2 * P ≠ 0 by omega) : ((2 * P : ℕ) : K) ≠ 0) ?_
  rw [two_mul_residueSum hρ hP hN, two_mul_residueSum hρ hP hN]
  congr 1
  have hpos : 0 < 2 * (2 * P * N) := by positivity
  have hper : Function.Periodic
      (fun t : ℤ => ρ ^ (2 * (N : ℤ) * t * a - (N : ℤ) ^ 2 * t ^ 2)) ((2 * P : ℕ) : ℤ) := fun t =>
    zpow_eq_of_dvd_sub hρ hpos ⟨a - N * t - N * P, by push_cast; ring⟩
  rw [← sum_range_mul_of_periodic hper (by omega)
    (show ((2 * P : ℕ) : ℤ) ∣ u ^ 2 - 1 from Dvd.dvd.trans ⟨2, by push_cast; ring⟩ hu)]
  obtain ⟨k, hk⟩ := hu
  refine sum_congr rfl fun t _ => zpow_eq_of_dvd_sub hρ hpos ⟨k * N * (t : ℤ) ^ 2, ?_⟩
  push_cast
  linear_combination (N : ℤ) ^ 2 * (t : ℤ) ^ 2 * hk

/-- Changing the sign of the part divisible by all weights but the odd weight `p`. -/
theorem residueSum_flip [CharZero K] (hρ : IsPrimitiveRoot ρ (2 * (2 * P * N))) (hP : 0 < P)
    (hN : 0 < N) {p c : ℕ} (hpc : P = p * c) (hp : Odd p) (hcop : p.Coprime c) {x : ℤ}
    (hx : (p : ℤ) ∣ x) :
    residueSum ρ P N (P - ((c : ℤ) + x)) = residueSum ρ P N (P - (-(c : ℤ) + x)) := by
  obtain ⟨A, B, hAB⟩ : IsCoprime (p : ℤ) ((2 * c : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2
      (by simpa using Nat.Coprime.mul_right (Nat.coprime_two_right.2 hp) hcop)
  obtain ⟨y, rfl⟩ := hx
  subst hpc
  push_cast at hAB
  have hu : (4 * (p * c : ℕ) : ℤ) ∣ (2 * A * p - 1) ^ 2 - 1 :=
    ⟨-(2 * A * B), by push_cast; linear_combination (4 * A * (p : ℤ)) * hAB⟩
  rw [← residueSum_mul_eq hρ hP hN hu,
    ← (residueSum_periodic hρ hP hN).int_mul (-2 * B * c - A + 2 * B * y)
      (((p * c : ℕ) : ℤ) - (-(c : ℤ) + p * y))]
  congr 1
  push_cast
  linear_combination (2 * ((p : ℤ) * c - p * y)) * hAB

/-- The eight triples of signs. -/
def starSigns : Finset (ℤ × ℤ × ℤ) := {1, -1} ×ˢ {1, -1} ×ˢ {1, -1}

/-- A sum over the triples of signs, written out. -/
theorem sum_starSigns {M : Type*} [AddCommMonoid M] (f : ℤ × ℤ × ℤ → M) :
    ∑ e ∈ starSigns, f e = f (1, 1, 1) + f (1, 1, -1) + (f (1, -1, 1) + f (1, -1, -1)) +
      (f (-1, 1, 1) + f (-1, 1, -1) + (f (-1, -1, 1) + f (-1, -1, -1))) := by
  simp only [starSigns, sum_product, sum_pair (show (1 : ℤ) ≠ -1 by decide)]

variable {p₁ p₂ p₃ : ℕ}

/-- The representative `P - ε₁ p₂ p₃ - ε₂ p₁ p₃ - ε₃ p₁ p₂` of a progression. -/
def starResidue (p₁ p₂ p₃ : ℕ) (e : ℤ × ℤ × ℤ) : ℤ :=
  (p₁ : ℤ) * p₂ * p₃ - (e.1 * (p₂ * p₃) + e.2.1 * (p₁ * p₃) + e.2.2 * (p₁ * p₂))

/-- The signed sum of the quadratic sums of the eight progressions, weighted by the
representatives, vanishes. -/
theorem sum_sign_mul_residue_mul_residueSum [CharZero K] (h12 : p₁.Coprime p₂)
    (h13 : p₁.Coprime p₃) (h23 : p₂.Coprime p₃) (hP : 0 < p₁ * p₂ * p₃) (hN : 0 < N)
    (hρ : IsPrimitiveRoot ρ (2 * (2 * (p₁ * p₂ * p₃) * N))) :
    ∑ e ∈ starSigns, ((e.1 * e.2.1 * e.2.2 : ℤ) : K) * (starResidue p₁ p₂ p₃ e : K) *
      residueSum ρ (p₁ * p₂ * p₃) N (starResidue p₁ p₂ p₃ e) = 0 := by
  set g : ℤ → K := fun s => residueSum ρ (p₁ * p₂ * p₃) N (((p₁ * p₂ * p₃ : ℕ) : ℤ) - s) with hg
  have hneg : ∀ s, g (-s) = g s := fun s => by
    simp only [hg]
    rw [← residueSum_neg hρ hP hN, ← residueSum_periodic hρ hP hN]
    congr 1
    ring
  set a : ℤ := p₂ * p₃ with ha
  set b : ℤ := p₁ * p₃ with hb
  set c : ℤ := p₁ * p₂ with hc
  have f1 : Odd p₁ → ∀ x, (p₁ : ℤ) ∣ x → g (a + x) = g (-a + x) := fun h x hx => by
    have := residueSum_flip hρ hP hN (p := p₁) (c := p₂ * p₃) (by ring) h
      (Nat.Coprime.mul_right h12 h13) hx
    push_cast at this
    simpa [hg, ha] using this
  have f2 : Odd p₂ → ∀ x, (p₂ : ℤ) ∣ x → g (b + x) = g (-b + x) := fun h x hx => by
    have := residueSum_flip hρ hP hN (p := p₂) (c := p₁ * p₃) (by ring) h
      (Nat.Coprime.mul_right h12.symm h23) hx
    push_cast at this
    simpa [hg, hb] using this
  have f3 : Odd p₃ → ∀ x, (p₃ : ℤ) ∣ x → g (c + x) = g (-c + x) := fun h x hx => by
    have := residueSum_flip hρ hP hN (p := p₃) (c := p₁ * p₂) (by ring) h
      (Nat.Coprime.mul_right h13.symm h23.symm) hx
    push_cast at this
    simpa [hg, hc] using this
  have d1 : (p₁ : ℤ) ∣ b ∧ (p₁ : ℤ) ∣ c := ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
  have d2 : (p₂ : ℤ) ∣ a ∧ (p₂ : ℤ) ∣ c := ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩
  have d3 : (p₃ : ℤ) ∣ a ∧ (p₃ : ℤ) ∣ b := ⟨dvd_mul_left _ _, dvd_mul_left _ _⟩
  have even2 : ∀ {p q : ℕ}, p.Coprime q → ¬Odd p → Odd q := fun {p q} h hp => by
    rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hp
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact fun hq => by simpa [h] using Nat.dvd_gcd hp hq
  have key : g (a + b - c) = g (a + b + c) ∧ g (a - b + c) = g (a + b + c) ∧
      g (-a + b + c) = g (a + b + c) := by
    have t3 : Odd p₃ → g (a + b - c) = g (a + b + c) := fun h => by
      rw [show a + b + c = c + (a + b) by ring, f3 h _ (dvd_add d3.1 d3.2)]
      ring_nf
    have t2 : Odd p₂ → g (a - b + c) = g (a + b + c) := fun h => by
      rw [show a + b + c = b + (a + c) by ring, f2 h _ (dvd_add d2.1 d2.2)]
      ring_nf
    have t1 : Odd p₁ → g (-a + b + c) = g (a + b + c) := fun h => by
      rw [show a + b + c = a + (b + c) by ring, f1 h _ (dvd_add d1.1 d1.2)]
      ring_nf
    by_cases o1 : Odd p₁
    · by_cases o2 : Odd p₂
      · refine ⟨?_, t2 o2, t1 o1⟩
        rw [← hneg, show -(a + b - c) = -a + (-b + c) by ring,
          ← f1 o1 _ (dvd_add d1.1.neg_right d1.2), show a + (-b + c) = a - b + c by ring, t2 o2]
      · have o3 := even2 h23 o2
        refine ⟨t3 o3, ?_, t1 o1⟩
        rw [← hneg, show -(a - b + c) = -c + (-a + b) by ring,
          ← f3 o3 _ (dvd_add d3.1.neg_right d3.2), show c + (-a + b) = -a + b + c by ring, t1 o1]
    · have o2 := even2 h12 o1
      have o3 := even2 h13 o1
      refine ⟨t3 o3, t2 o2, ?_⟩
      rw [← hneg, show -(-a + b + c) = -c + (a - b) by ring,
        ← f3 o3 _ (dvd_sub d3.1 d3.2), show c + (a - b) = a - b + c by ring, t2 o2]
  obtain ⟨k3, k2, k1⟩ := key
  have hval : ∀ e : ℤ × ℤ × ℤ, residueSum ρ (p₁ * p₂ * p₃) N (starResidue p₁ p₂ p₃ e) =
      g (e.1 * a + e.2.1 * b + e.2.2 * c) := fun e => by
    simp only [hg, starResidue, ha, hb, hc]
    push_cast
    ring_nf
  rw [sum_starSigns]
  simp only [hval]
  simp only [starResidue, one_mul, neg_mul, neg_neg, ← sub_eq_add_neg]
  rw [show a - b - c = -(-a + b + c) by ring, show -a + b - c = -(a - b + c) by ring,
    show -a - b + c = -(a + b - c) by ring, show -a - b - c = -(a + b + c) by ring]
  simp only [hneg, k1, k2, k3]
  simp only [ha, hb, hc]
  push_cast
  ring

/-- The Gaussian sum of the star with weights `p₁, p₂, p₃`, over the `n` not divisible by `N`. -/
def starGaussSum (ρ : K) (p₁ p₂ p₃ N : ℕ) : K :=
  ∑ n ∈ range (2 * (p₁ * p₂ * p₃) * N), if (N : ℤ) ∣ (n : ℤ) then 0 else
    ρ ^ (-(n : ℤ) ^ 2) *
      ((ρ ^ (2 * (n : ℤ) * (p₂ * p₃)) - ρ ^ (-(2 * (n : ℤ) * (p₂ * p₃)))) *
        (ρ ^ (2 * (n : ℤ) * (p₁ * p₃)) - ρ ^ (-(2 * (n : ℤ) * (p₁ * p₃)))) *
        (ρ ^ (2 * (n : ℤ) * (p₁ * p₂)) - ρ ^ (-(2 * (n : ℤ) * (p₁ * p₂))))) /
      (ρ ^ (2 * (n : ℤ) * (p₁ * p₂ * p₃)) - ρ ^ (-(2 * (n : ℤ) * (p₁ * p₂ * p₃))))

/-- **The value of the Gaussian sum of the star.** -/
theorem mul_starGaussSum [CharZero K] (h12 : p₁.Coprime p₂) (h13 : p₁.Coprime p₃)
    (h23 : p₂.Coprime p₃) (hP : 0 < p₁ * p₂ * p₃) (hN : 0 < N)
    (hρ : IsPrimitiveRoot ρ (2 * (2 * (p₁ * p₂ * p₃) * N))) :
    ((2 * (p₁ * p₂ * p₃) * N : ℕ) : K) * starGaussSum ρ p₁ p₂ p₃ N =
      -(∑ n ∈ range (2 * (p₁ * p₂ * p₃) * N), ρ ^ (-(n : ℤ) ^ 2)) *
        ∑ e ∈ starSigns, ((e.1 * e.2.1 * e.2.2 : ℤ) : K) * ∑ m ∈ range N,
          ((2 * (p₁ * p₂ * p₃ : ℤ) * m + starResidue p₁ p₂ p₃ e : ℤ) : K) *
            ρ ^ ((2 * (p₁ * p₂ * p₃ : ℤ) * (m : ℤ) + starResidue p₁ p₂ p₃ e) ^ 2) := by
  set P : ℤ := (p₁ : ℤ) * p₂ * p₃ with hPdef
  set L := 2 * (p₁ * p₂ * p₃) * N with hLdef
  set G := ∑ n ∈ range L, ρ ^ (-(n : ℤ) ^ 2) with hG
  have hL : 0 < L := by positivity
  have hpos : 0 < 2 * L := by omega
  have hLZ : (L : ℤ) = 2 * P * N := by simp only [hLdef, hPdef]; push_cast; ring
  have h0 : ρ ≠ 0 := hρ.ne_zero hpos.ne'
  set Q : ℤ → K := fun n => ρ ^ (-n ^ 2) * ρ ^ (-(2 * n * P)) *
    ((ρ ^ (2 * n * (p₂ * p₃)) - ρ ^ (-(2 * n * (p₂ * p₃)))) *
      (ρ ^ (2 * n * (p₁ * p₃)) - ρ ^ (-(2 * n * (p₁ * p₃)))) *
      (ρ ^ (2 * n * (p₁ * p₂)) - ρ ^ (-(2 * n * (p₁ * p₂))))) with hQ
  set F : ℤ → K := fun n => Q n * ∑ m ∈ range N, (m : K) * (ρ ^ (-(4 * n * P))) ^ m with hF
  set E : ℤ × ℤ × ℤ → ℕ → ℤ := fun e m => 2 * P * m + starResidue p₁ p₂ p₃ e with hE
  -- the summand through the finite geometric series
  have hS : ∀ n : ℕ, (N : K) * (if (N : ℤ) ∣ (n : ℤ) then 0 else
      ρ ^ (-(n : ℤ) ^ 2) *
        ((ρ ^ (2 * (n : ℤ) * (p₂ * p₃)) - ρ ^ (-(2 * (n : ℤ) * (p₂ * p₃)))) *
          (ρ ^ (2 * (n : ℤ) * (p₁ * p₃)) - ρ ^ (-(2 * (n : ℤ) * (p₁ * p₃)))) *
          (ρ ^ (2 * (n : ℤ) * (p₁ * p₂)) - ρ ^ (-(2 * (n : ℤ) * (p₁ * p₂))))) /
        (ρ ^ (2 * (n : ℤ) * (p₁ * p₂ * p₃)) - ρ ^ (-(2 * (n : ℤ) * (p₁ * p₂ * p₃))))) =
      -F n + (∑ m ∈ range N, (m : K)) * if (N : ℤ) ∣ (n : ℤ) then Q n else 0 := by
    intro n
    have hw : ρ ^ (-(4 * (n : ℤ) * P)) = 1 ↔ (N : ℤ) ∣ (n : ℤ) := by
      rw [hρ.zpow_eq_one_iff_dvd, Nat.cast_mul, hLZ, dvd_neg,
        show ((2 : ℕ) : ℤ) * (2 * P * N) = 4 * P * N by push_cast; ring,
        show 4 * (n : ℤ) * P = 4 * P * n by ring]
      exact mul_dvd_mul_iff_left (by
        simp only [hPdef]
        exact_mod_cast (by positivity : 4 * (p₁ * p₂ * p₃) ≠ 0))
    split_ifs with h
    · simp only [hF, hw.2 h, one_pow, mul_one]
      ring
    · have hne : ρ ^ (-(4 * (n : ℤ) * P)) ≠ 1 := fun e => h (hw.1 e)
      have hwN : (ρ ^ (-(4 * (n : ℤ) * P))) ^ N = 1 := by
        rw [← zpow_natCast, ← zpow_mul, hρ.zpow_eq_one_iff_dvd, Nat.cast_mul, hLZ]
        exact ⟨-(n : ℤ), by push_cast; ring⟩
      have hgeo := one_sub_mul_sum_range_mul_pow (ρ ^ (-(4 * (n : ℤ) * P))) N
      rw [geom_sum_eq hne, hwN, sub_self, zero_div, mul_zero, zero_sub, mul_one] at hgeo
      have hden : ρ ^ (2 * (n : ℤ) * (p₁ * p₂ * p₃)) - ρ ^ (-(2 * (n : ℤ) * (p₁ * p₂ * p₃))) =
          ρ ^ (2 * (n : ℤ) * P) * (1 - ρ ^ (-(4 * (n : ℤ) * P))) := by
        simp only [hPdef, mul_sub, mul_one, ← zpow_add₀ h0]
        ring_nf
      have hx : ρ ^ (2 * (n : ℤ) * P) * ρ ^ (-(2 * (n : ℤ) * P)) = 1 := by
        rw [← zpow_add₀ h0, add_neg_cancel, zpow_zero]
      rw [hden, mul_zero, add_zero]
      simp only [hF, hQ]
      generalize ∑ m ∈ range N, (m : K) * (ρ ^ (-(4 * (n : ℤ) * P))) ^ m = T at hgeo
      generalize (ρ ^ (2 * (n : ℤ) * (p₂ * p₃)) - ρ ^ (-(2 * (n : ℤ) * (p₂ * p₃)))) *
          (ρ ^ (2 * (n : ℤ) * (p₁ * p₃)) - ρ ^ (-(2 * (n : ℤ) * (p₁ * p₃)))) *
          (ρ ^ (2 * (n : ℤ) * (p₁ * p₂)) - ρ ^ (-(2 * (n : ℤ) * (p₁ * p₂)))) = X
      rw [mul_div, div_eq_iff (mul_ne_zero (zpow_ne_zero _ h0) (sub_ne_zero.2 (Ne.symm hne)))]
      linear_combination (ρ ^ (-(n : ℤ) ^ 2) * X * (1 - ρ ^ (-(4 * (n : ℤ) * P))) * T) * hx +
        ρ ^ (-(n : ℤ) ^ 2) * X * hgeo
  -- the part of the multiples of `N`
  have hZ : ∑ n ∈ range L, (if (N : ℤ) ∣ (n : ℤ) then Q n else 0) = 0 := by
    have hLN : (N : ℤ) ∣ (L : ℤ) := ⟨2 * P, by rw [hLZ]; ring⟩
    have hper : Function.Periodic (fun n : ℤ => if (N : ℤ) ∣ n then Q n else 0) (L : ℤ) := by
      intro n
      have hz : ∀ k : ℤ, ρ ^ (2 * (n + L) * k) = ρ ^ (2 * n * k) := fun k =>
        zpow_eq_of_dvd_sub hρ hpos ⟨k, by push_cast; ring⟩
      simp only [dvd_add_left hLN, hQ, ← mul_neg, hz]
      refine if_congr Iff.rfl ?_ rfl
      congr 2
      exact zpow_eq_of_dvd_sub hρ hpos
        ⟨-n - P * N, by push_cast; linear_combination (-(L : ℤ)) * hLZ⟩
    have h := sum_range_neg_of_periodic hper
    have hodd : ∀ n : ℤ, (if (N : ℤ) ∣ -n then Q (-n) else 0) =
        -(if (N : ℤ) ∣ n then Q n else 0) := fun n => by
      simp only [dvd_neg]
      split_ifs with hn
      · obtain ⟨k, rfl⟩ := hn
        have hP' : ρ ^ (2 * ((N : ℤ) * k) * P) = ρ ^ (-(2 * ((N : ℤ) * k) * P)) :=
          zpow_eq_of_dvd_sub hρ hpos ⟨k, by push_cast; rw [hLZ]; ring⟩
        simp only [hQ, neg_sq, mul_neg, neg_mul, neg_neg, hP']
        ring
      · simp
    simp only [hodd, sum_neg_distrib] at h
    exact CharZero.eq_neg_self_iff.1 h.symm
  -- the full sum, by completing the square
  have hperG : Function.Periodic (fun n : ℤ => ρ ^ (-n ^ 2)) (L : ℤ) := by
    simpa using zpow_mul_sq_periodic hρ hL ⟨p₁ * p₂ * p₃ * N, by simp only [hLdef]; ring⟩ (-1)
  have hsum : ∑ n ∈ range L, F n =
      G * ∑ e ∈ starSigns, ((e.1 * e.2.1 * e.2.2 : ℤ) : K) *
        ∑ m ∈ range N, (m : K) * ρ ^ (E e m ^ 2) := by
    have hFn : ∀ n : ℤ, F n = ∑ e ∈ starSigns, ((e.1 * e.2.1 * e.2.2 : ℤ) : K) *
        ∑ m ∈ range N, (m : K) * (ρ ^ (E e m ^ 2) * ρ ^ (-(n + E e m) ^ 2)) := by
      intro n
      simp only [hF, hQ, hE, starResidue, sum_starSigns, ← zpow_natCast (ρ ^ (-(4 * n * P))),
        ← zpow_mul, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      simp only [mul_sub, sub_mul, mul_left_comm _ (m : K), mul_assoc, ← zpow_add₀ h0]
      push_cast
      simp only [hPdef]
      ring_nf
    simp only [hFn]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [← mul_sum, sum_comm, mul_left_comm]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← mul_sum, ← mul_sum, sum_range_add_of_periodic hperG (E e m)]
    ring
  have hres : ∑ e ∈ starSigns, ((e.1 * e.2.1 * e.2.2 : ℤ) : K) *
      (starResidue p₁ p₂ p₃ e : K) * ∑ m ∈ range N, ρ ^ (E e m ^ 2) = 0 := by
    have := sum_sign_mul_residue_mul_residueSum h12 h13 h23 hP hN hρ
    simp only [residueSum, Nat.cast_mul] at this
    exact this
  have hNS : (N : K) * starGaussSum ρ p₁ p₂ p₃ N = -∑ n ∈ range L, F n := by
    rw [starGaussSum, mul_sum, sum_congr rfl fun n _ => hS n, sum_add_distrib, ← mul_sum, hZ,
      mul_zero, add_zero, sum_neg_distrib]
  have hsplit : ∀ e, ∑ m ∈ range N, ((E e m : ℤ) : K) * ρ ^ (E e m ^ 2) =
      2 * (P : K) * ∑ m ∈ range N, (m : K) * ρ ^ (E e m ^ 2) +
        (starResidue p₁ p₂ p₃ e : K) * ∑ m ∈ range N, ρ ^ (E e m ^ 2) := fun e => by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    simp only [hE]
    push_cast
    ring
  simp only [hE] at hsplit hsum hres
  rw [sum_congr rfl fun e (_ : e ∈ starSigns) =>
      (congrArg (((e.1 * e.2.1 * e.2.2 : ℤ) : K) * ·) (hsplit e)).trans
        (by simp only [mul_add, mul_left_comm _ (2 * (P : K)), ← mul_assoc]; rfl),
    show (L : K) = 2 * (P : K) * N by exact_mod_cast hLZ, mul_assoc, hNS, hsum, sum_add_distrib,
    hres, add_zero]
  simp only [mul_sum]
  rw [← sum_neg_distrib, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_neg_distrib, mul_sum]
  exact sum_congr rfl fun m _ => by ring

end EichlerIntegral
