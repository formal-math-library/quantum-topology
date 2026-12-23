/-
The kernel of the screening derivation of `sl₂`.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The kernel of the screening derivation of `sl₂`

Let `u(t)` and `x(t)` be power series with `x' = -u x` and `x(0) = 1`, so that `x(t)` is the
exponential of minus the integral of `u(t)`.  The derivation that sends the coefficients of `u` to
those of `2 x` kills the coefficients of `v = u² / 4 + u' / 2`, the Miura transform of `u`.  If the
coefficients of `u` generate the algebra, then those of `v` generate the kernel.

## Main results

* `ComplementaryLemmas.Screening.apply_eq_zero_iff_mem`: a derivation of `S[t]` that kills `S` and sends
  `t` to `1` has the kernel `S`.
* `ComplementaryLemmas.Screening.apply_coeff_miura`: the coefficients of the Miura transform are killed.
* `ComplementaryLemmas.Screening.apply_eq_zero_iff_mem_adjoin_miura`: they generate the kernel.
-/

open Finset PowerSeries

noncomputable section

namespace ComplementaryLemmas.Screening

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A] (D : Derivation K A A)

/-- A sum of powers of `t` with coefficients in the subalgebra `S` that is killed by `D` lies in
`S`, if `D` kills `S` and sends `t` to `1`. -/
theorem sum_mem_of_apply_eq_zero {t : A} (ht : D t = 1) {S : Subalgebra K A}
    (hS : ∀ a ∈ S, D a = 0) (d : ℕ) (c : ℕ → A) (hc : ∀ k, c k ∈ S)
    (h : D (∑ k ∈ range (d + 1), c k * t ^ k) = 0) : ∑ k ∈ range (d + 1), c k * t ^ k ∈ S := by
  induction d generalizing c with
  | zero => simpa using hc 0
  | succ d ih =>
    have hD : t * D (∑ k ∈ range (d + 2), c k * t ^ k) =
        ∑ k ∈ range (d + 2), (k : A) * c k * t ^ k := by
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz, hS _ (hc k), Derivation.leibniz_pow, ht]
      rcases k with _ | k
      · simp
      · simp only [smul_eq_mul, nsmul_eq_mul, add_tsub_cancel_right]
        ring
    have hf : ((d + 1 : ℕ) : K) • ∑ k ∈ range (d + 2), c k * t ^ k =
        ∑ k ∈ range (d + 1), ((d + 1 : ℕ) - k : K) • c k * t ^ k := by
      rw [h, mul_zero] at hD
      rw [← sub_zero (((d + 1 : ℕ) : K) • _), hD, smul_sum, ← sum_sub_distrib, sum_range_succ]
      simp only [Algebra.smul_def, map_sub, map_natCast]
      rw [← mul_assoc, sub_self, add_zero]
      exact sum_congr rfl fun k _ => by ring
    have := ih (fun k => ((d + 1 : ℕ) - k : K) • c k) (fun k => S.smul_mem (hc k) _)
      (by rw [← hf, D.map_smul, h, smul_zero])
    rw [← hf] at this
    have h1 := S.smul_mem this (((d + 1 : ℕ) : K)⁻¹)
    rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 d.succ_ne_zero), one_smul] at h1

/-- **A derivation with a slice.**  If `D` kills the subalgebra `S` and sends `t` to `1`, and every
element is a polynomial in `t` with coefficients in `S`, then `S` is the kernel of `D`. -/
theorem apply_eq_zero_iff_mem {t : A} (ht : D t = 1) {S : Subalgebra K A} (hS : ∀ a ∈ S, D a = 0)
    {f : A} (hf : f ∈ Algebra.adjoin S {t}) : D f = 0 ↔ f ∈ S := by
  refine ⟨fun h => ?_, hS f⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hf
  obtain ⟨p, rfl⟩ := hf
  change D (Polynomial.aeval t p) = 0 at h
  change Polynomial.aeval t p ∈ S
  rw [Polynomial.aeval_eq_sum_range] at h ⊢
  exact sum_mem_of_apply_eq_zero D ht hS _ (fun k => (p.coeff k : A)) (fun k => (p.coeff k).2) h

variable (K) in
/-- The Miura transform `u² / 4 + u' / 2` of a power series `u`: the connection `∂_t + p₋₁ + u(t)`
of `sl₂` is gauge equivalent to the oper `∂_t² - v(t)` with this `v`.  For fields `b = -u` it is
`(b² - 2 b') / 4`. -/
def miura (u : A⟦X⟧) : A⟦X⟧ := (4⁻¹ : K) • u ^ 2 + (2⁻¹ : K) • d⁄dX A u

variable {D} {u x : A⟦X⟧}

/-- **The coefficients of the Miura transform are killed** by a derivation that sends the
coefficients of `u` to those of `2 x`, if `x' = -u x`. -/
theorem apply_coeff_miura (hx : d⁄dX A x = -(u * x)) (hD : ∀ n, D (coeff n u) = 2 * coeff n x)
    (n : ℕ) : D (coeff n (miura K u)) = 0 := by
  have h : coeff (n + 1) x * (n + 1) = -∑ p ∈ antidiagonal n, coeff p.1 u * coeff p.2 x := by
    rw [← coeff_derivative, hx, map_neg, coeff_mul]
  have hs : ∑ p ∈ antidiagonal n, coeff p.2 u * coeff p.1 x =
      ∑ p ∈ antidiagonal n, coeff p.1 u * coeff p.2 x :=
    Nat.sum_antidiagonal_swap (f := fun p => coeff p.1 u * coeff p.2 x)
  have h1 : D (coeff (n + 1) u * (n + 1)) = 2 * (coeff (n + 1) x * (n + 1)) := by
    rw [← Nat.cast_succ, Derivation.leibniz, Derivation.map_natCast, hD, smul_zero, zero_add,
      smul_eq_mul]
    ring
  have h2 : D (coeff n (u ^ 2)) = 4 * ∑ p ∈ antidiagonal n, coeff p.1 u * coeff p.2 x := by
    rw [pow_two, coeff_mul, map_sum]
    simp only [Derivation.leibniz, hD, smul_eq_mul, mul_left_comm _ (2 : A), sum_add_distrib,
      ← mul_sum, hs]
    ring
  have hc (c : K) (hc : c ≠ 0) (a : A) : c⁻¹ • (algebraMap K A c * a) = a := by
    rw [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h4 := hc 4 (by norm_num)
  have h5 := hc 2 (by norm_num)
  rw [map_ofNat] at h4 h5
  rw [miura, map_add, map_add, coeff_smul, coeff_smul, D.map_smul, D.map_smul, h2,
    coeff_derivative, h1, h, h4, h5, add_neg_cancel]

/-- The coefficients of `u` are polynomials in the first one, with coefficients generated by those
of the Miura transform. -/
theorem coeff_mem_adjoin_miura (u : A⟦X⟧) (n : ℕ) :
    coeff n u ∈ Algebra.adjoin (Algebra.adjoin K (Set.range fun n => coeff n (miura K u)))
      {coeff 0 u} := by
  set S := Algebra.adjoin K (Set.range fun n => coeff n (miura K u)) with hS
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact Algebra.subset_adjoin rfl
    · have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
      have h : coeff (n + 1) u = (2 * ((n + 1 : ℕ) : K)⁻¹) • (coeff n (miura K u) -
          (4⁻¹ : K) • ∑ p ∈ antidiagonal n, coeff p.1 u * coeff p.2 u) := by
        rw [miura, map_add, coeff_smul, coeff_smul, pow_two, coeff_mul, add_sub_cancel_left,
          coeff_derivative, smul_smul, mul_right_comm, mul_inv_cancel₀ two_ne_zero, one_mul,
          ← Nat.cast_succ, mul_comm, ← map_natCast (algebraMap K A), ← Algebra.smul_def, smul_smul,
          inv_mul_cancel₀ hn, one_smul]
      have hv : coeff n (miura K u) ∈ S := Algebra.subset_adjoin ⟨n, rfl⟩
      rw [h]
      refine Subalgebra.smul_mem ((Algebra.adjoin S {coeff 0 u}).restrictScalars K)
        (sub_mem ?_ (Subalgebra.smul_mem _ (sum_mem fun p hp => ?_) _)) _
      · exact (Algebra.adjoin S {coeff 0 u}).algebraMap_mem ⟨_, hv⟩
      · rw [mem_antidiagonal] at hp
        exact mul_mem (ih p.1 (by omega)) (ih p.2 (by omega))

/-- **The kernel of the screening derivation.**  Let `x' = -u x` and `x(0) = 1`, and let the
coefficients of `u` generate the algebra.  A derivation that sends them to the coefficients of `2 x`
has for its kernel the subalgebra generated by the coefficients of the Miura transform of `u`. -/
theorem apply_eq_zero_iff_mem_adjoin_miura (hx : d⁄dX A x = -(u * x)) (hx0 : coeff 0 x = 1)
    (hD : ∀ n, D (coeff n u) = 2 * coeff n x)
    (hu : Algebra.adjoin K (Set.range fun n => coeff n u) = ⊤) (f : A) :
    D f = 0 ↔ f ∈ Algebra.adjoin K (Set.range fun n => coeff n (miura K u)) := by
  set S := Algebra.adjoin K (Set.range fun n => coeff n (miura K u)) with hS
  have hkill (a : A) (ha : a ∈ S) : D a = 0 := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => obtain ⟨n, rfl⟩ := ha; exact apply_coeff_miura hx hD n
    | algebraMap c => exact D.map_algebraMap c
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | mul a b _ _ ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  have h2 : ((2⁻¹ : K) • D) (coeff 0 u) = 1 := by
    rw [Derivation.smul_apply, hD, hx0, mul_one, ← map_ofNat (algebraMap K A), Algebra.smul_def,
      ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have htop : f ∈ (Algebra.adjoin S {coeff 0 u}).restrictScalars K := by
    have : Algebra.adjoin K (Set.range fun n => coeff n u) ≤
        (Algebra.adjoin S {coeff 0 u}).restrictScalars K :=
      Algebra.adjoin_le (Set.range_subset_iff.2 (coeff_mem_adjoin_miura u))
    exact this (hu ▸ Algebra.mem_top)
  rw [← apply_eq_zero_iff_mem ((2⁻¹ : K) • D) h2 (S := S)
    (fun a ha => by rw [Derivation.smul_apply, hkill a ha, smul_zero]) htop, Derivation.smul_apply,
    smul_eq_zero_iff_right (inv_ne_zero two_ne_zero)]

end ComplementaryLemmas.Screening
