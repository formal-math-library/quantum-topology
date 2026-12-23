import Canon.Lemmas.ComplementaryLemmas.PhiGamma.CohenValuation
import Canon.Lemmas.ComplementaryLemmas.PhiGamma.NaturalTopology

/-!
# The fraction field of the Cohen ring of the cyclotomic tower is not a topological ring

Let `A` be the Cohen ring of the cyclotomic tower over `ℚ_p`, with the weak topology. In the natural
topology of `B = A[1/p]` the subgroup `A + ℤ_p⟦X⟧[1/p]` is open. Each neighbourhood of zero contains
all `p ^ k X ^ (-j)` for some `k`, and for every `k` some `X ^ m / p ^ (k + 1)`, and the products
`1 / (p X)` lie outside that subgroup. So multiplication on `B` is not continuous.
-/

namespace ComplementaryLemmas.PhiGamma

open PowerSeries Topology

namespace Fractions

variable {A : Type*} [CommRing A]

theorem pow_mul_divPow (p : A) (n : ℕ) (a : A) :
    algebraMap A (Fractions p) p ^ n * divPow p n a = algebraMap A _ a := by
  rw [divPow_apply, ← mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul]

/-- Two fractions with denominators `p ^ m` and `p ^ n` are equal if they are so crosswise. -/
theorem divPow_eq_iff [IsDomain A] {p : A} (hp : p ≠ 0) {m n : ℕ} {a b : A} :
    divPow p m a = divPow p n b ↔ p ^ n * a = p ^ m * b := by
  have hinj : Function.Injective (algebraMap A (Fractions p)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hp)
  have hu : IsUnit (algebraMap A (Fractions p) p ^ (m + n)) :=
    (IsLocalization.Away.algebraMap_isUnit p).pow _
  rw [← hu.mul_right_inj, ← hinj.eq_iff, map_mul, map_mul, map_pow, map_pow,
    ← pow_mul_divPow p m a, ← pow_mul_divPow p n b, pow_add, mul_assoc, mul_assoc, mul_left_comm]

end Fractions

namespace CohenRing

open Fractions

variable (p : ℕ) [Fact p.Prime]

/-- The subgroup `A + ℤ_p⟦X⟧[1/p]` of `B = A[1/p]`: the fractions `y / p ^ n` with
`y ∈ p ^ n A + ℤ_p⟦X⟧`. -/
noncomputable def polarSubgroup : AddSubgroup (Fractions (p : CohenRing p)) where
  carrier := {x | ∃ n, ∃ y ∈ weakSubgroup p (n, 0), divPow (p : CohenRing p) n y = x}
  zero_mem' := ⟨0, 0, zero_mem _, map_zero _⟩
  add_mem' := by
    have hp : (p : CohenRing p) ≠ 0 := by simpa using pow_prime_ne_zero (p := p) 1
    have h (m n : ℕ) (y : CohenRing p) : divPow (p : CohenRing p) n y =
        divPow (p : CohenRing p) (n + m) (p ^ m * y) :=
      (divPow_eq_iff hp).2 (by rw [pow_add, mul_assoc])
    have hmem (m n : ℕ) {y : CohenRing p} (hy : y ∈ weakSubgroup p (n, 0)) :
        p ^ m * y ∈ weakSubgroup p (n + m, 0) := by
      obtain ⟨f, z, rfl⟩ := hy
      refine ⟨p ^ m * f, z, ?_⟩
      simp only [map_mul, map_pow, map_natCast, pow_zero, one_mul, pow_add]
      ring
    rintro _ _ ⟨n, y, hy, rfl⟩ ⟨m, z, hz, rfl⟩
    refine ⟨n + m, p ^ m * y + p ^ n * z, add_mem (hmem m n hy) ?_, ?_⟩
    · rw [add_comm n]
      exact hmem n m hz
    · rw [map_add, ← h, add_comm n, ← h]
  neg_mem' := by
    rintro _ ⟨n, y, hy, rfl⟩
    exact ⟨n, -y, neg_mem hy, map_neg _ _⟩

theorem isOpen_polarSubgroup : IsOpen (polarSubgroup p : Set (Fractions (p : CohenRing p))) := by
  let _ : TopologicalSpace (Fractions (p : CohenRing p) ⧸ polarSubgroup p) := ⊥
  have : DiscreteTopology (Fractions (p : CohenRing p) ⧸ polarSubgroup p) := ⟨rfl⟩
  have h : Continuous (QuotientAddGroup.mk' (polarSubgroup p)) := by
    refine continuous_of_divPow _ fun n => ?_
    refine continuous_of_continuousAt_zero
      ((QuotientAddGroup.mk' (polarSubgroup p)).comp (divPow (p : CohenRing p) n)) ?_
    refine ContinuousAt.congr (f := fun _ => 0) continuousAt_const ?_
    filter_upwards [(hasBasis_nhds 0).mem_of_mem (i := (n, 0)) trivial] with y hy
    rw [sub_zero] at hy
    have h1 : divPow (p : CohenRing p) n y ∈ polarSubgroup p := ⟨n, y, hy, rfl⟩
    exact ((QuotientAddGroup.eq_zero_iff _).2 h1).symm
  have h0 := (isOpen_discrete {0}).preimage h
  convert h0 using 1
  ext x
  exact (QuotientAddGroup.eq_zero_iff x).symm

/-- Multiplication on the fraction field of the Cohen ring of the cyclotomic tower over `ℚ_p` is not
continuous for the natural topology. -/
theorem not_continuousMul_fractions : ¬ ContinuousMul (Fractions (p : CohenRing p)) := by
  intro h
  have hp : (p : CohenRing p) ≠ 0 := by simpa using pow_prime_ne_zero (p := p) 1
  have h0 : (fun x : Fractions (p : CohenRing p) × Fractions (p : CohenRing p) => x.1 * x.2) ⁻¹'
      polarSubgroup p ∈ 𝓝 (0, 0) :=
    ((isOpen_polarSubgroup p).preimage h.continuous_mul).mem_nhds (by
      rw [Set.mem_preimage, mul_zero]
      exact zero_mem _)
  obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.1 h0
  have hdiv (n : ℕ) {s : Set (Fractions (p : CohenRing p))} (hs : s ∈ 𝓝 0) :
      ∃ i, ∀ y ∈ weakSubgroup p i, divPow (p : CohenRing p) n y ∈ s := by
    have h1 := (continuous_divPow (p : CohenRing p) n).tendsto 0
    rw [map_zero] at h1
    obtain ⟨i, -, hi⟩ := (hasBasis_nhds 0).mem_iff.1 (h1 hs)
    exact ⟨i, fun y hy => hi (by rwa [Set.mem_ofPred_eq, sub_zero])⟩
  obtain ⟨i, hi⟩ := hdiv 0 hs
  obtain ⟨j, hj⟩ := hdiv (i.1 + 1) ht
  have h1 := hst (Set.mk_mem_prod (hi _ (pow_mul_mem_weakSubgroup i (invX p ^ (j.2 + 1))))
    (hj (ofPowerSeries p (X ^ j.2)) ⟨1, 0, by rw [mul_one, mul_zero, add_zero]⟩))
  obtain ⟨n, y, ⟨f, z, rfl⟩, h2⟩ := h1
  replace h2 := (divPow_eq_iff hp).1 (h2.trans (divPow_mul_divPow ..))
  have h3 : invX p ^ (j.2 + 1) * ofPowerSeries p X ^ (j.2 + 1) = 1 := by
    rw [← mul_pow, invX_mul, one_pow]
  have h4 : (p : CohenRing p) ^ (n + i.1 + 1) ∣
      ofPowerSeries p ((p : ℤ_[p]⟦X⟧) ^ (n + i.1) - (p : ℤ_[p]⟦X⟧) ^ (i.1 + 1) * (X * f)) := by
    refine ⟨ofPowerSeries p X * z, ?_⟩
    have h5 := congrArg (ofPowerSeries p X * ·) h2
    simp only [map_mul, map_sub, map_pow, map_natCast, pow_zero, one_mul] at h5 ⊢
    linear_combination -h5 - (p : CohenRing p) ^ (n + i.1) * h3
  have h6 := pow_dvd_coeff h4 0
  rw [map_sub, ← map_natCast (C (R := ℤ_[p])), ← map_pow, ← map_pow, coeff_C_mul, coeff_zero_C,
    coeff_zero_X_mul, mul_zero, sub_zero] at h6
  have h7 := (pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_isUnit).1 h6
  omega

end CohenRing

end ComplementaryLemmas.PhiGamma
