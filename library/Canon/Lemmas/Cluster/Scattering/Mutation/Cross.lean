/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.Mutation.Walls

/-!
# Crossing the hyperplane of the mutated index

On two sides of a generic point of the hyperplane of `e k` the series of an exponent differ on
each layer of degrees with the same coordinates off `k` by a power of `1 + X`.

## Main statements

* `Cluster.IsClusterFamily.coeff_thetaTransport_cross`.
-/

open Matrix Finset

namespace Cluster.IsClusterFamily

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {K : Type*} [Field K]
  [CharZero K] {B : Matrix ι ex ℤ} {d : ι → ℕ+} {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries K}

/-- Across a generic point of the hyperplane of `e k`, from the side `f`, a series changes on
each layer of degrees by a power of `1 + X`. -/
theorem coeff_thetaTransport_cross (h : IsClusterFamily B d F) (k : ex) {f : ℤ}
    (hf : f = 1 ∨ f = -1) {m : ι → ℤ}
    {base x a b : ι → ℝ} (hbase : IsGenericOn 0 base) (ha : IsGenericOn 0 a)
    (hb : IsGenericOn 0 b) (hx : IsGenericOn (wallNormal (Finsupp.single k 1 : ex →₀ ℕ)) x)
    (hak : 0 < (f : ℝ) * a k) (hbk : (f : ℝ) * b k < 0) (ν : ex →₀ ℕ)
    (hsigns : ∀ p ≤ ν, intPairing (wallNormal p) x ≠ 0 →
      0 < intPairing (wallNormal p) a * intPairing (wallNormal p) x ∧
      0 < intPairing (wallNormal p) b * intPairing (wallNormal p) x) :
    MvPowerSeries.coeff ν (thetaTransport B 1 F m base b) =
      ∑ i ∈ range (ν k + 1), PowerSeries.coeff i (ratPower (1 + PowerSeries.X)
          (((d k : ℕ) : ℚ) / multiplierLcm d * ((f * (m + wallExponent B ν) k : ℤ) : ℚ))) *
        MvPowerSeries.coeff (ν.update k (ν k - i)) (thetaTransport B 1 F m base a) := by
  classical
  have hkk : B k k = 0 := by have := h.skew k k; omega
  have hsplit : ∀ i ≤ ν k, ν.update k (ν k - i) + Finsupp.single k i = ν := fun i hi => by
    ext j
    rcases eq_or_ne j k with rfl | hj
    · simp [Nat.sub_add_cancel hi]
    · simp [hj]
  have hheight : ∀ i ≤ ν k, (m + wallExponent B (ν.update k (ν k - i))) k =
      (m + wallExponent B ν) k := fun i hi => by
    conv_rhs => rw [← hsplit i hi, wallExponent_add]
    simp [wallExponent, Matrix.mulVec, dotProduct, Finsupp.single_apply, hkk]
  rw [h.consistent.coeff_thetaTransport_trans h.skew hbase (m := m) ha hb ν,
    ← Finset.sum_subset (s₁ := (range (ν k + 1)).image fun i =>
      (ν.update k (ν k - i), Finsupp.single k i))]
  · rw [Finset.sum_image fun i _ i' _ e => by
      simpa using DFunLike.congr_fun (congrArg Prod.snd e) k]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hle : Finsupp.single k i ≤ ν := Finsupp.single_le_iff.2 hi'
    rw [h.coeff_pathTransport_cross_single k hf hx ha hb hak hbk hsigns _ hle,
      if_pos (by rw [offDegree, Finsupp.erase_single]; simp), Finsupp.single_eq_same,
      hheight i hi', mul_comm (MvPowerSeries.coeff _ _)]
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    exact mem_antidiagonal.2 (hsplit i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  · intro p hp hne
    have hle : p.2 ≤ ν := le_add_self.trans (mem_antidiagonal.1 hp).le
    rw [h.coeff_pathTransport_cross_single k hf hx ha hb hak hbk hsigns _ hle, if_neg, mul_zero]
    intro h0
    have he := offDegree_eq_zero_iff.1 h0
    refine hne (Finset.mem_image.2 ⟨p.2 k, Finset.mem_range.2 (Nat.lt_succ_of_le (hle k)),
      Prod.ext ?_ he.symm⟩)
    ext j
    have := DFunLike.congr_fun (mem_antidiagonal.1 hp) j
    rw [Finsupp.add_apply, he] at this
    rcases eq_or_ne j k with rfl | hj
    · simp at this ⊢
      omega
    · simp [hj] at this ⊢
      omega

end Cluster.IsClusterFamily
