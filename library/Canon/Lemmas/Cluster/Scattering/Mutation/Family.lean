/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.ClusterFamily
import Canon.Lemmas.Cluster.Scattering.Mutation.Shear

/-!
# Families of cluster diagrams

The rescaled wall functions of a cluster diagram with multipliers form a consistent family that
has the far series far along `p*(n)` on the hyperplane of `n`. These properties are all that the
mutation invariance uses.

## Main definitions

* `Cluster.IsClusterFamily`: a consistent family with the far series.
* `Cluster.mutationExponent`: the number of extra reflections of an exponent.

## Main statements

* `Cluster.ScatteringDiagram.IsClusterDiagram.isClusterFamily`.
-/

noncomputable section

namespace Cluster

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {K : Type*} [Field K]
  [CharZero K]

/-- A family is that of a cluster diagram with the multipliers `d`: it is consistent at the
parameter `1` and has the far series far along `p*(n)` on every hyperplane. -/
structure IsClusterFamily (B : Matrix ι ex ℤ) (d : ι → ℕ+)
    (F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries K) : Prop where
  /-- The matrix is skew-symmetric on the exchangeable indices. -/
  skew : ∀ i j : ex, B i j = -B j i
  /-- The matrix has the multipliers. -/
  multipliers : HasMultipliers B d
  /-- The family is consistent. -/
  consistent : IsConsistentFamily B (1 : Kˣ) F
  /-- The family has the far series far along `p*(n)`. -/
  far : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ (y : ι → ℝ) (j : ℕ), ∃ T₀ : ℝ, ∀ T ≥ T₀,
    IsGenericOn (wallNormal n) (y + T • fun i => (wallExponent B n i : ℝ)) →
      PowerSeries.coeff j (F n (y + T • fun i => (wallExponent B n i : ℝ))) =
        PowerSeries.coeff j (farSeries K d n)

/-- The rescaled wall functions of a cluster diagram are a cluster family. -/
theorem ScatteringDiagram.IsClusterDiagram.isClusterFamily {B : Matrix ι ex ℤ}
    {𝔇 : ScatteringDiagram B K} {d : ι → ℕ+} (h : 𝔇.IsClusterDiagram d)
    (hB : ∀ i j : ex, B i j = -B j i) :
    IsClusterFamily B d (𝔇.rescale d).wallFunctionAt :=
  ⟨hB, h.1, h.isConsistentFamily_rescale hB,
    fun _ hn y j => h.exists_coeff_rescale_eq_farSeries hB hn y j⟩

/-- How much further the coordinate at `k` is reflected for the exponent `m` on the side `e`: the
positive part of `-e * m k * d k / D`. -/
def mutationExponent (d : ι → ℕ+) (k : ex) (e : ℤ) (m : ι → ℤ) : ℕ :=
  (-e * ((d k : ℕ) * m k / multiplierLcm d)).toNat

omit [DecidableEq ι] in
/-- The extra reflections of the two sides differ by the pairing of the exponent with `e k`. -/
theorem mutationExponent_sub (d : ι → ℕ+) (k : ex) (e : ℤ) (m : ι → ℤ) :
    (mutationExponent d k (-e) m : ℤ) - mutationExponent d k e m =
      e * ((d k : ℕ) * m k / multiplierLcm d) := by
  rw [mutationExponent, mutationExponent, neg_neg, neg_mul]
  omega

/-- The exponent in the new seed, computed on the side `e`. -/
def mutationPoint (B : Matrix ι ex ℤ) (d : ι → ℕ+) (k : ex) (e : ℤ) (m : ι → ℤ) : ι → ℤ :=
  shearPoint (k : ι) (mutationShift B d k e) m +
    fun i => (mutationExponent d k e m : ℤ) * B i k

/-- The exponent in the new seed is the same on both sides. -/
theorem mutationPoint_neg {B : Matrix ι ex ℤ} (hB : ∀ i j : ex, B i j = -B j i) {d : ι → ℕ+}
    (hd : HasMultipliers B d) (k : ex) (e : ℤ) {m : ι → ℤ} (hm : IsMultiplierExponent d m) :
    mutationPoint B d k (-e) m = mutationPoint B d k e m := by
  have hkk : B k k = 0 := by have := hB k k; omega
  have hD : (multiplierLcm d : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (multiplierLcm_ne_zero d)
  funext i
  simp only [mutationPoint, Pi.add_apply]
  rcases eq_or_ne i (k : ι) with rfl | hi
  · simp [hkk]
  · rw [shearPoint_of_ne hi, shearPoint_of_ne hi]
    obtain ⟨a, ha⟩ := (hd i k).2
    obtain ⟨b, hb⟩ := hm k
    have h1 := mutationShift_sub (B := B) d k e i
    have h2 := mutationExponent_sub d k e m
    rw [ha, Int.mul_ediv_cancel_left _ hD] at h1
    rw [hb, Int.mul_ediv_cancel_left _ hD] at h2
    refine mul_left_cancel₀ hD ?_
    linear_combination (-(multiplierLcm d : ℤ) * m k) * h1 + ((multiplierLcm d : ℤ) * B i k) * h2
      + (e * m k) * ha - (e * B i k) * hb

end Cluster
