/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Order.UpperLower.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# Changing the degrees of power series

An injective additive map of degrees carries power series in one set of variables to another. In
particular a power series in one variable can be read along the multiples of one degree.  Two
series agree on a lower set of degrees if their coefficients there agree; this is compatible with
products.

## Main definitions

* `Cluster.Positivity.pushDegree`: the ring homomorphism of an injective map of degrees.
* `Cluster.Positivity.rayHom`: a series in one variable along one degree.
* `Cluster.Positivity.SeriesAgree`: agreement on a set of degrees.
-/

namespace Cluster.Positivity

open Finset

variable {σ τ R : Type*} [CommRing R]

/-- Agreement of two series on the degrees of `D`. -/
def SeriesAgree (D : Set (σ →₀ ℕ)) (f g : MvPowerSeries σ R) : Prop :=
  ∀ ν ∈ D, MvPowerSeries.coeff ν f = MvPowerSeries.coeff ν g

namespace SeriesAgree

variable {D : Set (σ →₀ ℕ)} {f g h f' g' : MvPowerSeries σ R}

/-- Agreement is reflexive. -/
theorem refl (f : MvPowerSeries σ R) : SeriesAgree D f f := fun _ _ => rfl

/-- Agreement is symmetric. -/
theorem symm (H : SeriesAgree D f g) : SeriesAgree D g f := fun ν hν => (H ν hν).symm

/-- Agreement is transitive. -/
theorem trans (H : SeriesAgree D f g) (H' : SeriesAgree D g h) : SeriesAgree D f h :=
  fun ν hν => (H ν hν).trans (H' ν hν)

/-- Agreement on a lower set passes to products. -/
theorem mul (hD : IsLowerSet D) (H : SeriesAgree D f f') (H' : SeriesAgree D g g') :
    SeriesAgree D (f * g) (f' * g') := by
  classical
  intro ν hν
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [H p.1 (hD (hp ▸ le_self_add) hν), H' p.2 (hD (hp ▸ le_add_self) hν)]

end SeriesAgree

/-- The series `g` has no term of degree zero other than `1` and none in the degrees of `D`
other than `0`. -/
theorem seriesAgree_one_iff {D : Set (σ →₀ ℕ)} {g : MvPowerSeries σ R} :
    SeriesAgree D g 1 ↔ ∀ ν ∈ D, (ν = 0 → MvPowerSeries.coeff ν g = 1) ∧
      (ν ≠ 0 → MvPowerSeries.coeff ν g = 0) := by
  classical
  constructor
  · intro H ν hν
    rw [H ν hν, MvPowerSeries.coeff_one]
    exact ⟨fun h => if_pos h, fun h => if_neg h⟩
  · intro H ν hν
    rw [MvPowerSeries.coeff_one]
    split_ifs with h
    · exact (H ν hν).1 h
    · exact (H ν hν).2 h

/-- The coefficients of `f`, moved along `π`, zero off the image. -/
noncomputable def pushFun (π : (τ →₀ ℕ) →+ (σ →₀ ℕ)) (f : MvPowerSeries τ R) :
    MvPowerSeries σ R :=
  Function.extend π (fun u => MvPowerSeries.coeff u f) 0

variable {π : (τ →₀ ℕ) →+ (σ →₀ ℕ)} (hπ : Function.Injective π)

include hπ in
/-- The coefficient of a moved series in the image. -/
theorem coeff_pushFun (f : MvPowerSeries τ R) (u : τ →₀ ℕ) :
    MvPowerSeries.coeff (π u) (pushFun π f) = MvPowerSeries.coeff u f :=
  hπ.extend_apply (fun u => MvPowerSeries.coeff u f) 0 u

/-- The coefficient of a moved series off the image. -/
theorem coeff_pushFun_of_notMem (f : MvPowerSeries τ R) {ν : σ →₀ ℕ} (hν : ∀ u, π u ≠ ν) :
    MvPowerSeries.coeff ν (pushFun π f) = 0 :=
  Function.extend_apply' (fun u => MvPowerSeries.coeff u f) (0 : (σ →₀ ℕ) → R) ν
    fun ⟨u, hu⟩ => hν u hu

/-- The ring homomorphism of power series given by an injective additive map of degrees. -/
noncomputable def pushDegree : MvPowerSeries τ R →+* MvPowerSeries σ R where
  toFun := pushFun π
  map_one' := by
    classical
    ext ν
    by_cases h : ∃ u, π u = ν
    · obtain ⟨u, rfl⟩ := h
      rw [coeff_pushFun hπ, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
      simp only [map_eq_zero_iff π hπ]
    · push Not at h
      rw [coeff_pushFun_of_notMem _ h, MvPowerSeries.coeff_one,
        if_neg fun h0 => h 0 (by rw [h0, map_zero])]
  map_zero' := by
    ext ν
    by_cases h : ∃ u, π u = ν
    · obtain ⟨u, rfl⟩ := h
      simp [coeff_pushFun hπ]
    · push Not at h
      simp [coeff_pushFun_of_notMem _ h]
  map_add' f g := by
    ext ν
    by_cases h : ∃ u, π u = ν
    · obtain ⟨u, rfl⟩ := h
      simp [coeff_pushFun hπ]
    · push Not at h
      simp [coeff_pushFun_of_notMem _ h]
  map_mul' f g := by
    classical
    ext ν
    rw [MvPowerSeries.coeff_mul]
    by_cases h : ∃ u, π u = ν
    · obtain ⟨u, rfl⟩ := h
      rw [coeff_pushFun hπ, MvPowerSeries.coeff_mul,
        ← Finset.sum_subset (s₁ := (antidiagonal u).image fun p => (π p.1, π p.2)),
        Finset.sum_image fun x _ y _ e => Prod.ext (hπ (congrArg Prod.fst e))
          (hπ (congrArg Prod.snd e))]
      · exact Finset.sum_congr rfl fun p _ => by rw [coeff_pushFun hπ, coeff_pushFun hπ]
      · intro p hp
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
        rw [mem_antidiagonal] at hr ⊢
        rw [← map_add, hr]
      · intro p hp hnot
        by_cases h1 : ∃ a, π a = p.1
        · by_cases h2 : ∃ b, π b = p.2
          · obtain ⟨a, ha⟩ := h1
            obtain ⟨b, hb⟩ := h2
            rw [mem_antidiagonal] at hp
            refine absurd (Finset.mem_image.2 ⟨(a, b), mem_antidiagonal.2 (hπ ?_),
              Prod.ext ha hb⟩) hnot
            rw [map_add, ha, hb, hp]
          · push Not at h2
            rw [coeff_pushFun_of_notMem _ h2, mul_zero]
        · push Not at h1
          rw [coeff_pushFun_of_notMem _ h1, zero_mul]
    · push Not at h
      rw [coeff_pushFun_of_notMem _ h]
      refine (Finset.sum_eq_zero fun p hp => ?_).symm
      by_cases h1 : ∃ a, π a = p.1
      · by_cases h2 : ∃ b, π b = p.2
        · obtain ⟨a, ha⟩ := h1
          obtain ⟨b, hb⟩ := h2
          exact absurd (by rw [map_add, ha, hb, mem_antidiagonal.1 hp]) (h (a + b))
        · push Not at h2
          rw [coeff_pushFun_of_notMem _ h2, mul_zero]
      · push Not at h1
        rw [coeff_pushFun_of_notMem _ h1, zero_mul]

/-- The coefficient of a pushed series in the image. -/
theorem coeff_pushDegree (f : MvPowerSeries τ R) (u : τ →₀ ℕ) :
    MvPowerSeries.coeff (π u) (pushDegree hπ f) = MvPowerSeries.coeff u f :=
  coeff_pushFun hπ f u

/-- The coefficient of a pushed series off the image. -/
theorem coeff_pushDegree_of_notMem (f : MvPowerSeries τ R) {ν : σ →₀ ℕ} (hν : ∀ u, π u ≠ ν) :
    MvPowerSeries.coeff ν (pushDegree hπ f) = 0 :=
  coeff_pushFun_of_notMem f hν

/-- Pushing sends agreement on a set to agreement on every set with that preimage. -/
theorem SeriesAgree.pushDegree {D : Set (σ →₀ ℕ)} {f g : MvPowerSeries τ R}
    (H : SeriesAgree (π ⁻¹' D) f g) :
    SeriesAgree D (pushDegree hπ f) (Cluster.Positivity.pushDegree hπ g) := by
  intro ν hν
  by_cases h : ∃ u, π u = ν
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_pushDegree, coeff_pushDegree]
    exact H u hν
  · push Not at h
    rw [coeff_pushDegree_of_notMem hπ f h, coeff_pushDegree_of_notMem hπ g h]

/-- The multiples of a degree. -/
noncomputable def rayMap (v : σ →₀ ℕ) : (Unit →₀ ℕ) →+ (σ →₀ ℕ) where
  toFun u := u () • v
  map_zero' := by simp
  map_add' a b := by simp [add_smul]

/-- Distinct multiples of a non-zero degree differ. -/
theorem rayMap_injective {v : σ →₀ ℕ} (hv : v ≠ 0) : Function.Injective (rayMap v) := by
  intro a b h
  refine Finsupp.unique_ext ?_
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hv
  have h' := congrArg (fun w : σ →₀ ℕ => w i) h
  simp only [rayMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.smul_apply,
    smul_eq_mul] at h'
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (by simpa using hi)) h'

/-- A series in one variable read along the multiples of the degree `v`. -/
noncomputable def rayHom {v : σ →₀ ℕ} (hv : v ≠ 0) : PowerSeries R →+* MvPowerSeries σ R :=
  pushDegree (rayMap_injective hv)

/-- The coefficient at a multiple of the degree. -/
theorem coeff_rayHom {v : σ →₀ ℕ} (hv : v ≠ 0) (f : PowerSeries R) (j : ℕ) :
    MvPowerSeries.coeff (j • v) (rayHom hv f) = PowerSeries.coeff j f := by
  have h : rayMap v (Finsupp.single () j) = j • v := by simp [rayMap]
  rw [← h]
  exact coeff_pushDegree (rayMap_injective hv) f _

/-- No coefficient off the multiples of the degree. -/
theorem coeff_rayHom_of_forall_ne {v : σ →₀ ℕ} (hv : v ≠ 0) (f : PowerSeries R) {ν : σ →₀ ℕ}
    (hν : ∀ j : ℕ, ν ≠ j • v) : MvPowerSeries.coeff ν (rayHom hv f) = 0 :=
  coeff_pushDegree_of_notMem _ _ fun u h => hν (u ()) h.symm

/-- The constant term of a series along a degree. -/
theorem coeff_zero_rayHom {v : σ →₀ ℕ} (hv : v ≠ 0) (f : PowerSeries R) :
    MvPowerSeries.coeff 0 (rayHom hv f) = PowerSeries.constantCoeff f := by
  have h := coeff_rayHom hv f 0
  rwa [zero_smul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h

/-- Two series with constant term one and equal positive powers are equal. -/
theorem eq_of_pow_eq_pow [IsDomain R] [CharZero R] {u w : MvPowerSeries σ R}
    (hu : MvPowerSeries.constantCoeff u = 1) (hw : MvPowerSeries.constantCoeff w = 1) {L : ℕ}
    (hL : L ≠ 0) (h : u ^ L = w ^ L) : u = w := by
  have hs : (∑ i ∈ Finset.range L, u ^ i * w ^ (L - 1 - i)) ≠ 0 := fun h0 => by
    have h1 := congrArg MvPowerSeries.constantCoeff h0
    simp only [map_sum, map_mul, map_pow, hu, hw, one_pow, mul_one, Finset.sum_const,
      Finset.card_range, nsmul_one, map_zero, Nat.cast_eq_zero] at h1
    exact hL h1
  refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hs)
  rw [geom_sum₂_mul, h, sub_self]

/-- A binomial series with an integer exponent has integer coefficients. -/
theorem map_binomialSeries_int (k : ℤ) :
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.binomialSeries ℤ k) =
      PowerSeries.binomialSeries ℚ (k : ℚ) := by
  ext n
  simp only [PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
  exact Ring.map_choose (Int.castRingHom ℚ) k n

end Cluster.Positivity
