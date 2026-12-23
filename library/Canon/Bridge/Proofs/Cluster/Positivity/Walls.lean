/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Cluster.Positivity.Transport
import Canon.Lemmas.Cluster.Positivity.Walls

/-!
# Positivity of the classical wall functions

At `T = 1` the wall functions of a quantum diagram of a compatible pair form a consistent family.
Far along `p*(n)` they are `1 + X` for a unit vector `n` and `1` otherwise. So all exponents in
them of the binomials `1 + X ^ (i + 1)` are non-negative integers, and their coefficients are
non-negative.

## Main statements

* `Cluster.IsScalarCompatible.evalOne_coeff_wallProductAt_nonneg`.
-/

noncomputable section

namespace Cluster

open Matrix Finset
open scoped LaurentPolynomial
open Positivity (binomialPower binomialPower_zero binomialPower_zero_one)
open Canon.QuantumSeed (qUnit existsUnique_isScatteringSeries)

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} [DecidableEq ι]
  {Λ : Matrix ι ι ℤ} {d : ℤ}

namespace IsScalarCompatible

/-- The wall functions of a quantum diagram of the seed are non-negative at `T = 1`. -/
theorem evalOne_coeff_wallProductAt_nonneg (h : IsScalarCompatible B Λ d) {q : ℤ[T;T⁻¹]ˣ}
    (hq : Units.map laurentHom.toMonoidHom q = qUnit ^ d) {𝔇 : ScatteringDiagram B ℤ[T;T⁻¹]}
    (h𝔇 : 𝔇.IsQuantumClusterDiagram q) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ}
    (hy : IsGenericOn (wallNormal n) y) {N j : ℕ} (hj : j * n.degree ≤ N) :
    0 ≤ evalOne (PowerSeries.coeff j (𝔇.wallProductAt N y)) := by
  classical
  obtain ⟨g, hg, -⟩ := existsUnique_isScatteringSeries B Λ h.2.1
  set ψ : ℤ[T;T⁻¹] →+* ℚ := (Int.castRingHom ℚ).comp evalOne with hψ
  set v := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ d with hv
  have hqv : q = v := by
    refine Units.map_injective (f := laurentHom.toMonoidHom) laurentHom_injective (hq.trans ?_)
    rw [hv, map_zpow]
    refine congrArg (· ^ d) (Units.ext ?_)
    show _ = laurentHom (LaurentPolynomial.T 1)
    rw [laurentHom, LaurentPolynomial.eval₂_T, zpow_one]
  have hψq : Units.map ψ.toMonoidHom q = 1 := by
    rw [hqv, hv, map_zpow, show Units.map ψ.toMonoidHom
      (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit = 1 from Units.ext ?_, one_zpow]
    show ((evalOne (LaurentPolynomial.T 1) : ℤ) : ℚ) = 1
    rw [evalOne, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, Int.cast_one]
  have hF := hψq ▸ (𝔇.isConsistentFamily_wallFunctionAt h.skew h𝔇.1).map ψ
  set F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries ℚ := fun n y =>
    PowerSeries.map ψ (𝔇.wallFunctionAt n y)
  have hone : ∀ n : ex →₀ ℕ, IsGoodExponent (⊤ : AddSubgroup (ι → ℤ)) n 1 := fun n =>
    ⟨zero_le_one, fun m _ => ⟨wallHeight n m, one_mul _⟩⟩
  have hgood : ∀ k, IsGoodExponent ⊤ n (Positivity.eulerExponent (F n y) k) := by
    refine hF.isGoodExponent_eulerExponent h.skew (fun _ => AddSubgroup.mem_top _)
      (fun n y hn hy k => ?_) hn hy
    have key : ∀ (T : ℝ), IsGenericOn (wallNormal n) (y + T • exponentPoint B n) → ∀ (r : ℚ),
        IsGoodExponent ⊤ n r → ∀ c : ℕ → ℤ, (∀ i, (c i : ℚ) = PowerSeries.coeff i (binomialPower 0 r)) →
        (∀ i ≤ k + 1, PowerSeries.coeff i (scatterSeries B Λ d g n (y + T • exponentPoint B n)) =
          (c i : RatFunc ℚ)) →
        IsGoodExponent ⊤ n (Positivity.eulerExponent (F n (y + T • exponentPoint B n)) k) := by
      intro T hgen r hr c hc hser
      refine isGoodExponent_of_coeff_eq hr fun i hi => ?_
      have he : PowerSeries.coeff i (𝔇.wallFunctionAt n (y + T • exponentPoint B n)) =
          (c i : ℤ[T;T⁻¹]) := by
        refine laurentHom_injective ?_
        rw [map_intCast, 𝔇.coeff_wallFunctionAt hn hgen le_rfl,
          h.map_coeff_wallProductAt hg hq h𝔇 hn hgen le_rfl, hser i hi]
      simp only [F, PowerSeries.coeff_map, he, map_intCast, hc]
    by_cases hunit : ∃ i : ex, n = Finsupp.single i 1
    · obtain ⟨l, rfl⟩ := hunit
      refine ⟨0, fun T _ hgen => key T hgen 1 (hone _)
        (fun i => PowerSeries.coeff i (1 + PowerSeries.X)) (fun i => ?_) fun i _ => ?_⟩
      · rw [binomialPower_zero_one]
        change Int.castRingHom ℚ _ = _
        rw [← PowerSeries.coeff_map, map_add, map_one, PowerSeries.map_X]
      · rw [h.scatterSeries_single hg l hgen.1]
        change _ = Int.castRingHom (RatFunc ℚ) _
        rw [← PowerSeries.coeff_map, map_add (PowerSeries.map _), map_one (PowerSeries.map _),
          PowerSeries.map_X]
    · push Not at hunit
      have hfar : ∀ i ∈ Finset.range (k + 1), ∀ᶠ T : ℝ in Filter.atTop,
          IsGenericOn (wallNormal n) (y + T • exponentPoint B n) →
            PowerSeries.coeff (i + 1)
              (scatterSeries B Λ d g n (y + T • exponentPoint B n)) = 0 := by
        intro i _
        obtain ⟨T₀, hT₀⟩ := h.exists_coeff_scatterSeries_eq_zero hg hn hunit hy.1
          (Nat.succ_ne_zero i)
        exact Filter.eventually_atTop.2 ⟨T₀, hT₀⟩
      obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 ((Finset.eventually_all _).2 hfar)
      refine ⟨T₀, fun T hT hgen => key T hgen 0 (isGoodExponent_zero ⊤ n)
        (fun i => PowerSeries.coeff i (1 : PowerSeries ℤ)) (fun i => ?_) fun i hi => ?_⟩
      · rw [binomialPower_zero, PowerSeries.coeff_one, PowerSeries.coeff_one]
        split_ifs <;> simp
      · rcases i with - | i
        · simp [constantCoeff_scatterSeries hg.1]
        · rw [hT₀ T hT i (Finset.mem_range.2 (by omega)) hgen, PowerSeries.coeff_one,
            if_neg (Nat.succ_ne_zero i), Int.cast_zero]
  obtain ⟨m, hm⟩ := exists_wallHeight_eq_one hn
  obtain ⟨a, ha⟩ := exists_nat_coeff_pow (hF.1 n y) (j := j) (fun i _ => hgood i)
    (AddSubgroup.mem_top m)
  rw [hm, Int.natAbs_one, pow_one] at ha
  simp only [F, PowerSeries.coeff_map, hψ, RingHom.comp_apply, eq_intCast,
    𝔇.coeff_wallFunctionAt hn hy hj] at ha
  have h0 : (0 : ℚ) ≤ ((evalOne (PowerSeries.coeff j (𝔇.wallProductAt N y)) : ℤ) : ℚ) :=
    ha ▸ Nat.cast_nonneg a
  exact_mod_cast h0

end IsScalarCompatible

end Cluster
