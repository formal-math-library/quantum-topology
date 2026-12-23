/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.LatticeScattering.Diagram

/-!
# Crossings in the coordinates of the exponents and of the walls

The crossing of a wall multiplies `x ^ g` by an integral power of its function, a series in a
monomial `ŷ ^ a`. On the scaled exponents it is the wall-crossing automorphism of the scaled wall,
and the product of the crossings of an arc is the path-ordered product of the scaled path.

## Main statements

* `Cluster.LatticeWall.crossing_eq_classicalCrossing`;
* `Cluster.crossingProduct_eq_classicalPathOrderedProduct`.
-/

open Matrix
open scoped ContDiff

noncomputable section

namespace Cluster

variable {ι : Type*} {ex : Finset ι} {k : Type*} [CommRing k]

/-- The coefficients of a series in `ŷ ^ a` at the multiples of `a`. -/
theorem coeff_subst_monomial_nsmul {a : ex →₀ ℕ} (ha : a ≠ 0) (F : PowerSeries k) (j : ℕ) :
    MvPowerSeries.coeff (j • a) (F.subst (MvPowerSeries.monomial a (1 : k))) =
      PowerSeries.coeff j F := by
  classical
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.monomial ha 1), finsum_eq_single _ j]
  · rw [MvPowerSeries.monomial_pow, one_pow, MvPowerSeries.coeff_monomial_same, smul_eq_mul,
      mul_one]
  · intro i hi
    rw [MvPowerSeries.monomial_pow, MvPowerSeries.coeff_monomial_ne, smul_zero]
    exact fun h => hi (nsmul_injective_of_ne_zero ha h).symm

/-- A series in `ŷ ^ a` has no other coefficients. -/
theorem coeff_subst_monomial_eq_zero {a : ex →₀ ℕ} (ha : a ≠ 0) (F : PowerSeries k) {ν : ex →₀ ℕ}
    (hν : ∀ j : ℕ, ν ≠ j • a) :
    MvPowerSeries.coeff ν (F.subst (MvPowerSeries.monomial a (1 : k))) = 0 := by
  classical
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.monomial ha 1)]
  refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
  rw [MvPowerSeries.monomial_pow, MvPowerSeries.coeff_monomial_ne (hν j), smul_zero]

namespace LatticeWall

variable [Fintype ι] {d : ex → ℕ+} (W : LatticeWall d k)

/-- A crossing series of the library at the parameter `1` is an integral power. -/
theorem crossingSeries_one_eq {s : ℤ} {σ : SignType} (hσ : σ ≠ 0) :
    crossingSeries 1 W.series s σ = (W.unit ^ (-(σ : ℤ) * s)).val := by
  have hw : wallFactor (1 : kˣ) W.series s = W.series ^ s.natAbs := by
    simp [wallFactor, PowerSeries.rescale_one]
  have hpow (j : ℕ) : (W.unit ^ (j : ℤ)).val = W.series ^ j := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  have hinv (j : ℕ) : PowerSeries.invOfUnit (W.series ^ j) 1 = (W.unit ^ (-(j : ℤ))).val := by
    refine left_inv_eq_right_inv (PowerSeries.invOfUnit_mul (W.series ^ j) 1
      (by rw [map_pow, W.series_constantCoeff, one_pow, Units.val_one])) ?_
    rw [← hpow, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  unfold crossingSeries
  split_ifs with h
  · rw [hw, hinv, h]
    congr 2
    rw [neg_mul, sign_mul_self, Int.natCast_natAbs]
  · rw [hw, ← hpow]
    congr 2
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · obtain rfl : σ = 1 := by
        rw [sign_neg hs] at h
        exact ((SignType.trichotomy σ).resolve_left h).resolve_left hσ
      rw [SignType.coe_one]
      omega
    · simp
    · obtain rfl : σ = -1 := by
        rw [sign_pos hs] at h
        exact (SignType.trichotomy σ).resolve_right fun h' => h'.elim hσ h
      rw [SignType.coe_neg_one]
      omega

variable [DecidableEq ι] {e : ι → ℕ+} {B : Matrix ι ex ℤ}

/-- The crossing of a wall is that of the scaled wall on the scaled exponents. -/
theorem crossing_eq_classicalCrossing (h : IsWallScaling d e B) {v : ι → ℝ}
    (hv : intPairing W.normal v ≠ 0) (g : ι → ℤ) :
    W.crossing v g = (latticeWallEquiv h W).classicalCrossing e
      (SignType.sign (intPairing (wallNormal W.exponent) (wallPoint e v)))
      (dualBasisPoint e g) := by
  obtain ⟨L, hL⟩ := h.exists_mul_eq
  have ha := ne_zero_of_gcd_eq_one W.exponent_primitive
  ext ν
  rw [← W.sign_intPairing_normal hL, crossing]
  change _ = ∑ j ∈ Finset.range (ν.degree + 1), if ν = j • W.exponent then
    PowerSeries.coeff j (crossingSeries 1 W.series
      (dualNormalPairing e W.exponent (dualBasisPoint e g)) _) else 0
  rw [W.dualNormalPairing_dualBasisPoint hL, W.crossingSeries_one_eq (sign_ne_zero.2 hv)]
  by_cases hν : ∃ j : ℕ, ν = j • W.exponent
  · obtain ⟨j, rfl⟩ := hν
    rw [coeff_subst_monomial_nsmul ha, Finset.sum_eq_single j, if_pos rfl]
    · exact fun i _ hij => if_neg fun h' => hij (nsmul_injective_of_ne_zero ha h').symm
    · refine fun h' => (h' (Finset.mem_range.2 ?_)).elim
      rw [map_nsmul, smul_eq_mul, Nat.lt_succ_iff]
      exact Nat.le_mul_of_pos_right j
        (Nat.pos_of_ne_zero fun h0 => ha ((Finsupp.degree_eq_zero_iff _).1 h0))
  · push Not at hν
    rw [coeff_subst_monomial_eq_zero ha _ hν]
    exact (Finset.sum_eq_zero fun j _ => if_neg (hν j)).symm

end LatticeWall

variable [Fintype ι] {d : ex → ℕ+} {e : ι → ℕ+} {B : Matrix ι ex ℤ}

/-- The exponent of a degree in the coordinates of the walls. -/
theorem wallExponent_scaledMatrix (e : ι → ℕ+) (B : Matrix ι ex ℤ) (ν : ex →₀ ℕ) :
    wallExponent (scaledMatrix e B) ν = dualBasisPoint e (wallExponent B ν) :=
  scaledMatrix_mulVec e B _

/-- Scaled exponents add. -/
theorem dualBasisPoint_add (e : ι → ℕ+) (g g' : ι → ℤ) :
    dualBasisPoint e (g + g') = dualBasisPoint e g + dualBasisPoint e g' :=
  map_add (dualBasisHom e) g g'

/-- Composites on scaled exponents. -/
theorem crossingComp_scaledMatrix [DecidableEq ι] (Θ₂ Θ₁ : (ι → ℤ) → MvPowerSeries ex k)
    (g : ι → ℤ) :
    crossingComp (scaledMatrix e B) Θ₂ Θ₁ (dualBasisPoint e g) =
      crossingComp B (fun g => Θ₂ (dualBasisPoint e g)) (fun g => Θ₁ (dualBasisPoint e g)) g := by
  ext ν
  simp only [coeff_crossingComp, wallExponent_scaledMatrix, dualBasisPoint_add]

/-- The product of the crossings of an arc is that of the scaled path on the scaled exponents. -/
theorem crossingProduct_eq_classicalPathOrderedProduct [DecidableEq ι] (h : IsWallScaling d e B)
    {γ : ℝ → ι → ℝ} (hγ : Differentiable ℝ γ) (l : List (ℝ × LatticeWall d k))
    (hl : ∀ x ∈ l, intPairing x.2.normal (deriv γ x.1) ≠ 0) (g : ι → ℤ) :
    LatticeWall.crossingProduct B (l.map fun x => (deriv γ x.1, x.2)) g =
      classicalPathOrderedProduct e (fun t => wallPoint e (γ t))
        (l.map fun x => (x.1, latticeWallEquiv h x.2)) (dualBasisPoint e g) := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.forall_mem_cons.1 hl
    simp only [List.map_cons, LatticeWall.crossingProduct, classicalPathOrderedProduct,
      crossingComp_scaledMatrix, deriv_wallPoint_comp e hγ, latticeWallEquiv_normal]
    congr 1
    · exact funext fun g => ih hl g
    · exact funext fun g => x.2.crossing_eq_classicalCrossing h hx g

end Cluster
