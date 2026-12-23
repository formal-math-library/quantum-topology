/-
Maps of skeins that specialise the framing variable.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Coefficients
import Canon.Lemmas.BareCurves.PlaneCircle

/-!
# Skeins of the solid torus for special framing variables

A ring homomorphism `σ` from the coefficients of the count to the series in `z`, together with an
additive map `ρ` of the skeins of the solid torus over it.

## Main results

* `BareCurves.ringMap_smul`, `BareCurves.ringMap_mul`: the map `ρ` is linear over `σ` and
  multiplicative.
* `BareCurves.map_rootVar_zpow`: the powers of `q ^ (1/2)`.
-/

open LowDimensionalTopology.OoguriVafa
open Homfly hiding thickening
open SkeinCount
open scoped LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

variable {a : ℚ⸨X⸩ˣ} {σ : Scalars →+* ℚ⸨X⸩}

private theorem mul_smul_smul_mk {R : Type*} [CommRing R] (x v : Rˣ) (z r r' : R)
    (D D' : ClosedLink Annulus.region) :
    Annulus.mul x v z (r • ClosedSkein.mk x v z D) (r' • ClosedSkein.mk x v z D') =
      (r * r') • ClosedSkein.mk x v z (Annulus.stack D D') := by
  rw [map_smul, map_smul, LinearMap.smul_apply, Annulus.mul_mk, smul_smul, mul_comm]

section Skein

variable {ρ : CountSkein Annulus.region →+ RingSkein a}
  (hρ : ∀ c D, ρ (c • linkClass D) = σ c • ClosedSkein.mk 1 a⁻¹ _ D)
include hρ

theorem ringMap_linkClass (D : ClosedLink Annulus.region) :
    ρ (linkClass D) = ClosedSkein.mk 1 a⁻¹ _ D := by
  simpa using hρ 1 D

/-- The map of the skeins is linear over that of the coefficients. -/
theorem ringMap_smul (c : Scalars) (x : CountSkein Annulus.region) :
    ρ (c • x) = σ c • ρ x := by
  induction x using ClosedSkein.induction_mk with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | smul r D =>
    have h := hρ r D
    rw [smul_smul]
    refine (hρ (c * r) D).trans ?_
    rw [map_mul, mul_smul, ← h]

/-- The map of the skeins is multiplicative. -/
theorem ringMap_mul (x y : CountSkein Annulus.region) :
    ρ (Annulus.mul 1 framingVar⁻¹ _ x y) = Annulus.mul 1 a⁻¹ _ (ρ x) (ρ y) := by
  induction x using ClosedSkein.induction_mk with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | smul r D =>
    induction y using ClosedSkein.induction_mk with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | smul r' D' =>
      have h1 (r : Scalars) (D : ClosedLink Annulus.region) :
          ρ (r • ClosedSkein.mk 1 framingVar⁻¹ _ D) = σ r • ClosedSkein.mk 1 a⁻¹ _ D := hρ r D
      rw [mul_smul_smul_mk, h1, h1, h1, mul_smul_smul_mk, map_mul]

end Skein

/-- The powers of `q ^ (1/2)` are those of `s`. -/
theorem map_rootVar_zpow
    (hσ : ∀ x : ℚ⟦X⟧, σ (HahnSeries.ofPowerSeries ℤ _ (x.map LaurentPolynomial.C)) = x) (k : ℤ) :
    σ ((rootVar ^ k : Scalarsˣ) : Scalars) = ((halfPower ℚ ^ k : ℚ⸨X⸩ˣ) : ℚ⸨X⸩) := by
  let P := (LaurentPolynomial ℚ)⟦X⟧
  let f : ℚ⟦X⟧ →+* P := PowerSeries.map LaurentPolynomial.C
  let s : Pˣ := Units.map (f : ℚ⟦X⟧ →* P) (halfPowerSeries ℚ)
  let t : Pˣ := halfPowerSeries (LaurentPolynomial ℚ)
  have hs : (s : P) - ((s⁻¹ : Pˣ) : P) = PowerSeries.X := by
    have h := congrArg f (halfPowerSeries_sub_inv ℚ)
    rw [map_sub, PowerSeries.map_X] at h
    exact h
  have ht : (t : P) - ((t⁻¹ : Pˣ) : P) = PowerSeries.X := halfPowerSeries_sub_inv _
  have hst : s = t := by
    have h1 : ((s : P) - t) * ((s : P) + ((t⁻¹ : Pˣ) : P)) = 0 := by
      linear_combination (s : P) * hs - (s : P) * ht + s.mul_inv - t.mul_inv
    refine Units.ext (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right fun h => ?_))
    have h2 : PowerSeries.coeff 0 (t : P) = 1 := by
      simpa using (coeff_halfPowerSeries_pow (LaurentPolynomial ℚ) 1).1
    have h3 : PowerSeries.coeff 0 (s : P) = 1 := by
      have h4 : PowerSeries.coeff 0 (halfPowerSeries ℚ : ℚ⟦X⟧) = 1 := by
        simpa using (coeff_halfPowerSeries_pow ℚ 1).1
      exact (PowerSeries.coeff_map _ 0 _).trans
        ((congrArg LaurentPolynomial.C h4).trans (map_one _))
    have h4 := congrArg PowerSeries.constantCoeff t.mul_inv
    have h5 := congrArg PowerSeries.constantCoeff h
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h2 h3
    rw [map_mul, h2, one_mul, map_one] at h4
    rw [map_add, h3, h4, map_zero] at h5
    have := algebraRat.charZero (LaurentPolynomial ℚ)
    norm_num at h5
  have h1 : σ ((rootVar : Scalarsˣ) : Scalars) = halfPower ℚ :=
    (congrArg (fun u : Pˣ => σ (HahnSeries.ofPowerSeries ℤ _ u)) hst).symm.trans
      (hσ (halfPowerSeries ℚ))
  have h2 : Units.map (σ : Scalars →* ℚ⸨X⸩) rootVar = halfPower ℚ := Units.ext h1
  rw [← h2, ← map_zpow]
  rfl

end BareCurves
