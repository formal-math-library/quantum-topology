/-
The interpolated map of a crossing block and its cone.
-/
import Canon.Lemmas.Dowlin.CrossingCone

/-!
# The interpolated map of a crossing block

Write the two pairs of weights of a crossing block as `μ ± e`, with `μ` half of
`BlockAlgebra.total`.  The boundaries are then affine up to a quadratic term in `e`, with
divided differences `BlockAlgebra.slopeA`, `BlockAlgebra.slopeB`, and the interpolated map is
`g + κ (slopeB ∘ g ∘ slopeA)`, where `g` is `μ` on the states through the point and one on the
others and `κ` is a half (`Dowlin.interpolation`).  It differs from `BlockAlgebra.crossingMap` by
a homotopy with `κ • inner`, so its cone is homotopy equivalent to the reduced cone as well
(`BlockAlgebra.IsShort.interpolatedConeEquivalence`).
-/

namespace BlockAlgebra

variable {R : Type*} [CommRing R] {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] (B : BlockAlgebra R X Y)

/-- The divided difference of `boundary (μ + e) (μ - e) 1 1` at `e`. -/
def slopeA (e : R) : (X × Y) →ₗ[R] X × Y :=
  LinearMap.prod 0
    (LinearMap.coprod (B.psiP - B.psiQ) (B.north - B.south - B.west + B.east - e • B.inner))

/-- The divided difference of `boundary 1 1 (μ + e) (μ - e)` at `e`. -/
def slopeB (e : R) : (X × Y) →ₗ[R] X × Y :=
  LinearMap.prod (LinearMap.coprod 0 (B.phiR - B.phiS))
    (LinearMap.coprod 0 (B.north - B.south + B.west - B.east - e • B.inner))

/-- `boundary (μ + e) (μ - e) 1 1` is its value at zero plus `e` times `slopeA`. -/
theorem boundary_eq_add_slopeA (μ e : R) (v : X × Y) :
    B.boundary (μ + e) (μ - e) 1 1 v = B.boundary μ μ 1 1 v + e • B.slopeA e v := by
  obtain ⟨x, y⟩ := v
  simp only [boundary_apply, slopeA, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.zero_apply, LinearMap.coprod_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_zero, add_zero]
  constructor
  · trivial
  · module

/-- `boundary 1 1 (μ + e) (μ - e)` is its value at zero plus `e` times `slopeB`. -/
theorem boundary_eq_add_slopeB (μ e : R) (v : X × Y) :
    B.boundary 1 1 (μ + e) (μ - e) v = B.boundary 1 1 μ μ v + e • B.slopeB e v := by
  obtain ⟨x, y⟩ := v
  simp only [boundary_apply, slopeB, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.zero_apply, LinearMap.coprod_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, zero_add]
  constructor <;> module

/-- The coefficient of `e` in the square of `boundary (μ + e) (μ - e) 1 1`. -/
def squareSlopeA : R := B.rN - B.cE - B.rS + B.cW

/-- The coefficient of `e` in the square of `boundary 1 1 (μ + e) (μ - e)`. -/
def squareSlopeB : R := B.rN - B.cW - B.rS + B.cE

/-- The intertwiner `g` at the value zero: `μ` on the states through the point, one on the
others. -/
def blockGauge (μ : R) : (X × Y) →ₗ[R] X × Y :=
  LinearMap.prod (μ • LinearMap.fst R X Y) (LinearMap.snd R X Y)

/-- The interpolated map of a crossing block. -/
def interpolatedMap (κ : R) : (X × Y) →ₗ[R] X × Y :=
  blockGauge (κ * B.total) +
    κ • (B.slopeB (κ * B.squareSlopeA) ∘ₗ blockGauge (κ * B.total) ∘ₗ
      B.slopeA (κ * B.squareSlopeB))

/-- `inner` on the states off the point. -/
def innerOff : (X × Y) →ₗ[R] X × Y := LinearMap.prod 0 (B.inner ∘ₗ LinearMap.snd R X Y)

/-- **The interpolated map is the crossing map up to the homotopy `κ • innerOff`.** -/
theorem interpolatedMap_apply {κ : R} (hκ : 2 * κ = 1) (v : X × Y) :
    B.interpolatedMap κ v = B.crossingMap v +
      κ • (B.boundaryB (B.innerOff v) + B.innerOff (B.boundaryA v)) := by
  obtain ⟨x, y⟩ := v
  simp only [interpolatedMap, innerOff, blockGauge, slopeA, slopeB, squareSlopeA, squareSlopeB,
    boundaryA, boundaryB, boundary_apply, crossingMap_apply, bend_apply, total,
    LinearMap.prod_apply, Function.prod_apply, LinearMap.coprod_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq,
    map_add, map_sub, map_smul, map_zero, smul_zero, add_zero, zero_add,
    B.phiR_psiP, B.phiS_psiQ, B.phiR_psiQ, B.phiS_psiP, B.dY_inner, B.north_psiP, B.south_psiQ,
    B.west_psiQ, B.east_psiP, B.north_psiQ, B.east_psiQ, B.inner_psiP, B.inner_psiQ, B.phiR_north,
    B.phiS_south, B.phiR_west, B.phiS_east, B.phiR_east, B.phiR_south, B.phiR_inner, B.phiS_inner,
    B.north_north, B.south_south, B.west_west, B.east_east, B.inner_inner, B.west_north,
    B.east_north, B.west_south, B.east_south, B.north_inner, B.south_inner, B.west_inner,
    B.east_inner]
  constructor <;> match_scalars <;> grind

/-- The cone of the interpolated map. -/
def interpolatedCone (κ : R) : ((X × Y) × (X × Y)) →ₗ[R] (X × Y) × (X × Y) :=
  LinearMap.prod (-(B.boundaryA ∘ₗ LinearMap.fst R _ _))
    (B.interpolatedMap κ ∘ₗ LinearMap.fst R _ _ + B.boundaryB ∘ₗ LinearMap.snd R _ _)

/-- Adding `t • innerOff` of the first slot to the second. -/
def coneShear (t : R) : ((X × Y) × (X × Y)) →ₗ[R] (X × Y) × (X × Y) :=
  LinearMap.prod (LinearMap.fst R _ _)
    (LinearMap.snd R _ _ + t • (B.innerOff ∘ₗ LinearMap.fst R _ _))

/-- The shears by opposite amounts are inverse. -/
theorem coneShear_coneShear_neg (t : R) (v : (X × Y) × (X × Y)) :
    B.coneShear t (B.coneShear (-t) v) = v := by
  obtain ⟨u, w⟩ := v
  simp only [coneShear, LinearMap.prod_apply, Function.prod_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    Prod.mk.injEq, true_and]
  module

/-- The shear carries the cone of the interpolated map to that of the crossing map. -/
theorem coneShear_interpolatedCone {κ : R} (hκ : 2 * κ = 1) (v : (X × Y) × (X × Y)) :
    B.coneShear (-κ) (B.crossingCone v) = B.interpolatedCone κ (B.coneShear (-κ) v) := by
  obtain ⟨u, w⟩ := v
  simp only [coneShear, crossingCone, interpolatedCone, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, Prod.mk.injEq, true_and, map_add, map_smul, map_neg,
    B.interpolatedMap_apply hκ]
  module

/-- The shear carries the cone of the crossing map to that of the interpolated map. -/
theorem coneShear_crossingCone {κ : R} (hκ : 2 * κ = 1) (v : (X × Y) × (X × Y)) :
    B.crossingCone (B.coneShear κ v) = B.coneShear κ (B.interpolatedCone κ v) := by
  have h := congrArg (B.coneShear κ) (B.coneShear_interpolatedCone hκ (B.coneShear κ v))
  rw [coneShear_coneShear_neg] at h
  rw [h, show B.coneShear (-κ) (B.coneShear κ v) = v by
    simpa using B.coneShear_coneShear_neg (-κ) v]

variable {B} {N : ℕ}

/-- **The cone of the interpolated map is homotopy equivalent to the reduced cone.** -/
def IsShort.interpolatedConeEquivalence (hB : B.IsShort N) {κ : R} (hκ : 2 * κ = 1) :
    LinearMap.HomotopyEquivalence B.smoothing (B.interpolatedCone κ) where
  toMap := B.coneShear (-κ) ∘ₗ B.coneIncl N
  invMap := B.coneProj N ∘ₗ B.coneShear κ
  homotopy := 0
  homotopy' := -(B.coneShear (-κ) ∘ₗ B.coneHomotopy N ∘ₗ B.coneShear κ)
  toMap_comm v := by
    simp only [LinearMap.comp_apply, ← coneShear_interpolatedCone B hκ, hB.crossingCone_coneIncl]
  invMap_comm v := by
    simp only [LinearMap.comp_apply, hB.smoothing_coneProj, coneShear_crossingCone B hκ]
  invMap_toMap v := by simp [coneShear_coneShear_neg, coneProj_coneIncl]
  toMap_invMap v := by
    have h := congrArg (B.coneShear (-κ)) (hB.coneIncl_coneProj (B.coneShear κ v))
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, map_sub, map_add,
      ← coneShear_interpolatedCone B hκ, ← coneShear_crossingCone B hκ] at h ⊢
    rw [show B.coneShear (-κ) (B.coneShear κ v) = v by
      simpa using B.coneShear_coneShear_neg (-κ) v] at h
    linear_combination (norm := module) -h

end BlockAlgebra
