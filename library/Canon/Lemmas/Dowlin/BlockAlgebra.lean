/-
The algebra of the four cells around a lattice point of a weighted grid.
-/
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Block algebras

Sorting the rectangles of a weighted toroidal grid by the cells they contain among the four cells
`p, q, r, s` (NE, SW, NW, SE) around a lattice point splits the boundary into the maps of a
`BlockAlgebra`: the grid states through the point give `X`, the others `Y`, and the relations are
the coefficients of the square of the boundary, a polynomial in the four weights
(`BlockAlgebra.boundary_boundary`).

For the two pairs of weights of a crossing block there is a chain map `BlockAlgebra.crossingMap`
(`BlockAlgebra.crossingMap_comm`).

## Main declarations

* `BlockAlgebra`, `BlockAlgebra.boundary`.
* `BlockAlgebra.crossingMap` and `BlockAlgebra.crossingMap_comm`.
-/

/-- The maps into which the boundary of a weighted grid splits at a lattice point, with the
relations given by the coefficients of its square; `rN`, `rS`, `cW`, `cE` are the products of the
other weights in the two rows and the two columns of the point. -/
structure BlockAlgebra (R : Type*) [CommRing R] (X Y : Type*) [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] where
  /-- The weight of the other cells of the upper row. -/
  rN : R
  /-- The weight of the other cells of the lower row. -/
  rS : R
  /-- The weight of the other cells of the left column. -/
  cW : R
  /-- The weight of the other cells of the right column. -/
  cE : R
  /-- The potential of the remaining rows and columns. -/
  omega : R
  /-- No cell of the block, between states through the point. -/
  dX : X →ₗ[R] X
  /-- No cell of the block, between the other states. -/
  dY : Y →ₗ[R] Y
  /-- The cell `p` alone. -/
  psiP : X →ₗ[R] Y
  /-- The cell `q` alone. -/
  psiQ : X →ₗ[R] Y
  /-- The cell `r` alone. -/
  phiR : Y →ₗ[R] X
  /-- The cell `s` alone. -/
  phiS : Y →ₗ[R] X
  /-- The cells `p`, `r`. -/
  north : Y →ₗ[R] Y
  /-- The cells `q`, `s`. -/
  south : Y →ₗ[R] Y
  /-- The cells `q`, `r`. -/
  west : Y →ₗ[R] Y
  /-- The cells `p`, `s`. -/
  east : Y →ₗ[R] Y
  /-- All four cells. -/
  inner : Y →ₗ[R] Y
  dX_dX : ∀ x, dX (dX x) = omega • x
  dY_dY : ∀ y, dY (dY y) = omega • y
  dY_psiP : ∀ x, dY (psiP x) = -psiP (dX x)
  dY_psiQ : ∀ x, dY (psiQ x) = -psiQ (dX x)
  dX_phiR : ∀ y, dX (phiR y) = -phiR (dY y)
  dX_phiS : ∀ y, dX (phiS y) = -phiS (dY y)
  phiR_psiP : ∀ x, phiR (psiP x) = rN • x
  phiS_psiQ : ∀ x, phiS (psiQ x) = rS • x
  phiR_psiQ : ∀ x, phiR (psiQ x) = -(cW • x)
  phiS_psiP : ∀ x, phiS (psiP x) = -(cE • x)
  dY_north : ∀ y, dY (north y) = rN • y - psiP (phiR y) - north (dY y)
  dY_south : ∀ y, dY (south y) = rS • y - psiQ (phiS y) - south (dY y)
  dY_west : ∀ y, dY (west y) = -(cW • y) - psiQ (phiR y) - west (dY y)
  dY_east : ∀ y, dY (east y) = -(cE • y) - psiP (phiS y) - east (dY y)
  dY_inner : ∀ y, dY (inner y) =
    -north (south y) - south (north y) - west (east y) - east (west y) - inner (dY y)
  north_psiP : ∀ x, north (psiP x) = 0
  south_psiQ : ∀ x, south (psiQ x) = 0
  west_psiQ : ∀ x, west (psiQ x) = 0
  east_psiP : ∀ x, east (psiP x) = 0
  north_psiQ : ∀ x, north (psiQ x) = -west (psiP x)
  east_psiQ : ∀ x, east (psiQ x) = -south (psiP x)
  inner_psiP : ∀ x, inner (psiP x) = 0
  inner_psiQ : ∀ x, inner (psiQ x) = 0
  phiR_north : ∀ y, phiR (north y) = 0
  phiS_south : ∀ y, phiS (south y) = 0
  phiR_west : ∀ y, phiR (west y) = 0
  phiS_east : ∀ y, phiS (east y) = 0
  phiR_east : ∀ y, phiR (east y) = -phiS (north y)
  phiR_south : ∀ y, phiR (south y) = -phiS (west y)
  phiR_inner : ∀ y, phiR (inner y) = 0
  phiS_inner : ∀ y, phiS (inner y) = 0
  north_north : ∀ y, north (north y) = 0
  south_south : ∀ y, south (south y) = 0
  west_west : ∀ y, west (west y) = 0
  east_east : ∀ y, east (east y) = 0
  inner_inner : ∀ y, inner (inner y) = 0
  west_north : ∀ y, west (north y) = -north (west y)
  east_north : ∀ y, east (north y) = -north (east y)
  west_south : ∀ y, west (south y) = -south (west y)
  east_south : ∀ y, east (south y) = -south (east y)
  north_inner : ∀ y, north (inner y) = -inner (north y)
  south_inner : ∀ y, south (inner y) = -inner (south y)
  west_inner : ∀ y, west (inner y) = -inner (west y)
  east_inner : ∀ y, east (inner y) = -inner (east y)

namespace BlockAlgebra

variable {R : Type*} [CommRing R] {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] (B : BlockAlgebra R X Y)

/-- The boundary for the weights `p`, `q`, `r`, `s` of the four cells of the block. -/
def boundary (p q r s : R) : (X × Y) →ₗ[R] X × Y :=
  LinearMap.prod
    (LinearMap.coprod B.dX (r • B.phiR + s • B.phiS))
    (LinearMap.coprod (p • B.psiP + q • B.psiQ)
      (B.dY + (p * r) • B.north + (q * s) • B.south + (q * r) • B.west + (p * s) • B.east +
        (p * q * r * s) • B.inner))

/-- The value of `boundary`. -/
theorem boundary_apply (p q r s : R) (x : X) (y : Y) : B.boundary p q r s (x, y) =
    (B.dX x + (r • B.phiR y + s • B.phiS y),
      p • B.psiP x + q • B.psiQ x +
        (B.dY y + (p * r) • B.north y + (q * s) • B.south y + (q * r) • B.west y +
          (p * s) • B.east y + (p * q * r * s) • B.inner y)) := rfl

/-- **The square of the boundary**, as a polynomial in the four weights. -/
theorem boundary_boundary (p q r s : R) (v : X × Y) :
    B.boundary p q r s (B.boundary p q r s v) =
      (B.omega + p * r * B.rN + q * s * B.rS - q * r * B.cW - p * s * B.cE) • v := by
  obtain ⟨x, y⟩ := v
  simp only [boundary_apply, Prod.smul_mk, Prod.mk.injEq, map_add, map_smul, B.dX_dX, B.dY_dY, B.dY_psiP, B.dY_psiQ, B.dX_phiR, B.dX_phiS, B.phiR_psiP,
    B.phiS_psiQ, B.phiR_psiQ, B.phiS_psiP, B.dY_north, B.dY_south, B.dY_west, B.dY_east,
    B.dY_inner, B.north_psiP, B.south_psiQ, B.west_psiQ, B.east_psiP, B.north_psiQ, B.east_psiQ,
    B.inner_psiP, B.inner_psiQ, B.phiR_north, B.phiS_south, B.phiR_west, B.phiS_east, B.phiR_east,
    B.phiR_south, B.phiR_inner, B.phiS_inner, B.north_north, B.south_south, B.west_west,
    B.east_east, B.inner_inner, B.west_north, B.east_north, B.west_south, B.east_south,
    B.north_inner, B.south_inner, B.west_inner, B.east_inner]
  constructor <;> module

/-- A consequence of the relations: `phiS ∘ north ∘ east` vanishes. -/
theorem phiS_north_east (y : Y) : B.phiS (B.north (B.east y)) = 0 := by
  rw [show B.north (B.east y) = -B.east (B.north y) by rw [B.east_north, neg_neg], map_neg,
    B.phiS_east, neg_zero]

/-- A consequence of the relations for `phiS ∘ west ∘ east`. -/
theorem phiS_west_east (y : Y) : B.phiS (B.west (B.east y)) = -B.phiS (B.north (B.south y)) := by
  rw [show B.phiS (B.west (B.east y)) = -B.phiR (B.south (B.east y)) by
      rw [B.phiR_south, neg_neg],
    show B.south (B.east y) = -B.east (B.south y) by rw [B.east_south, neg_neg], map_neg,
    B.phiR_east, neg_neg]

/-- A consequence of the relations: `north ∘ west ∘ psiP` vanishes. -/
theorem north_west_psiP (x : X) : B.north (B.west (B.psiP x)) = 0 := by
  rw [show B.west (B.psiP x) = -B.north (B.psiQ x) by rw [B.north_psiQ, neg_neg], map_neg,
    B.north_north, neg_zero]

/-- A consequence of the relations for `east ∘ west ∘ psiP`. -/
theorem east_west_psiP (x : X) :
    B.east (B.west (B.psiP x)) = -B.north (B.south (B.psiP x)) := by
  rw [show B.west (B.psiP x) = -B.north (B.psiQ x) by rw [B.north_psiQ, neg_neg], map_neg,
    B.east_north, neg_neg, B.east_psiQ, map_neg]

/-- A consequence of the relations: `inner ∘ west ∘ psiP` vanishes. -/
theorem inner_west_psiP (x : X) : B.inner (B.west (B.psiP x)) = 0 := by
  rw [show B.inner (B.west (B.psiP x)) = -B.west (B.inner (B.psiP x)) by
      rw [B.west_inner, neg_neg], B.inner_psiP, map_zero, neg_zero]

/-- A consequence of the relations: `inner ∘ south ∘ psiP` vanishes. -/
theorem inner_south_psiP (x : X) : B.inner (B.south (B.psiP x)) = 0 := by
  rw [show B.inner (B.south (B.psiP x)) = -B.south (B.inner (B.psiP x)) by
      rw [B.south_inner, neg_neg], B.inner_psiP, map_zero, neg_zero]

/-- The weight `rN + rS + cW + cE` of a crossing block, on the states through the point. -/
def total : R := B.rN + B.rS + B.cW + B.cE

/-- The part of the crossing map between the states off the point that exceeds the identity. -/
def bend : Y →ₗ[R] Y :=
  B.west ∘ₗ B.north - B.west ∘ₗ B.south + B.west ∘ₗ B.east - B.east ∘ₗ B.north +
      B.east ∘ₗ B.south + B.east ∘ₗ B.west +
    (B.rN - B.rS) • (B.inner ∘ₗ B.west - B.inner ∘ₗ B.east)

/-- The part of the crossing map from the states off the point to those through it. -/
def bendOut : Y →ₗ[R] X := B.phiS ∘ₗ B.west - B.phiS ∘ₗ B.north

/-- The part of the crossing map from the states through the point to the others. -/
def bendIn : X →ₗ[R] Y := B.west ∘ₗ B.psiP + B.east ∘ₗ B.psiQ

/-- The chain map of a crossing block. -/
def crossingMap : (X × Y) →ₗ[R] X × Y :=
  LinearMap.prod (LinearMap.coprod (B.total • LinearMap.id) B.bendOut)
    (LinearMap.coprod B.bendIn (LinearMap.id + B.bend))

/-- The value of `crossingMap`. -/
theorem crossingMap_apply (x : X) (y : Y) : B.crossingMap (x, y) =
    (B.total • x + (B.phiS (B.west y) - B.phiS (B.north y)),
      B.west (B.psiP x) + B.east (B.psiQ x) + (y + B.bend y)) := rfl

/-- The value of `bend`. -/
theorem bend_apply (y : Y) : B.bend y =
    B.west (B.north y) - B.west (B.south y) + B.west (B.east y) - B.east (B.north y) +
      B.east (B.south y) + B.east (B.west y) +
      (B.rN - B.rS) • (B.inner (B.west y) - B.inner (B.east y)) := rfl

/-- The boundary at the first pair of weights of a crossing block. -/
def boundaryA : (X × Y) →ₗ[R] X × Y := B.boundary (B.rN + B.cE) (B.rS + B.cW) 1 1

/-- The boundary at the second pair of weights of a crossing block. -/
def boundaryB : (X × Y) →ₗ[R] X × Y := B.boundary 1 1 (B.rN + B.cW) (B.rS + B.cE)

/-- **The crossing map is a chain map.** -/
theorem crossingMap_comm (v : X × Y) :
    B.boundaryB (B.crossingMap v) = B.crossingMap (B.boundaryA v) := by
  obtain ⟨x, y⟩ := v
  simp only [boundaryA, boundaryB, boundary_apply, crossingMap_apply, bend_apply, total,
    Prod.mk.injEq, map_add, map_smul, map_neg, map_sub, map_zero, smul_add, smul_sub, smul_neg,
    smul_zero, one_smul, B.dY_psiP, B.dX_phiS, B.phiR_psiP,
    B.phiS_psiQ, B.phiS_psiP, B.dY_north, B.dY_south, B.dY_west, B.dY_east,
    B.dY_inner, B.north_psiP, B.south_psiQ, B.west_psiQ, B.east_psiP, B.north_psiQ, B.east_psiQ,
    B.inner_psiP, B.inner_psiQ, B.phiR_north, B.phiS_south, B.phiR_west, B.phiS_east, B.phiR_east,
    B.phiR_south, B.phiR_inner, B.phiS_inner, B.north_north, B.south_south, B.west_west,
    B.east_east, B.inner_inner, B.west_north, B.east_north, B.west_south, B.east_south,
    B.north_inner, B.south_inner, B.west_inner, B.east_inner, B.phiS_north_east,
    B.phiS_west_east, B.north_west_psiP, B.east_west_psiP, B.inner_west_psiP,
    B.inner_south_psiP]
  constructor <;> module

end BlockAlgebra
