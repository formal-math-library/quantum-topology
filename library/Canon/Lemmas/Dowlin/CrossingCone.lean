/-
The cone of the crossing map of a block algebra, reduced to the states through the point.
-/
import Canon.Lemmas.Dowlin.BlockAlgebra
import Canon.Lemmas.Dowlin.PairFactorisation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.GeomSum

/-!
# The cone of a crossing map

Gaussian elimination of the states off the lattice point in the cone of
`BlockAlgebra.crossingMap` leaves two copies of the states through it, with the matrix
factorisation `BlockAlgebra.smoothing`: the boundary `dX - 2 J` of the grid with the two lines
through the point deleted, `J = phiR ∘ east ∘ psiQ`, tensored with the pair `total`, `defect`.
All maps are polynomials in the maps of the block algebra.

The elimination uses three facts that hold for the block algebras of grids and do not follow
from the relations (`BlockAlgebra.IsShort`).

## Main declarations

* `BlockAlgebra.crossingCone`, `BlockAlgebra.smoothing`, `BlockAlgebra.coneIncl`,
  `BlockAlgebra.coneProj`, `BlockAlgebra.coneHomotopy`.
-/

open Finset (sum_add_distrib)

namespace BlockAlgebra

variable {R : Type*} [CommRing R] {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] (B : BlockAlgebra R X Y)

/-- The anticommutator of `west` and `east`. -/
def swirl : Module.End R Y := B.west ∘ₗ B.east + B.east ∘ₗ B.west

/-- The value of `swirl`. -/
theorem swirl_apply (y : Y) : B.swirl y = B.west (B.east y) + B.east (B.west y) := rfl

/-- The composite `phiR ∘ east ∘ psiQ`: the rectangles with the point inside. -/
def centre : X →ₗ[R] X := B.phiR ∘ₗ B.east ∘ₗ B.psiQ

/-- The facts about long composites used by the eliminations at a point: `bend`, `swirl` and
`north ∘ south` are nilpotent and `phiR ∘ swirl ^ k ∘ east ∘ psiQ` vanishes for positive `k`. -/
structure IsShort (N : ℕ) : Prop where
  bend_pow : (B.bend : Module.End R Y) ^ N = 0
  swirl_pow : B.swirl ^ N = 0
  turn_pow : (B.north ∘ₗ B.south : Module.End R Y) ^ N = 0
  phiR_swirl : ∀ (k : ℕ) (x : X), B.phiR ((B.swirl ^ (k + 1)) (B.east (B.psiQ x))) = 0

/-- `swirl` commutes with `north`. -/
theorem commute_swirl_north : Commute B.swirl (B.north : Module.End R Y) := by
  refine LinearMap.ext fun y => ?_
  simp only [Module.End.mul_apply, swirl_apply, map_add, map_neg, B.east_north, B.west_north]
  module

/-- `swirl` commutes with `south`. -/
theorem commute_swirl_south : Commute B.swirl (B.south : Module.End R Y) := by
  refine LinearMap.ext fun y => ?_
  simp only [Module.End.mul_apply, swirl_apply, map_add, map_neg, B.east_south, B.west_south]
  module

/-- `swirl` commutes with `west`. -/
theorem commute_swirl_west : Commute B.swirl (B.west : Module.End R Y) := by
  refine LinearMap.ext fun y => ?_
  simp [swirl_apply, B.west_west]

/-- `swirl` commutes with `east`. -/
theorem commute_swirl_east : Commute B.swirl (B.east : Module.End R Y) := by
  refine LinearMap.ext fun y => ?_
  simp [swirl_apply, B.east_east]

/-- `swirl` commutes with `inner`. -/
theorem commute_swirl_inner : Commute B.swirl (B.inner : Module.End R Y) := by
  refine LinearMap.ext fun y => ?_
  simp only [Module.End.mul_apply, swirl_apply, map_add, map_neg, B.east_inner, B.west_inner]
  module

/-- `swirl` commutes with `bend`. -/
theorem commute_swirl_bend : Commute B.swirl (B.bend : Module.End R Y) := by
  have h := B.commute_swirl_west
  have h' := B.commute_swirl_east
  refine Commute.add_right (Commute.add_right (Commute.add_right (Commute.sub_right
    (Commute.add_right (Commute.sub_right ?_ ?_) ?_) ?_) ?_) ?_) (Commute.smul_right ?_ _)
  · exact h.mul_right B.commute_swirl_north
  · exact h.mul_right B.commute_swirl_south
  · exact h.mul_right h'
  · exact h'.mul_right B.commute_swirl_north
  · exact h'.mul_right B.commute_swirl_south
  · exact h'.mul_right h
  · exact (B.commute_swirl_inner.mul_right h).sub_right (B.commute_swirl_inner.mul_right h')

/-- A map that commutes with `swirl` commutes with its powers. -/
theorem swirl_pow_apply {f : Module.End R Y} (h : Commute B.swirl f) (k : ℕ) (y : Y) :
    (B.swirl ^ k) (f y) = f ((B.swirl ^ k) y) :=
  LinearMap.congr_fun (h.pow_left k) y

/-- The next power of `swirl`. -/
theorem swirl_pow_succ_apply (k : ℕ) (y : Y) :
    (B.swirl ^ (k + 1)) y = (B.swirl ^ k) (B.swirl y) := by
  rw [pow_succ, Module.End.mul_apply]

/-- `phiR ∘ swirl ^ k ∘ west` vanishes. -/
theorem phiR_swirl_west (k : ℕ) (y : Y) : B.phiR ((B.swirl ^ k) (B.west y)) = 0 := by
  rw [B.swirl_pow_apply B.commute_swirl_west, B.phiR_west]

/-- `phiS ∘ swirl ^ k ∘ east` vanishes. -/
theorem phiS_swirl_east (k : ℕ) (y : Y) : B.phiS ((B.swirl ^ k) (B.east y)) = 0 := by
  rw [B.swirl_pow_apply B.commute_swirl_east, B.phiS_east]

/-- `swirl` after `psiP`. -/
theorem swirl_psiP (x : X) : B.swirl (B.psiP x) = B.east (B.west (B.psiP x)) := by
  rw [swirl_apply, B.east_psiP, map_zero, zero_add]

/-- `swirl` after `psiQ`. -/
theorem swirl_psiQ (x : X) : B.swirl (B.psiQ x) = B.west (B.east (B.psiQ x)) := by
  rw [swirl_apply, B.west_psiQ, map_zero, add_zero]

/-- `phiR ∘ swirl ^ (k + 1) ∘ psiP` vanishes. -/
theorem phiR_swirl_psiP (k : ℕ) (x : X) : B.phiR ((B.swirl ^ (k + 1)) (B.psiP x)) = 0 := by
  rw [swirl_pow_succ_apply, swirl_psiP, B.swirl_pow_apply B.commute_swirl_east,
    show B.west (B.psiP x) = -B.north (B.psiQ x) by rw [B.north_psiQ, neg_neg], map_neg, map_neg,
    B.swirl_pow_apply B.commute_swirl_north, B.east_north, neg_neg, B.phiR_north]

/-- `phiS ∘ swirl ^ (k + 1) ∘ psiQ` vanishes. -/
theorem phiS_swirl_psiQ (k : ℕ) (x : X) : B.phiS ((B.swirl ^ (k + 1)) (B.psiQ x)) = 0 := by
  rw [swirl_pow_succ_apply, swirl_psiQ, B.swirl_pow_apply B.commute_swirl_west, B.east_psiQ,
    map_neg, map_neg, B.swirl_pow_apply B.commute_swirl_south, B.west_south, neg_neg,
    B.phiS_south]

/-- `phiR ∘ swirl ^ (k + 1) ∘ psiQ` vanishes. -/
theorem phiR_swirl_psiQ (k : ℕ) (x : X) : B.phiR ((B.swirl ^ (k + 1)) (B.psiQ x)) = 0 := by
  rw [swirl_pow_succ_apply, swirl_psiQ, phiR_swirl_west]

/-- `phiS ∘ swirl ^ (k + 1) ∘ psiP` vanishes. -/
theorem phiS_swirl_psiP (k : ℕ) (x : X) : B.phiS ((B.swirl ^ (k + 1)) (B.psiP x)) = 0 := by
  rw [swirl_pow_succ_apply, swirl_psiP, phiS_swirl_east]

/-- The two forms of the composites through the point. -/
theorem phiS_swirl_west_psiP (k : ℕ) (x : X) :
    B.phiS ((B.swirl ^ k) (B.west (B.psiP x))) = B.phiR ((B.swirl ^ k) (B.east (B.psiQ x))) := by
  rw [B.swirl_pow_apply B.commute_swirl_west,
    show B.phiS (B.west ((B.swirl ^ k) (B.psiP x))) = -B.phiR (B.south ((B.swirl ^ k) (B.psiP x)))
      by rw [B.phiR_south, neg_neg],
    ← B.swirl_pow_apply B.commute_swirl_south, B.east_psiQ, map_neg, map_neg]

/-- The coefficient `rN + rS - cW - cE` of the reduced cone. -/
def defect : R := B.rN + B.rS - B.cW - B.cE

/-- The sum of the two single cells towards the states off the point. -/
def psiSum : X →ₗ[R] Y := B.psiP + B.psiQ

/-- The sum of the two single cells towards the states through the point. -/
def phiSum : Y →ₗ[R] X := B.phiR + B.phiS

/-- The sum `phiR + phiS` after powers of `swirl` on `psiSum`. -/
theorem phiSum_swirl_psiSum (k : ℕ) (x : X) :
    B.phiSum ((B.swirl ^ (k + 1)) (B.psiSum x)) = 0 := by
  simp only [phiSum, psiSum, LinearMap.add_apply, map_add, phiR_swirl_psiP, phiR_swirl_psiQ,
    phiS_swirl_psiP, phiS_swirl_psiQ, add_zero]

/-- The sum `phiR + phiS` on `psiSum`. -/
theorem phiSum_psiSum (x : X) : B.phiSum (B.psiSum x) = B.defect • x := by
  simp only [phiSum, psiSum, defect, LinearMap.add_apply, map_add, B.phiR_psiP, B.phiR_psiQ,
    B.phiS_psiP, B.phiS_psiQ]
  module

/-- The sum `phiR + phiS` after powers of `swirl` on `bendIn`. -/
theorem phiSum_swirl_bendIn (k : ℕ) (x : X) :
    B.phiSum ((B.swirl ^ k) (B.bendIn x)) =
      (2 : R) • B.phiR ((B.swirl ^ k) (B.east (B.psiQ x))) := by
  simp only [phiSum, bendIn, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    phiR_swirl_west, phiS_swirl_east, phiS_swirl_west_psiP]
  module

/-- `bendOut` in its two halves. -/
theorem bendOut_apply (y : Y) : B.bendOut y = B.phiS (B.west y) + B.phiR (B.east y) := by
  rw [B.phiR_east, ← sub_eq_add_neg]
  rfl

/-- `bendOut` after powers of `swirl` on `psiSum`. -/
theorem bendOut_swirl_psiSum (k : ℕ) (x : X) :
    B.bendOut ((B.swirl ^ k) (B.psiSum x)) =
      (2 : R) • B.phiR ((B.swirl ^ k) (B.east (B.psiQ x))) := by
  simp only [psiSum, LinearMap.add_apply, map_add, bendOut_apply]
  simp only [← B.swirl_pow_apply B.commute_swirl_west, ← B.swirl_pow_apply B.commute_swirl_east,
    B.east_psiP, B.west_psiQ, map_zero, phiS_swirl_west_psiP]
  module

/-- `bendOut` after powers of `swirl` on `bendIn` vanishes. -/
theorem bendOut_swirl_bendIn (k : ℕ) (x : X) : B.bendOut ((B.swirl ^ k) (B.bendIn x)) = 0 := by
  simp only [bendIn, LinearMap.add_apply, LinearMap.comp_apply, map_add, bendOut_apply]
  simp only [← B.swirl_pow_apply B.commute_swirl_west, ← B.swirl_pow_apply B.commute_swirl_east,
    B.west_west, B.east_east, map_zero]
  rw [← B.swirl_psiP, ← swirl_pow_succ_apply, phiR_swirl_psiP, ← B.swirl_psiQ,
    ← swirl_pow_succ_apply, phiS_swirl_psiQ]
  simp

/-- On `psiSum`, `bend` acts as twice `swirl`. -/
theorem bend_psiSum (x : X) : B.bend (B.psiSum x) = (2 : R) • B.swirl (B.psiSum x) := by
  simp only [bend_apply, psiSum, swirl_apply, LinearMap.add_apply, map_add, map_neg, map_zero,
    B.north_psiP, B.south_psiQ, B.west_psiQ, B.east_psiP, B.north_psiQ, B.east_psiQ,
    B.west_west, B.west_south, B.east_south, B.inner_west_psiP, B.inner_south_psiP,
    B.east_west_psiP]
  module

/-- On `bendIn`, `bend` acts as twice `swirl`. -/
theorem bend_bendIn (x : X) : B.bend (B.bendIn x) = (2 : R) • B.swirl (B.bendIn x) := by
  have hN : ∀ z, B.inner (B.north z) = -B.north (B.inner z) := fun z => by
    rw [B.north_inner, neg_neg]
  have hS : ∀ z, B.inner (B.south z) = -B.south (B.inner z) := fun z => by
    rw [B.south_inner, neg_neg]
  simp only [bend_apply, bendIn, swirl_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    map_neg, map_zero, hN, hS, B.east_psiQ, B.west_west, B.west_north, B.east_north, B.west_south,
    B.east_south, B.east_psiP, B.south_south, B.north_west_psiP, B.east_west_psiP,
    B.inner_psiP, B.inner_west_psiP]
  module

variable (N : ℕ)

/-- The inverse of `1 + bend`, as a polynomial in `bend`. -/
def bendInv : Module.End R Y := ∑ i ∈ Finset.range N, (-(B.bend : Module.End R Y)) ^ i

variable {B N}

/-- `bendInv` undoes `1 + bend` on the left. -/
theorem IsShort.bendInv_add (hB : B.IsShort N) (y : Y) :
    B.bendInv N (y + B.bend y) = y := by
  have h := geom_sum_mul_neg (-(B.bend : Module.End R Y)) N
  rw [sub_neg_eq_add, neg_pow, hB.bend_pow, mul_zero, sub_zero] at h
  simpa [bendInv, sum_add_distrib] using LinearMap.congr_fun h y

/-- `bendInv` undoes `1 + bend` on the right. -/
theorem IsShort.add_bendInv (hB : B.IsShort N) (y : Y) :
    B.bendInv N y + B.bend (B.bendInv N y) = y := by
  have h := mul_neg_geom_sum (-(B.bend : Module.End R Y)) N
  rw [sub_neg_eq_add, neg_pow, hB.bend_pow, mul_zero, sub_zero] at h
  simpa [bendInv, sum_add_distrib] using LinearMap.congr_fun h y

/-- A map killing the positive powers of `swirl` on `u` agrees at `y` and `u` when
`y = u + a • swirl y`. -/
theorem IsShort.apply_eq_of_eq_add_smul_swirl (hB : B.IsShort N) (Φ : Y →ₗ[R] X) {u y : Y} (a : R)
    (hy : y = u + a • B.swirl y) (hΦ : ∀ k, Φ ((B.swirl ^ (k + 1)) u) = 0) : Φ y = Φ u := by
  have hk : ∀ k, Φ ((B.swirl ^ k) y) =
      Φ ((B.swirl ^ k) u) + a • Φ ((B.swirl ^ (k + 1)) y) := by
    intro k
    conv_lhs => rw [hy, map_add, map_add, map_smul, map_smul, ← swirl_pow_succ_apply]
  have h0 : ∀ j k, N ≤ k + j → Φ ((B.swirl ^ (k + 1)) y) = 0 := by
    intro j
    induction j with
    | zero =>
      intro k hk'
      rw [pow_eq_zero_of_le (by omega) hB.swirl_pow, LinearMap.zero_apply, map_zero]
    | succ j ih =>
      intro k hk'
      rw [hk (k + 1), hΦ k, ih (k + 1) (by omega), smul_zero, add_zero]
  have h1 := hk 0
  rw [h0 N 0 (by omega), smul_zero, add_zero, pow_zero] at h1
  exact h1

/-- A map killing the positive powers of `swirl` on `u` sees `bendInv u` as `u`, when `bend` acts
on `u` as twice `swirl`. -/
theorem IsShort.apply_bendInv (hB : B.IsShort N) (Φ : Y →ₗ[R] X) {u : Y}
    (hu : B.bend u = (2 : R) • B.swirl u)
    (hΦ : ∀ k, Φ ((B.swirl ^ (k + 1)) u) = 0) : Φ (B.bendInv N u) = Φ u := by
  have hc : Commute B.swirl (B.bendInv N) :=
    Commute.sum_right _ _ _ fun i _ => (B.commute_swirl_bend.neg_right).pow_right i
  have hy : B.bendInv N u + (2 : R) • B.swirl (B.bendInv N u) = u := by
    conv_rhs => rw [← hB.bendInv_add u, map_add, hu, map_smul]
    rw [show B.swirl (B.bendInv N u) = B.bendInv N (B.swirl u) from LinearMap.congr_fun hc u]
  refine hB.apply_eq_of_eq_add_smul_swirl Φ (-2) ?_ hΦ
  linear_combination (norm := module) hy

variable (B N)

/-- The cone of the crossing map. -/
def crossingCone : ((X × Y) × (X × Y)) →ₗ[R] (X × Y) × (X × Y) :=
  LinearMap.prod (-(B.boundaryA ∘ₗ LinearMap.fst R _ _))
    (B.crossingMap ∘ₗ LinearMap.fst R _ _ + B.boundaryB ∘ₗ LinearMap.snd R _ _)

/-- The reduced cone. -/
def smoothing : (X × X) →ₗ[R] X × X :=
  LinearMap.pairExtend (-(B.dX - (2 : R) • B.centre)) B.total B.defect

/-- The inclusion of the reduced cone. -/
def coneIncl : (X × X) →ₗ[R] (X × Y) × (X × Y) :=
  LinearMap.prod
    (LinearMap.prod (LinearMap.fst R X X)
      (-(B.bendInv N ∘ₗ LinearMap.coprod B.bendIn B.psiSum)))
    (LinearMap.prod (LinearMap.snd R X X) 0)

/-- The projection to the reduced cone. -/
def coneProj : ((X × Y) × (X × Y)) →ₗ[R] X × X :=
  LinearMap.prod
    (LinearMap.fst R X Y ∘ₗ LinearMap.fst R _ _ +
      B.phiSum ∘ₗ B.bendInv N ∘ₗ LinearMap.snd R X Y ∘ₗ LinearMap.snd R _ _)
    (LinearMap.fst R X Y ∘ₗ LinearMap.snd R _ _ -
      B.bendOut ∘ₗ B.bendInv N ∘ₗ LinearMap.snd R X Y ∘ₗ LinearMap.snd R _ _)

/-- The homotopy between the cone and the reduced cone. -/
def coneHomotopy : ((X × Y) × (X × Y)) →ₗ[R] (X × Y) × (X × Y) :=
  LinearMap.prod
    (LinearMap.prod 0 (B.bendInv N ∘ₗ LinearMap.snd R X Y ∘ₗ LinearMap.snd R _ _)) 0

/-- The square of the cone is a scalar. -/
theorem crossingCone_crossingCone (v : (X × Y) × (X × Y)) :
    B.crossingCone (B.crossingCone v) =
      (B.omega + (B.rN + B.cE) * (B.rN - B.cE) + (B.rS + B.cW) * (B.rS - B.cW)) • v := by
  obtain ⟨u, w⟩ := v
  simp only [crossingCone, LinearMap.prod_apply, Function.prod_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.add_apply, map_neg,
    neg_neg, map_add, B.crossingMap_comm, Prod.smul_mk, Prod.mk.injEq]
  constructor
  · simp only [boundaryA, B.boundary_boundary]
    module
  · rw [neg_add_cancel_left]
    simp only [boundaryB, B.boundary_boundary]
    module

variable {B N}

/-- **The inclusion of the reduced cone is a chain map.** -/
theorem IsShort.crossingCone_coneIncl (hB : B.IsShort N) (v : X × X) :
    B.crossingCone (B.coneIncl N v) = B.coneIncl N (B.smoothing v) := by
  obtain ⟨x₁, x₀⟩ := v
  have hA := B.crossingMap_comm
  have hφ₁ := hB.apply_bendInv B.phiSum (B.bend_bendIn x₁) fun k => by
    rw [phiSum_swirl_bendIn, hB.phiR_swirl, smul_zero]
  have hφ₀ := hB.apply_bendInv B.phiSum (B.bend_psiSum x₀) (B.phiSum_swirl_psiSum · x₀)
  have hf₁ := hB.apply_bendInv B.bendOut (B.bend_bendIn x₁) fun k =>
    B.bendOut_swirl_bendIn (k + 1) x₁
  have hf₀ := hB.apply_bendInv B.bendOut (B.bend_psiSum x₀) fun k => by
    rw [bendOut_swirl_psiSum, hB.phiR_swirl, smul_zero]
  have e₁ := B.phiSum_swirl_bendIn 0 x₁
  have e₂ := B.bendOut_swirl_bendIn 0 x₁
  have e₃ := B.bendOut_swirl_psiSum 0 x₀
  simp only [pow_zero, Module.End.one_apply] at e₁ e₂ e₃
  set z := B.bendInv N (B.bendIn x₁ + B.psiSum x₀) with hz
  have hz' : z + B.bend z = B.bendIn x₁ + B.psiSum x₀ := hB.add_bendInv _
  have hp : B.phiSum z = (2 : R) • B.centre x₁ + B.defect • x₀ := by
    rw [hz, map_add, map_add, hφ₁, hφ₀, e₁, phiSum_psiSum]
    rfl
  have hq : B.bendOut z = (2 : R) • B.centre x₀ := by
    rw [hz, map_add, map_add, hf₁, hf₀, e₂, e₃, zero_add]
    rfl
  -- the boundary of the lifted element, off the point
  have hg := congrArg Prod.snd (hA (x₁, -z))
  have e : B.west (B.psiP x₁) + B.east (B.psiQ x₁) + (-z + B.bend (-z)) = -B.psiSum x₀ := by
    rw [map_neg]
    simp only [bendIn, LinearMap.add_apply, LinearMap.comp_apply] at hz'
    linear_combination (norm := module) -hz'
  simp only [boundaryA, boundaryB, boundary_apply, crossingMap_apply] at hg
  rw [e] at hg
  set u := (B.rN + B.cE) • B.psiP x₁ + (B.rS + B.cW) • B.psiQ x₁ -
      (B.dY z + (B.rN + B.cE) • B.north z + (B.rS + B.cW) • B.south z + (B.rS + B.cW) • B.west z +
        (B.rN + B.cE) • B.east z + ((B.rN + B.cE) * (B.rS + B.cW)) • B.inner z) with hu
  have hw : B.bendInv N (B.bendIn (-B.dX x₁ + (2 : R) • B.centre x₁ + B.defect • x₀) +
      B.psiSum (B.total • x₁ + (B.dX x₀ - (2 : R) • B.centre x₀))) = u := by
    rw [add_assoc (-B.dX x₁), ← hp, ← hq]
    conv_rhs => rw [← hB.bendInv_add u]
    congr 1
    simp only [hu, bendOut, phiSum, bendIn, psiSum, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_add, map_sub, map_neg, map_smul, one_smul, mul_one,
      one_mul, smul_neg, smul_add, B.dY_psiP, B.dY_psiQ, B.north_psiP, B.south_psiQ,
      B.west_psiQ, B.east_psiP, B.north_psiQ, B.east_psiQ, B.inner_psiP, B.inner_psiQ] at hg ⊢
    linear_combination (norm := module) hg
  have hs : B.smoothing (x₁, x₀) = (-B.dX x₁ + (2 : R) • B.centre x₁ + B.defect • x₀,
      B.total • x₁ + (B.dX x₀ - (2 : R) • B.centre x₀)) := by
    simp only [smoothing, LinearMap.pairExtend_apply, LinearMap.neg_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Prod.mk.injEq]
    constructor <;> module
  rw [hs]
  simp only [crossingCone, coneIncl, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.coprod_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearMap.add_apply, LinearMap.zero_apply,
    ← hz, hw, boundaryA, boundaryB, boundary_apply,
    crossingMap_apply, Prod.neg_mk, Prod.mk_add_mk, Prod.mk.injEq, map_zero, smul_zero, add_zero]
  simp only [phiSum, bendOut, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    at hp hq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [map_neg, one_smul]
    linear_combination (norm := module) hp
  · simp only [hu, map_neg, smul_neg, mul_one]
    module
  · simp only [map_neg]
    linear_combination (norm := module) -hq
  · rw [e]
    simp only [psiSum, LinearMap.add_apply]
    module

/-- The projection splits the inclusion. -/
theorem coneProj_coneIncl (v : X × X) : B.coneProj N (B.coneIncl N v) = v := by
  obtain ⟨x₁, x₀⟩ := v
  simp [coneProj, coneIncl]

/-- The two composites differ by the homotopy. -/
theorem IsShort.coneIncl_coneProj (hB : B.IsShort N) (v : (X × Y) × (X × Y)) :
    v - B.coneIncl N (B.coneProj N v) =
      B.crossingCone (B.coneHomotopy N v) + B.coneHomotopy N (B.crossingCone v) := by
  obtain ⟨⟨x₁, y₁⟩, x₀, y₀⟩ := v
  set z := B.bendInv N y₀ with hz
  have hz' : z + B.bend z = y₀ := hB.add_bendInv _
  have hg := congrArg Prod.snd (B.crossingMap_comm ((0 : X), z))
  simp only [boundaryA, boundaryB, boundary_apply, crossingMap_apply] at hg
  simp only [map_zero, zero_add, smul_zero, add_zero, hz'] at hg
  set a := B.dY z + (B.rN + B.cE) • B.north z + (B.rS + B.cW) • B.south z +
      (B.rS + B.cW) • B.west z + (B.rN + B.cE) • B.east z +
        ((B.rN + B.cE) * (B.rS + B.cW)) • B.inner z with ha
  set b := B.dY y₀ + (B.rN + B.cW) • B.north y₀ + (B.rS + B.cE) • B.south y₀ +
      (B.rN + B.cW) • B.west y₀ + (B.rS + B.cE) • B.east y₀ +
        ((B.rN + B.cW) * (B.rS + B.cE)) • B.inner y₀ with hb
  have key : B.bendInv N b =
      B.bendInv N (B.bendIn (B.phiSum z) - B.psiSum (B.bendOut z)) + a := by
    conv_rhs => rw [← hB.bendInv_add a, ← map_add]
    congr 1
    simp only [hb, ha, bendIn, psiSum, phiSum, bendOut, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_add, map_sub, map_smul, one_smul, one_mul, mul_one] at hg ⊢
    linear_combination (norm := module) hg
  have hy := hB.bendInv_add y₁
  simp only [crossingCone, coneIncl, coneProj, coneHomotopy, LinearMap.prod_apply,
    Function.prod_apply, LinearMap.coprod_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.zero_apply, ← hz, boundaryA, boundaryB, boundary_apply, crossingMap_apply,
    Prod.neg_mk, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq, map_zero, smul_zero, add_zero,
    zero_add]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [phiSum, LinearMap.add_apply, one_smul]
    module
  · simp only [one_mul, mul_one, bendIn, psiSum, LinearMap.add_apply, LinearMap.comp_apply,
      map_add, map_sub, map_smul, one_smul, hb, ha] at key hy ⊢
    linear_combination (norm := module) -key - hy
  · simp only [bendOut, LinearMap.sub_apply, LinearMap.comp_apply]
    module
  · rw [hz']
    module

/-- **The projection to the reduced cone is a chain map.** -/
theorem IsShort.smoothing_coneProj (hB : B.IsShort N) (v : (X × Y) × (X × Y)) :
    B.smoothing (B.coneProj N v) = B.coneProj N (B.crossingCone v) := by
  have h := congrArg (B.crossingCone ·) (hB.coneIncl_coneProj v)
  have h' := hB.coneIncl_coneProj (B.crossingCone v)
  simp only [map_sub, map_add, hB.crossingCone_coneIncl, crossingCone_crossingCone] at h
  rw [crossingCone_crossingCone, map_smul] at h'
  have h'' : B.coneIncl N (B.smoothing (B.coneProj N v)) =
      B.coneIncl N (B.coneProj N (B.crossingCone v)) := by
    linear_combination (norm := module) h' - h
  simpa [coneProj_coneIncl] using congrArg (B.coneProj N) h''

end BlockAlgebra
