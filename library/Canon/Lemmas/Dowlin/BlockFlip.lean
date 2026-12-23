/-
The half turn of a block algebra: the two rows and the two columns exchanged.
-/
import Canon.Lemmas.Dowlin.CrossingCone

/-!
# The half turn of a block algebra

Exchanging the roles of the two rows and of the two columns at a lattice point exchanges the cells
`p`, `q` and `r`, `s` and gives again a block algebra (`BlockAlgebra.flip`), with the same boundary
and the same centre.  It carries what is proved for a block with an invertible upper row to one
with an invertible lower row.

## Main declarations

* `BlockAlgebra.flip`, `BlockAlgebra.flip_boundary`, `BlockAlgebra.flip_centre`.
* `BlockAlgebra.IsShort.flip`.
-/

namespace BlockAlgebra

variable {R : Type*} [CommRing R] {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] (B : BlockAlgebra R X Y)

/-- The block algebra with the two rows and the two columns exchanged. -/
def flip : BlockAlgebra R X Y where
  rN := B.rS
  rS := B.rN
  cW := B.cE
  cE := B.cW
  omega := B.omega
  dX := B.dX
  dY := B.dY
  psiP := B.psiQ
  psiQ := B.psiP
  phiR := B.phiS
  phiS := B.phiR
  north := B.south
  south := B.north
  west := B.east
  east := B.west
  inner := B.inner
  dX_dX := B.dX_dX
  dY_dY := B.dY_dY
  dY_psiP := B.dY_psiQ
  dY_psiQ := B.dY_psiP
  dX_phiR := B.dX_phiS
  dX_phiS := B.dX_phiR
  phiR_psiP := B.phiS_psiQ
  phiS_psiQ := B.phiR_psiP
  phiR_psiQ := B.phiS_psiP
  phiS_psiP := B.phiR_psiQ
  dY_north := B.dY_south
  dY_south := B.dY_north
  dY_west := B.dY_east
  dY_east := B.dY_west
  dY_inner y := by rw [B.dY_inner]; abel
  north_psiP := B.south_psiQ
  south_psiQ := B.north_psiP
  west_psiQ := B.east_psiP
  east_psiP := B.west_psiQ
  north_psiQ x := by rw [B.east_psiQ, neg_neg]
  east_psiQ x := by rw [B.north_psiQ, neg_neg]
  inner_psiP := B.inner_psiQ
  inner_psiQ := B.inner_psiP
  phiR_north := B.phiS_south
  phiS_south := B.phiR_north
  phiR_west := B.phiS_east
  phiS_east := B.phiR_west
  phiR_east y := by rw [B.phiR_south, neg_neg]
  phiR_south y := by rw [B.phiR_east, neg_neg]
  phiR_inner := B.phiS_inner
  phiS_inner := B.phiR_inner
  north_north := B.south_south
  south_south := B.north_north
  west_west := B.east_east
  east_east := B.west_west
  inner_inner := B.inner_inner
  west_north := B.east_south
  east_north := B.west_south
  west_south := B.east_north
  east_south := B.west_north
  north_inner := B.south_inner
  south_inner := B.north_inner
  west_inner := B.east_inner
  east_inner := B.west_inner

/-- The boundary of the half turn is the boundary with the weights exchanged. -/
theorem flip_boundary (p q r s : R) : B.flip.boundary q p s r = B.boundary p q r s := by
  refine LinearMap.ext fun ⟨x, y⟩ => ?_
  simp only [boundary_apply, flip, Prod.mk.injEq, mul_comm q s, mul_comm q r, mul_comm p r,
    mul_comm p s, mul_comm q p]
  constructor <;> module

/-- The half turn has the same centre. -/
theorem flip_centre : B.flip.centre = B.centre := by
  refine LinearMap.ext fun x => ?_
  show B.phiS (B.west (B.psiP x)) = B.phiR (B.east (B.psiQ x))
  rw [B.phiR_east, B.north_psiQ, map_neg, neg_neg]

/-- The half turn keeps the shortness of the long composites. -/
theorem IsShort.flip {B : BlockAlgebra R X Y} {N : ℕ} (hB : B.IsShort N) :
    B.flip.IsShort (N + 1) := by
  have hswirl : B.flip.swirl = B.swirl :=
    LinearMap.ext fun y => by simp only [swirl_apply, BlockAlgebra.flip]; abel
  refine ⟨?_, ?_, ?_, fun k x => ?_⟩
  · have hbend : (B.flip.bend : Module.End R Y) = B.bend :=
      LinearMap.ext fun y => by
        simp only [bend_apply, BlockAlgebra.flip, B.west_north, B.west_south, B.east_north,
          B.east_south]
        module
    rw [hbend, pow_succ, hB.bend_pow, zero_mul]
  · rw [hswirl, pow_succ, hB.swirl_pow, zero_mul]
  · change (B.south * B.north : Module.End R Y) ^ (N + 1) = 0
    have h : SemiconjBy (B.south : Module.End R Y) (B.north * B.south) (B.south * B.north) :=
      (mul_assoc _ _ _).symm
    rw [pow_succ, ← mul_assoc, ← (h.pow_right N).eq,
      show (B.north * B.south : Module.End R Y) ^ N = 0 from hB.turn_pow, mul_zero, zero_mul]
  · rw [hswirl]
    show B.phiS ((B.swirl ^ (k + 1)) (B.west (B.psiP x))) = 0
    have hw := LinearMap.congr_fun (B.commute_swirl_west.pow_left (k + 1)).eq (B.psiP x)
    have hs := LinearMap.congr_fun (B.commute_swirl_south.pow_left (k + 1)).eq (B.psiP x)
    simp only [Module.End.mul_apply] at hw hs
    rw [hw, show ∀ y, B.phiS (B.west y) = -B.phiR (B.south y) from
      fun y => by rw [B.phiR_south, neg_neg], ← hs,
      show B.south (B.psiP x) = -B.east (B.psiQ x) by rw [B.east_psiQ, neg_neg], map_neg, map_neg,
      neg_neg]
    exact hB.phiR_swirl k x

end BlockAlgebra
