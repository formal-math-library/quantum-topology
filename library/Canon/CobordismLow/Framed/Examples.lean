import Canon.CobordismLow.Framed.Bordism

/-!
# The standard framed points and the empty framed manifold

## Main definitions

* `CobordismLow.FramedPoints.singleton`: one point with a given basis of the plane.
* `CobordismLow.FramedPoints.positive`, `CobordismLow.FramedPoints.negative`: the standard
  positively and negatively framed points.
* `CobordismLow.FramedPoints.empty`: the empty framed 0-manifold.
-/

open Set

noncomputable section

namespace CobordismLow

namespace FramedPoints

open scoped Classical in
/-- The framed 0-manifold with one point `x`, framed by the basis `v` of the plane. -/
def singleton (x : Ambient) (v : Fin 2 → ℝ × ℝ) (hv : LinearIndependent ℝ v) : FramedPoints where
  carrier := {x}
  frame y := if y = x then v else 0
  linearIndependent y hy := by
    rw [Finset.mem_singleton] at hy
    rwa [if_pos hy]
  frame_eq_zero y hy := by
    rw [Finset.mem_singleton] at hy
    exact if_neg hy

/-- The standard positively framed point: the origin of `ℓ²`, framed by the standard basis of the
plane of heights and times.

See more: pstragowski-dualizable-objects-bicategories p.56
Convention: the plane of heights and times, oriented by this order of the coordinates, is the halo of the point with its coorientations, so the standard positive framing is, up to a path of bases, the basis ((1,0), (0,1)). -/
def positive : FramedPoints :=
  singleton 0 ![(1, 0), (0, 1)] <| LinearIndependent.pair_iff.2 fun s t h ↦ by
    simpa using Prod.ext_iff.1 h

/-- The standard negatively framed point: the origin of `ℓ²`, framed by the standard basis of the
plane of heights and times with the vector in the time direction reversed.

See more: pstragowski-dualizable-objects-bicategories p.56
Convention: the plane of heights and times, oriented by this order of the coordinates, is the halo of the point with its coorientations, so the standard negative framing is, up to a path of bases, the basis ((1,0), (0,-1)), of the opposite orientation. -/
def negative : FramedPoints :=
  singleton 0 ![(1, 0), (0, -1)] <| LinearIndependent.pair_iff.2 fun s t h ↦ by
    simpa using Prod.ext_iff.1 h

/-- The empty framed 0-manifold, the unit for disjoint union.

See more: pstragowski-dualizable-objects-bicategories p.58; pstragowski-dualizable-objects-bicategories p.60 -/
def empty : FramedPoints where
  carrier := ∅
  frame := 0
  linearIndependent x hx := absurd hx (Finset.notMem_empty x)
  frame_eq_zero _ _ := rfl

end FramedPoints

end CobordismLow
