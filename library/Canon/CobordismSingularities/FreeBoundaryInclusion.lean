import Canon.CobordismProgram.FreeBoundary
import Canon.CobordismSingularities.LoopMorphisms

/-!
# The framed bordisms with free boundary as a target of comparison

The framed bordisms with free boundary of dimension `n + 1` receive the framed bordisms as those
with empty free boundary, and contain the standard half-interval as a cell of the multi-index of
the 1-morphisms.

## Main definitions

* `CobordismSingularities.freeBoundaryInclusion n`: the framed bordisms as those with empty free
  boundary.

The helper `halfIntervalCell n` is the half-interval as a cell of the multi-index
`morphismIndex (n + 1) 1`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismProgram

namespace CobordismSingularities

/-- The canonical map from the framed bordisms of dimension `n + 1` to those with free boundary:
a framed bordism is one whose free boundary is empty, moved off the hyperplane to the height `1`.

See more: lurie-classification-tft-cobordism-hypothesis p.103
Convention: the framed variation; the height 1 of the hyperplane coordinate, as `HigherBord.PBordFrBdryGamma.inclusion`, of which this is the case of as many directions as the dimension; another positive height puts every bordism in the same component. -/
noncomputable def freeBoundaryInclusion (n : ℕ) : PBordFrGamma (n + 1) (n + 1) ⟶ freeBoundaryBord n :=
  PBordFrBdryGamma.inclusion n (n + 1)

/-- The multi-index of the 1-morphisms, written in the two ways in use. -/
theorem morphismIndex_one_eq (n : ℕ) : morphismIndex (n + 1) 1 = arrowIndex n := by
  funext d
  cases d using Fin.cases with
  | zero => rfl
  | succ j => exact morphismIndex_of_le (Nat.succ_le_succ (Nat.zero_le _))

/-- The standard half-interval as a cell of the multi-index of the 1-morphisms in the form
`morphismIndex (n + 1) 1`. -/
noncomputable def halfIntervalCell (n : ℕ) :
    (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (morphismIndex (n + 1) 1))) _⦋0⦌ :=
  (((freeBoundaryBord n).obj (1 : ℕ)).map (eqToHom (morphismIndex_one_eq n)).op).app _
    (halfInterval n)

end CobordismSingularities
