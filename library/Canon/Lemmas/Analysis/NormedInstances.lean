/-
Normed spaces over their groups: the structures of the line, of Euclidean space and of spaces of
linear maps, typed over the normed group.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Real normed spaces, typed over the normed group

Mathlib finds the structure of a real normed space on `ℝ`, on `EuclideanSpace ℝ (Fin n)` and on
`E →L[ℝ] F` over a seminormed group that is not, as it stands, the one underlying the normed group.
Each use then compares the two by unfolding. The definitions below are the same structures, typed
over the group underlying the normed group. A file that works with derivatives of maps between
such spaces makes them local instances, of a higher priority than Mathlib's.

* `NormedInstances.real`: the line.
* `NormedInstances.euclidean`: Euclidean space.
* `NormedInstances.clm`: continuous linear maps.
-/

namespace NormedInstances

/-- The line as a real normed space. -/
@[reducible]
noncomputable def real :
    @NormedSpace ℝ ℝ _ (@NormedAddCommGroup.toSeminormedAddCommGroup ℝ _) :=
  ((inferInstance : NormedSpace ℝ ℝ) :)

/-- Euclidean space as a real normed space. -/
@[reducible]
noncomputable def euclidean (n : ℕ) :
    @NormedSpace ℝ (EuclideanSpace ℝ (Fin n)) _
      (@NormedAddCommGroup.toSeminormedAddCommGroup _ (PiLp.normedAddCommGroup 2 _)) :=
  ((inferInstance : NormedSpace ℝ (EuclideanSpace ℝ (Fin n))) :)

/-- The continuous linear maps between two real normed spaces as a real normed space. -/
@[reducible]
noncomputable def clm (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    @NormedSpace ℝ (E →L[ℝ] F) _
      (@NormedAddCommGroup.toSeminormedAddCommGroup _ ContinuousLinearMap.toNormedAddCommGroup) :=
  ContinuousLinearMap.toNormedSpace

end NormedInstances
