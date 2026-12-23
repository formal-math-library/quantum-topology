/-
Real normed spaces of analysis under short names.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Normed spaces under short names

Mathlib finds the group, the topology and the scalar action of a normed space in several ways.
They agree by definition, but on nested spaces such as `E →L[ℝ] E →L[ℝ] F` it takes long to see
it.  The definitions here are the norms that Mathlib finds, typed in the form in which `ContDiff`,
`fderiv` and `mfderiv` ask for them.  A file that calculates in such spaces declares them local
instances.

## Main definitions

* `NormSet.spaceReal`, `NormSet.spaceComplex`, `NormSet.spaceProd`, `NormSet.spacePi`,
  `NormSet.spaceEuclidean`: the normed spaces `ℝ`, `ℂ`, `E × F`, `ι → E` and `ℝⁿ`.
* `NormSet.module`: the scalar action of a normed space.
* `NormSet.groupHom`, `NormSet.spaceHom`: the normed space `E →L[ℝ] F`.
-/

noncomputable section

namespace NormSet

/-- The real line. -/
@[reducible] def spaceReal : @NormedSpace ℝ ℝ NontriviallyNormedField.toNormedField
    (@NormedAddCommGroup.toSeminormedAddCommGroup ℝ inferInstance) :=
  NormedField.toNormedSpace

/-- The complex numbers over the reals. -/
@[reducible] def spaceComplex : @NormedSpace ℝ ℂ NontriviallyNormedField.toNormedField
    (@NormedAddCommGroup.toSeminormedAddCommGroup ℂ inferInstance) :=
  inferInstance

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (ι : Type*) [Fintype ι]

/-- The product with the maximum norm. -/
@[reducible] def spaceProd : @NormedSpace ℝ (E × F) NontriviallyNormedField.toNormedField
    (@NormedAddCommGroup.toSeminormedAddCommGroup (E × F) Prod.normedAddCommGroup) :=
  Prod.normedSpace

/-- A finite power with the maximum norm. -/
@[reducible] def spacePi : @NormedSpace ℝ (ι → E) NontriviallyNormedField.toNormedField
    (@NormedAddCommGroup.toSeminormedAddCommGroup (ι → E) Pi.normedAddCommGroup) :=
  Pi.normedSpace

/-- Euclidean space. -/
@[reducible] def spaceEuclidean : @NormedSpace ℝ (EuclideanSpace ℝ ι)
    NontriviallyNormedField.toNormedField
    (@NormedAddCommGroup.toSeminormedAddCommGroup (EuclideanSpace ℝ ι) inferInstance) :=
  inferInstance

/-- The scalar action of a normed space, over the semiring that comes from the normed field. -/
@[reducible] def module : @Module ℝ E
    (@DivisionSemiring.toSemiring ℝ (@Semifield.toDivisionSemiring ℝ
      (@Field.toSemifield ℝ (@NormedField.toField ℝ NontriviallyNormedField.toNormedField))))
    (@AddCommGroup.toAddCommMonoid E NormedAddCommGroup.toAddCommGroup) :=
  NormedSpace.toModule

attribute [local instance 1900] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  UniformSpace.toTopologicalSpace PseudoMetricSpace.toUniformSpace
  SeminormedAddCommGroup.toPseudoMetricSpace NormedAddCommGroup.toSeminormedAddCommGroup
  AddCommGroup.toAddCommMonoid SeminormedAddCommGroup.toIsTopologicalAddGroup
  IsTopologicalAddGroup.toContinuousAdd IsBoundedSMul.continuousSMul DivisionSemiring.toSemiring
  Semifield.toDivisionSemiring Field.toSemifield NormedField.toField
  NontriviallyNormedField.toNormedField

attribute [local instance 1950] module

/-- The operator norm. -/
@[reducible] def groupHom : NormedAddCommGroup (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The scalar action on linear maps with the operator norm. -/
@[reducible] def spaceHom : @NormedSpace ℝ (E →L[ℝ] F) NontriviallyNormedField.toNormedField
    (@NormedAddCommGroup.toSeminormedAddCommGroup _ (groupHom E F)) :=
  ContinuousLinearMap.toNormedSpace

end NormSet

end
