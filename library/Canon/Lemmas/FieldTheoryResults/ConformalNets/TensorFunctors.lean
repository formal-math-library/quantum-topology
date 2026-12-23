/-
The functors between the symmetric monoidal categories of nets, defects and sectors.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.StrictBraidedFunctor
import Canon.FieldTheoryResults.ConformalNets.TensorStructure

/-!
# Symmetric monoidal functors between nets, defects and sectors

The source and the target of a tensor product of defects are the tensor products of the nets, and
the upper and the lower defect of a tensor product of sectors those of the defects. So the four
functors are strictly symmetric monoidal.

## Main definitions

* `FieldTheoryResults.ConformalNets.SpatialTensor.srcBraided`,
  `FieldTheoryResults.ConformalNets.SpatialTensor.tgtBraided`: from defects to nets.
* `FieldTheoryResults.ConformalNets.SpatialTensor.upperBraided`,
  `FieldTheoryResults.ConformalNets.SpatialTensor.lowerBraided`: from sectors to defects.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.SpatialTensor

variable (T : SpatialTensor)

/-- The functor from a defect to its source is symmetric monoidal. -/
abbrev srcBraided :
    letI := T.monoidalNet
    letI := T.symmetricNet
    letI := T.monoidalDefect
    letI := T.symmetricDefect
    DefectObj.srcFunctor.Braided :=
  letI := T.monoidalNet
  letI := T.symmetricNet
  letI := T.monoidalDefect
  letI := T.symmetricDefect
  .ofStrict _ rfl (fun _ _ => rfl) (fun _ _ => .rfl) (fun _ _ _ => .rfl) (fun _ => .rfl)
    (fun _ => .rfl) fun _ _ => .rfl

/-- The functor from a defect to its target is symmetric monoidal. -/
abbrev tgtBraided :
    letI := T.monoidalNet
    letI := T.symmetricNet
    letI := T.monoidalDefect
    letI := T.symmetricDefect
    DefectObj.tgtFunctor.Braided :=
  letI := T.monoidalNet
  letI := T.symmetricNet
  letI := T.monoidalDefect
  letI := T.symmetricDefect
  .ofStrict _ rfl (fun _ _ => rfl) (fun _ _ => .rfl) (fun _ _ _ => .rfl) (fun _ => .rfl)
    (fun _ => .rfl) fun _ _ => .rfl

/-- The functor from a sector to its upper defect is symmetric monoidal. -/
abbrev upperBraided :
    letI := T.monoidalDefect
    letI := T.symmetricDefect
    letI := T.monoidalSector
    letI := T.symmetricSector
    SectorObj.upperFunctor.Braided :=
  letI := T.monoidalDefect
  letI := T.symmetricDefect
  letI := T.monoidalSector
  letI := T.symmetricSector
  .ofStrict _ rfl (fun _ _ => rfl) (fun f g => heq_of_eq (T.upper_map₂ f g))
    (fun H K L => heq_of_eq (T.upper_associator₂ H K L))
    (fun H => heq_of_eq (T.upper_leftUnitor₂ H)) (fun H => heq_of_eq (T.upper_rightUnitor₂ H))
    fun H K => heq_of_eq (T.upper_braiding₂ H K)

/-- The functor from a sector to its lower defect is symmetric monoidal. -/
abbrev lowerBraided :
    letI := T.monoidalDefect
    letI := T.symmetricDefect
    letI := T.monoidalSector
    letI := T.symmetricSector
    SectorObj.lowerFunctor.Braided :=
  letI := T.monoidalDefect
  letI := T.symmetricDefect
  letI := T.monoidalSector
  letI := T.symmetricSector
  .ofStrict _ rfl (fun _ _ => rfl) (fun f g => heq_of_eq (T.lower_map₂ f g))
    (fun H K L => heq_of_eq (T.lower_associator₂ H K L))
    (fun H => heq_of_eq (T.lower_leftUnitor₂ H)) (fun H => heq_of_eq (T.lower_rightUnitor₂ H))
    fun H K => heq_of_eq (T.lower_braiding₂ H K)

end FieldTheoryResults.ConformalNets.SpatialTensor
