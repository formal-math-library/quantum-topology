import Canon.Geometry.Manifold.ChernSimons.FlatValues.Widening.McValue
import Canon.Geometry.Manifold.ChernSimons.FlatValues.Widening.S3Volume
import Canon.Geometry.Manifold.ChernSimons.FlatValues.Widening.VolumeIndep

open scoped Manifold ContDiff Real
open ThreeSphere MeasureTheory

namespace ChernSimons.FlatValuesS3

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Chern–Simons functional of the Maurer–Cartan field on `S³`, for the round oriented volume
and the trace `Re Tr(ρXρY)` on `ℍ ⊇ su(2)`, is `1`. -/
theorem chernSimonsFunctional_roundVolume_mcField :
    ((OrientedVolume.integral roundVolume fun x u v z ↦
      ((csForm quatGaugeTrace ⟨mcField, 0⟩ x u v z).re : ℂ)).re / (8 * π ^ 2)) = 1 := by
  rw [chernSimonsFunctional_mcField_eq roundVolume (fun _ ↦ rfl), roundVolume_mass,
    ENNReal.toReal_ofReal (by positivity)]
  exact div_self (by positivity)

/-- Over the closed 3-manifold `S³`, a flat field (the Maurer–Cartan field `g⁻¹dg`, nowhere
zero: `mcField_ne_zero`) with a non-zero Chern–Simons integral over `8π²`, for the trace
`Re Tr(ρXρY)` on `ℍ ⊇ su(2)` (which meets the normalisation of `flatValues`:
`quatGaugeTrace_hnorm`): the value is `1`, and it fixes the factor `1/8π²`
(`factor_mul_integral_mcField_eq_one_iff`). -/
theorem exists_flat_chernSimonsFunctional_eq_one :
    ∃ V : OrientedVolume S3 s3Orientation, IsFlatField quatGaugeTrace.basis mcField ∧
      ((OrientedVolume.integral V fun x u v z ↦
      ((csForm quatGaugeTrace ⟨mcField, 0⟩ x u v z).re : ℂ)).re / (8 * π ^ 2)) = 1 :=
  ⟨roundVolume, isFlatField_mcField, chernSimonsFunctional_roundVolume_mcField⟩

/-- The Chern–Simons integral at the Maurer–Cartan field and the round volume
is `8π²`. -/
theorem integral_mcField_roundVolume :
    (roundVolume.integral fun x u v z ↦
      ((csForm quatGaugeTrace ⟨mcField, 0⟩ x u v z).re : ℂ)).re = 8 * π ^ 2 := by
  have h := chernSimonsFunctional_roundVolume_mcField
  rwa [div_eq_one_iff_eq (by positivity)] at h

/-- The value `1` fixes the factor: a real factor `c` in place of `1/8π²` gives the value `1`
at the Maurer–Cartan field exactly when `c = 1/8π²`. -/
theorem factor_mul_integral_mcField_eq_one_iff (c : ℝ) :
    c * (roundVolume.integral fun x u v z ↦
      ((csForm quatGaugeTrace ⟨mcField, 0⟩ x u v z).re : ℂ)).re = 1 ↔ c = 1 / (8 * π ^ 2) := by
  rw [integral_mcField_roundVolume, eq_div_iff (by positivity)]

/-- The value does not depend on the oriented volume: for every oriented volume of
`(S³, s3Orientation)`, the Chern–Simons functional of the Maurer–Cartan field is `1`
(`S³` is compact and its σ-algebra is the Borel one). -/
theorem chernSimonsFunctional_mcField_eq_one (V : OrientedVolume S3 s3Orientation) :
    ((OrientedVolume.integral V fun x u v z ↦
      ((csForm quatGaugeTrace ⟨mcField, 0⟩ x u v z).re : ℂ)).re / (8 * π ^ 2)) = 1 := by
  rw [VolumeIndep.chernSimonsFunctional_eq_of_volume_of_borel quatGaugeTrace V roundVolume]
  exact chernSimonsFunctional_roundVolume_mcField

end ChernSimons.FlatValuesS3
