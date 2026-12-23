import Canon.Geometry.Manifold.ChernSimons.FlatValues.Widening.McIntegrand
import Canon.Geometry.Manifold.ChernSimons.FlatValues.Widening.S3Orient

open scoped Manifold ContDiff Real
open ThreeSphere

namespace ChernSimons.FlatValuesS3

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Chern–Simons functional of the Maurer–Cartan field, for the trace `quatGaugeTrace` and an
oriented volume of `(S³, s3Orientation)` whose volume form is `form x (J x)` on the standard
frame, is `μ(S³) / 2π²`. -/
theorem chernSimonsFunctional_mcField_eq (V : OrientedVolume S3 s3Orientation)
    (hν : ∀ x : S3, V.ν x (fun i ↦ EuclideanSpace.single i 1) =
      form (x : E4) (J x) (fun i ↦ EuclideanSpace.single i 1)) :
    ((OrientedVolume.integral V fun x u v z ↦
      ((csForm quatGaugeTrace ⟨mcField, 0⟩ x u v z).re : ℂ)).re / (8 * π ^ 2)) = (V.μ Set.univ).toReal / (2 * π ^ 2) := by
  have he : (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] :
      Fin 3 → E3) = fun i ↦ EuclideanSpace.single i 1 := by
    funext i; fin_cases i <;> rfl
  have hpt : ∀ x : S3, (V.ν x fun i ↦ EuclideanSpace.single i 1)⁻¹ •
      ((csForm quatGaugeTrace ⟨mcField, 0⟩ x (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)).re : ℂ) = (4 : ℂ) := by
    intro x
    have h0 : form (x : E4) (J x) (fun i ↦ EuclideanSpace.single i 1) ≠ 0 := by
      have := form_basis_ne_zero x e3Basis
      rwa [show (⇑e3Basis : Fin 3 → E3) = fun i ↦ EuclideanSpace.single i 1 by
        funext i; simp [e3Basis]] at this
    have hc : ((csForm quatGaugeTrace ⟨mcField, 0⟩ x (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)).re : ℂ) =
        ((4 * form (x : E4) (J x) (fun i ↦ EuclideanSpace.single i 1) : ℝ) : ℂ) := by
      have h := csForm_mcField_eq_form x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 2 1)
      rw [h, Complex.ofReal_re, he]
    refine (congrArg (fun t : ℂ ↦ (V.ν x fun i ↦ EuclideanSpace.single i 1)⁻¹ • t) hc).trans ?_
    rw [hν, Complex.real_smul]
    push_cast
    field_simp
    exact div_self (Complex.ofReal_ne_zero.mpr h0)
  unfold OrientedVolume.integral OrientedVolumeN.integral
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
    MeasureTheory.integral_const]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, MeasureTheory.measureReal_def]
  norm_num
  field_simp
  ring

end ChernSimons.FlatValuesS3
