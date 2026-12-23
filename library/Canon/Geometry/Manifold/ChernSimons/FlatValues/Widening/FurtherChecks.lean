import Canon.Geometry.Manifold.ChernSimons.FlatValues
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
open scoped Manifold ContDiff

namespace ChernSimons.FlatValuesTest

open ChernSimons

section Signs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] {o : HQFT.ManifoldOrientation (𝓡 3) M}

/-- The forms of two oriented volumes of the same orientation have the same sign on the standard
frame at every point: both signs are that of the orientation. This is the first step of the
independence of `flatValues` from the oriented volume.
Catalogue: qt-con-chern-simons-values-of-flat-connections. -/
theorem orientedVolume_ν_mul_pos (V V' : OrientedVolume M o) (x : M) :
    0 < V.ν x (fun i ↦ EuclideanSpace.single i 1) *
      V'.ν x (fun i ↦ EuclideanSpace.single i 1) := by
  have h := V.pos x
  have h' := V'.pos x
  have hs : ((o.sign x : ℤ) : ℝ) * ((o.sign x : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have e : (((o.sign x : ℤ) : ℝ) * V.ν x (fun i ↦ EuclideanSpace.single i 1)) *
      (((o.sign x : ℤ) : ℝ) * V'.ν x (fun i ↦ EuclideanSpace.single i 1)) =
      V.ν x (fun i ↦ EuclideanSpace.single i 1) * V'.ν x (fun i ↦ EuclideanSpace.single i 1) := by
    linear_combination (V.ν x (fun i ↦ EuclideanSpace.single i 1) *
      V'.ν x (fun i ↦ EuclideanSpace.single i 1)) * hs
  rw [← e]
  exact mul_pos h h'

/-- The form of an oriented volume, divided by its absolute value, is the sign of the orientation:
`|ν_x(e)| · ν_x(e)⁻¹ = sign_o(x)` on the standard frame `e`.
Catalogue: qt-con-chern-simons-values-of-flat-connections. -/
theorem orientedVolume_abs_mul_inv (V : OrientedVolume M o) (x : M) :
    |V.ν x (fun i ↦ EuclideanSpace.single i 1)| * (V.ν x (fun i ↦ EuclideanSpace.single i 1))⁻¹ =
      ((o.sign x : ℤ) : ℝ) := by
  have h := V.pos x
  rcases Int.units_eq_one_or (o.sign x) with hs | hs
  · rw [hs] at h ⊢
    simp only [Units.val_one, Int.cast_one, one_mul] at h ⊢
    rw [abs_of_pos h, mul_inv_cancel₀ h.ne']
  · rw [hs] at h ⊢
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      neg_pos] at h ⊢
    rw [abs_of_neg h, neg_mul, mul_inv_cancel₀ h.ne]

end Signs

/-- The change of frame for a top form on the model: on the image `T e` of the standard frame `e`
under a linear map `T`, a top form takes `det T` times its value on `e`. With it the ratio of two
oriented volumes' forms does not depend on the frame in which both are read.
Catalogue: qt-con-chern-simons-values-of-flat-connections. -/
theorem alternating_apply_comp_std
    (ν : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ)
    (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ν (fun i ↦ T (EuclideanSpace.single i 1)) =
      LinearMap.det (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) *
        ν (fun i ↦ EuclideanSpace.single i 1) := by
  have hb : (fun i ↦ EuclideanSpace.single i (1 : ℝ)) =
      ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext i
    simp
  have h := ν.toAlternatingMap.eq_smul_basis_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h1 := congrArg (fun g ↦ g ((T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘
    ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)) h
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Module.Basis.det_comp,
    Module.Basis.det_self, mul_one] at h1
  have hT : (fun i ↦ T (EuclideanSpace.single i (1 : ℝ))) =
      (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘
        ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext i
    simp
  rw [hT, hb, mul_comm]
  exact h1

section Model

variable {o : HQFT.ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}

/-- On the model `ℝ³` the change of tangent coordinates between any two points is the identity:
the only chart is the identity. -/
theorem tangentCoordChange_model (x y : EuclideanSpace ℝ (Fin 3)) :
    tangentCoordChange (𝓡 3) x y y = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [tangentCoordChange_def]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.id_comp, id_eq, (𝓡 3).range_eq_univ, fderivWithin_univ, fderiv_id]

/-- On the model `ℝ³` the chart coefficient of the form of an oriented volume at `y` is its value
on the standard frame at `y`. -/
theorem orientedVolume_coeff_model (V : OrientedVolume (EuclideanSpace ℝ (Fin 3)) o)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    V.ν ((extChartAt (𝓡 3) x).symm y) (fun i ↦ tangentCoordChange (𝓡 3) x
      ((extChartAt (𝓡 3) x).symm y) ((extChartAt (𝓡 3) x).symm y) (EuclideanSpace.single i 1)) =
        V.ν y fun i ↦ EuclideanSpace.single i 1 := by
  have key : ∀ z : EuclideanSpace ℝ (Fin 3), z = y →
      V.ν z (fun i ↦ tangentCoordChange (𝓡 3) x z z (EuclideanSpace.single i 1)) =
        V.ν y fun i ↦ EuclideanSpace.single i 1 := by
    intro z hz
    subst hz
    simp only [tangentCoordChange_model, ContinuousLinearMap.id_apply]
  exact key _ (by simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, id_eq])

/-- On the model `ℝ³` the density `y ↦ ν_y(e)` of an oriented volume is continuous. -/
theorem orientedVolume_continuous_model (V : OrientedVolume (EuclideanSpace ℝ (Fin 3)) o) :
    Continuous fun y ↦ V.ν y fun i ↦ EuclideanSpace.single i 1 := by
  have h := V.continuousOn_chart 0
  rw [show (extChartAt (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3))).target = Set.univ by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target]] at h
  exact (continuousOn_univ.mp h).congr fun y ↦ orientedVolume_coeff_model V 0 y

/-- On the model `ℝ³` the measure of an oriented volume is Lebesgue measure with the density
`|ν(e)|`. -/
theorem orientedVolume_μ_model (V : OrientedVolume (EuclideanSpace ℝ (Fin 3)) o) :
    V.μ = (volume : Measure (EuclideanSpace ℝ (Fin 3))).withDensity fun y ↦
      ENNReal.ofReal |V.ν y fun i ↦ EuclideanSpace.single i 1| := by
  have hmap : (V.μ.restrict (chartAt (EuclideanSpace ℝ (Fin 3))
      (0 : EuclideanSpace ℝ (Fin 3))).source).map (extChartAt (𝓡 3) 0) = V.μ := by
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv,
      PartialEquiv.refl_source, Measure.restrict_univ, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Measure.map_id]
  have h := hmap.symm.trans (V.map_chart 0)
  rw [show (extChartAt (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3))).target = Set.univ by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target],
    Measure.restrict_univ] at h
  rw [h]
  refine congrArg (Measure.withDensity volume) (funext fun y ↦ ?_)
  rw [orientedVolume_coeff_model V 0 y]

/-- On the model `ℝ³` the integral of a top form against an oriented volume is the Lebesgue
integral of the sign of the orientation times the form on the standard frame: it does not depend
on the oriented volume.
Catalogue: qt-con-chern-simons-values-of-flat-connections. -/
theorem orientedVolume_integral_model {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : OrientedVolume (EuclideanSpace ℝ (Fin 3)) o)
    (f : ∀ x : EuclideanSpace ℝ (Fin 3), (Fin 3 → TangentSpace (𝓡 3) x) → E) :
    OrientedVolumeN.integral V f =
      ∫ x, ((o.sign x : ℤ) : ℝ) • f x (fun i ↦ EuclideanSpace.single i 1) := by
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal |V.ν y fun i ↦ EuclideanSpace.single i 1| :=
    (ENNReal.continuous_ofReal.comp
      (continuous_abs.comp (orientedVolume_continuous_model V))).measurable
  unfold OrientedVolumeN.integral
  rw [orientedVolume_μ_model V,
    integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine congrArg (fun g : EuclideanSpace ℝ (Fin 3) → E ↦ ∫ x, g x) (funext fun x ↦ ?_)
  rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_smul, orientedVolume_abs_mul_inv V x]

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]

/-- Catalogue: qt-con-chern-simons-values-of-flat-connections. -/
theorem chernSimonsFunctional_eq_of_volume_model (tr : GaugeTrace 𝔤 ι)
    (V V' : OrientedVolume (EuclideanSpace ℝ (Fin 3)) o)
    (A : ∀ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) :
    ((OrientedVolume.integral V fun x u v z ↦
      ((csForm tr ⟨A, 0⟩ x u v z).re : ℂ)).re / (8 * Real.pi ^ 2)) = ((OrientedVolume.integral V' fun x u v z ↦
      ((csForm tr ⟨A, 0⟩ x u v z).re : ℂ)).re / (8 * Real.pi ^ 2)) := by
  unfold OrientedVolume.integral
  rw [orientedVolume_integral_model (E := ℂ) V, orientedVolume_integral_model (E := ℂ) V']

end Model

end ChernSimons.FlatValuesTest
