import Canon.Geometry.Manifold.ChernSimons.FlatValues

open scoped Manifold ContDiff

namespace ChernSimons.FlatValuesS3

variable {𝔥 J : Type*}
  [LieRing 𝔥] [LieAlgebra ℝ 𝔥]
  [Fintype J]

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
  [MeasurableSpace X]
  {ori : HQFT.ManifoldOrientation (𝓡 3) X}

/-- The classes in `ℝ/ℤ` taken by `r` times the Chern–Simons functional as the field runs over
the flat ones. This is `flatValues` with its normalisation `1/8π²` replaced by `r/8π²`. -/
def scaledFlatValues (r : ℝ) (κ : GaugeTrace 𝔥 J)
    (vol : OrientedVolume X ori) : Set (AddCircle (1 : ℝ)) :=
  {θ | ∃ A : ∀ x : X, TangentSpace (𝓡 3) x →L[ℝ] (J → ℝ),
    IsFlatField κ.basis A ∧
      ((r * ((OrientedVolume.integral vol fun x u v w ↦
        ((csForm κ ⟨A, 0⟩ x u v w).re : ℂ)).re / (8 * Real.pi ^ 2)) : ℝ) :
          AddCircle (1 : ℝ)) = θ}

omit [MeasurableSpace X] in
/-- Flatness of the zero field: it is smooth, being constant, and its curvature vanishes. -/
theorem isFlatField_zero' (β : Module.Basis J ℝ 𝔥) :
    IsFlatField β (fun _ : X ↦ 0) := by
  -- the exterior derivative of the zero form vanishes, since it is zero in every chart
  have closed : ∀ (x : X) (u v : TangentSpace (𝓡 3) x),
      dForm (ι := J) (fun _ : X ↦ 0) x u v = 0 := by
    intro x u v
    have local_zero : ∀ y, ContinuousAlternatingMap.ofSubsingleton ℝ
        (EuclideanSpace ℝ (Fin 3)) (J → ℝ) (0 : Fin 1)
        ((0 : TangentSpace (𝓡 3) ((extChartAt (𝓡 3) x).symm y) →L[ℝ] (J → ℝ)) ∘L
          mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y) = 0 := by
      intro y
      ext h
      rfl
    unfold dForm
    simp only [local_zero, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      fderiv_const_apply]
    simp
  have value : ∀ (x : X) (u : TangentSpace (𝓡 3) x) (j : J),
      (0 : TangentSpace (𝓡 3) x →L[ℝ] (J → ℝ)) u j = 0 := by
    intro x u j
    rfl
  refine ⟨?_, ?_⟩
  · show ContMDiff (𝓡 3).tangent 𝓘(ℝ, J → ℝ) ∞ fun _ : TangentBundle (𝓡 3) X ↦ (0 : J → ℝ)
    exact contMDiff_const
  · intro x u v
    funext j
    simp [fieldCurvature, closed, value]

/-- At the zero field the Chern–Simons functional takes the value `0`. -/
theorem chernSimonsFunctional_zero' (κ : GaugeTrace 𝔥 J)
    (vol : OrientedVolume X ori) :
    ((OrientedVolume.integral vol fun x a b c ↦
      ((csForm κ ⟨(fun _ ↦ 0), 0⟩ x a b c).re : ℂ)).re /
        (8 * Real.pi ^ 2)) = 0 := by
  -- it is enough that the integrand is identically zero
  suffices vanish : (fun (x : X) (u v w : TangentSpace (𝓡 3) x) ↦
      ((csForm κ ⟨fun _ : X ↦ 0, 0⟩ x u v w).re : ℂ)) = fun _ _ _ _ ↦ 0 by
    rw [vanish]
    unfold OrientedVolume.integral
    unfold OrientedVolumeN.integral
    simp
  have closed : ∀ (x : X) (u v : TangentSpace (𝓡 3) x),
      dForm (ι := J) (fun _ : X ↦ 0) x u v = 0 := by
    intro x u v
    have local_zero : ∀ y, ContinuousAlternatingMap.ofSubsingleton ℝ
        (EuclideanSpace ℝ (Fin 3)) (J → ℝ) (0 : Fin 1)
        ((0 : TangentSpace (𝓡 3) ((extChartAt (𝓡 3) x).symm y) →L[ℝ] (J → ℝ)) ∘L
          mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y) = 0 := by
      intro y
      ext h
      rfl
    unfold dForm
    simp only [local_zero, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      fderiv_const_apply]
    simp
  have value : ∀ (x : X) (u : TangentSpace (𝓡 3) x) (j : J),
      (0 : TangentSpace (𝓡 3) x →L[ℝ] (J → ℝ)) u j = 0 := by
    intro x u j
    rfl
  funext x u v w
  -- the same vanishing, with the zero field written as the zero of the function space
  have closed' : ∀ (v w : TangentSpace (𝓡 3) x),
      dForm (0 : ∀ y : X, TangentSpace (𝓡 3) y →L[ℝ] (J → ℝ)) x v w = 0 := closed x
  simp [csForm, GaugeField.coeff, value, closed, closed']

end ChernSimons.FlatValuesS3
