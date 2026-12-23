import Canon.Geometry.Manifold.ChernSimons.Action

open scoped Manifold ContDiff

namespace ChernSimons.FurtherChecks

/-- `ChernSimons.GaugeField` carries no regularity: on `ℝ³ = EuclideanSpace ℝ (Fin 3)` with one
generator, the field whose real part `w` is `dx⁰` at the origin and `0` elsewhere, and whose
imaginary part `e` is zero, is a `GaugeField` that is not `GaugeField.IsSmooth` (its real part
is not even continuous on the tangent bundle). Smoothness is the separate predicate
`GaugeField.IsSmooth`, not a field of the structure.
See more: gukov-a-polynomial, Eq. (1.5).
Catalogue: qt-con-vielbein-spin-connection-decomposition-of-the-complex-chern. -/
theorem exists_gaugeField_not_isSmooth :
    ∃ A : ChernSimons.GaugeField (Fin 1) (EuclideanSpace ℝ (Fin 3)), ¬ A.IsSmooth := by
  classical
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ ↦ EuclideanSpace.proj (0 : Fin 3)
  refine ⟨{ re := fun x ↦ if x = 0 then L else 0, im := fun _ ↦ 0 }, fun h ↦ ?_⟩
  have hc := h.contMDiff_re.continuous
  let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let s : EuclideanSpace ℝ (Fin 3) → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    fun x ↦ (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm (x, v₀)
  have hs : Continuous s :=
    (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hf : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ if x = 0 then (1 : ℝ) else 0 := by
    have := (continuous_apply (0 : Fin 1)).comp (hc.comp hs)
    convert this using 1
    funext x
    change (if x = 0 then (1 : ℝ) else 0) = (if x = 0 then L else 0) v₀ 0
    by_cases hx : x = 0 <;> simp [v₀, L, hx]
  have hopen : IsOpen ({0} : Set (EuclideanSpace ℝ (Fin 3))) := by
    have := hf.isOpen_preimage _ (isOpen_Ioi (a := (1 / 2 : ℝ)))
    convert this using 1
    ext x
    by_cases hx : x = 0 <;> norm_num [hx]
  exact not_isOpen_singleton (0 : EuclideanSpace ℝ (Fin 3)) hopen

end ChernSimons.FurtherChecks
