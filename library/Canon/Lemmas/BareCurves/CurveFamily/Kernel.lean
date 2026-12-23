/-
The kernel of a linearised Cauchy-Riemann equation with parameters.
-/
import Canon.Lemmas.BareCurves.CurveFamily.Equation
import Canon.Lemmas.BareCurves.Linear.Realisation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Supplement

/-!
# Kernels of Cauchy-Riemann equations with parameters

## Main result

* `BareCurves.IsCurveFamily.exists_kernelBasis`: the solutions of the linearised equation have a
  finite basis.
-/

open SkeinCount
open scoped Manifold ContDiff

namespace BareCurves

variable {P S : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {n m : ℕ}
  {ρ : ℝ} {j : P × (Fin m → ℝ) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {J : P × (Fin m → ℝ) → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
  {b : P × (Fin m → ℝ) → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)}

/-- **The solutions of the linearised equation** have a finite basis. -/
theorem IsCurveFamily.exists_kernelBasis (h : IsCurveFamily ρ j J b) :
    ∃ (d : ℕ) (y₀ : Fin d → Fin m → ℝ) (z₀ : Fin d → realFunctions S n), ∀ (y : Fin m → ℝ),
      ∀ z ∈ realFunctions S n, (∀ p v, linearTerm b (0, y) z p v = 0) ↔
        ∃! c : Fin d → ℝ, y = ∑ i, c i • y₀ i ∧ z = ∑ i, c i • (z₀ i).1 := by
  obtain ⟨A, hA, g, hg⟩ := exists_linearTerm_eq h
  obtain ⟨d, y₀, z₀, hz₀, hker⟩ := (realisation S n).exists_kernelBasis (realises_operator ⟨A, hA⟩)
    (isFredholm_operator ⟨A, hA⟩) (ζ := fun i : Fin m => (g (0, Pi.single i 1)).1) fun i => (g _).2
  refine ⟨d, y₀, fun i => ⟨z₀ i, hz₀ i⟩, fun y z hz => ?_⟩
  have h1 : ((0 : P), y) = ∑ i, y i • (0, Pi.single i 1) := by
    refine Prod.ext (by simp [Prod.fst_sum]) (funext fun k => ?_)
    simp [Prod.snd_sum, Pi.single_apply]
  have h2 (p v) : linearTerm b (0, y) z p v =
      ((fun p => dbar z p + A p (z p)) + ∑ i, y i • (g (0, Pi.single i 1)).1) p v := by
    rw [(hg _ _ p v).1, h1, map_sum]
    simp only [map_smul]
    simp
  simp only [← hker y z hz, h2]
  exact ⟨fun h => funext fun p => ContinuousLinearMap.ext (h p),
    fun h p v => congrArg (fun f => f p v) h⟩

end BareCurves
