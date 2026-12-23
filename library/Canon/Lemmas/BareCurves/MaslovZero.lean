/-
Lemmas only: Lagrangians with a real volume form have Maslov class zero.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count
import Canon.Lemmas.BareCurves.GenericPath

/-!
# Lagrangians of Maslov class zero

## Main result

* `BareCurves.IsRealVolumeForm.isMaslovZero`: Lagrangians with a real volume form.
-/

open Manifold SkeinCount
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} {F : Set ℂ} {i : thickening F → X}

/-- **A Lagrangian with a real volume form** has Maslov class zero. -/
theorem IsRealVolumeForm.isMaslovZero {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (h : IsRealVolumeForm J i Ω) (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) :
    IsMaslovZero σ J i :=
  ⟨hσ, hi, Ω, ⟨h.contMDiff, h.map_structure, h.ne_zero⟩, 0, continuous_zero, fun m v => by
    simpa using h.im_eq_zero m v⟩

end BareCurves
