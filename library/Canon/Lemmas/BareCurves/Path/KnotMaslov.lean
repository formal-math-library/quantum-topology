/-
Lemmas only: the Lagrangian of a knot has Maslov class zero.
-/
import Canon.Lemmas.BareCurves.MaslovZero
import Canon.Lemmas.BareCurves.Path.PathVolume
import Canon.Lemmas.BareCurves.Path.StandardPath
import Canon.Lemmas.BareCurves.Path.StandardVolume

/-!
# The Maslov class of the Lagrangian of a knot

A volume form for the complex structure of the resolved conifold that is real on the Lagrangian
moves with the structure, so there is one for every almost complex structure for which curves are
counted.

## Main result

* `BareCurves.isMaslovZero_of_isKnotLagrangian`: the Lagrangian of a knot has Maslov class zero.
-/

open Manifold FurtherProofs.OoguriVafa Set SkeinCount
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {J : EndoField E X}
  {i : thickening Homfly.Annulus.region → X} {γ w : ℝ → EuclideanSpace ℝ (Fin 4)}
  {β : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {e : X → Coord} {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **The Lagrangian of a knot has Maslov class zero.** -/
theorem isMaslovZero_of_isKnotLagrangian (he : IsResolvedConifold β e σ)
    (hi : IsKnotLagrangian β γ w (e ∘ i)) (hJ : IsConifoldStructure e σ J) :
    IsMaslovZero σ J i := by
  have := he.isSmoothEmbedding.isEmbedding.t2Space
  have := he.isSmoothEmbedding.isEmbedding.secondCountableTopology
  obtain ⟨J', rfl, hJ1, hp⟩ := exists_isLagrangianPath_standard he hi hJ
  obtain ⟨Ω₀, hΩ₀⟩ := exists_isRealVolumeForm_standard he.isSmoothEmbedding he.range_eq hi hJ1
  obtain ⟨Ω, -, hΩ⟩ := exists_isRealVolumeForm hp.isSmoothFamily hp.isTamed hp.isLagrangianEmbedding
    (isSmoothEmbedding_of_isKnotLagrangian he hi).2.1 hΩ₀
  exact (hΩ 0).isMaslovZero hJ.isTamed (isLagrangianEmbedding_of_isKnotLagrangian he hi)

end BareCurves
