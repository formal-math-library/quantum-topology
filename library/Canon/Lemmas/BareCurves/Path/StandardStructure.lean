/-
The complex structure of the resolved conifold for moving embeddings.
-/
import Canon.Lemmas.BareCurves.ConifoldPath

/-!
# The complex structure for moving embeddings

The resolved conifold has a complex structure, and so has each manifold that is embedded onto it. We
show that this structure depends smoothly on the embedding.

## Main result

* `BareCurves.exists_isSmoothFamily`: the complex structures for a smooth family of embeddings.
-/

open ConifoldTransition Manifold Set SkeinCount
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **The complex structure of the resolved conifold**, for moving embeddings. -/
theorem exists_isSmoothFamily {e : ℝ → X → Coord}
    (he : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Coord) ∞ fun q : ℝ × X => e q.1 q.2)
    (he' : ∀ t, IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ (e t) ∧ range (e t) = resolvedConifold) :
    ∃ J : ℝ → EndoField E X, (∀ t, IsSmoothFamily J t) ∧ ∀ t, IsStandard (e t) (J t) := by
  choose J hJ hJ' using fun t => exists_isAlmostComplexStructure (he' t).1 (he' t).2
    (A := complexLinear) (fun y _ => contDiff_complexLinear.contDiffAt)
    (fun y v hv => complexStructure_mem_tangent hv) fun y v hv => complexLinear_complexLinear hv
  exact ⟨J, fun t => ⟨univ, Filter.univ_mem, fun t _ => hJ t,
    (contMDiff_endomorphismField_family he
      (fun t => (he' t).1.isImmersion.injective_mfderiv (by simp))
      (contDiff_complexLinear.contMDiff.comp he) hJ').contMDiffOn⟩, hJ'⟩

end BareCurves
