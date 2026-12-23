/-
Manifolds with a Lagrangian, embedded in a vector space.
-/
import Canon.Lemmas.BareCurves.EmbeddedRetract
import Canon.Lemmas.BareCurves.Value.AreaClass
import Canon.Lemmas.BareCurves.Value.EmptyCurve

/-!
# Areas and classes in embedded manifolds

A manifold that is embedded in a vector space is a smooth retract of an open set there, and so is a
Lagrangian of it.  Therefore the area of a curve with boundary on the Lagrangian depends on its
class only.

## Main results

* `BareCurves.isSmoothRetract_of_isSmoothEmbedding`
* `BareCurves.isSmoothRetract_of_isLagrangianEmbedding`
* `BareCurves.area_eq_of_isSmoothEmbedding`
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {i : M → X}

/-- **Lagrangians in embedded manifolds are smooth retracts** of open sets. -/
theorem isSmoothRetract_of_isLagrangianEmbedding [Nonempty M]
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) :
    IsSmoothRetract (𝓡 3) M :=
  isSmoothRetract_of_isEmbeddedSubmanifold (w := w ∘ i)
    ⟨hw.isEmbedding.comp hi.1.isEmbedding, hw.contMDiff.comp hi.1.contMDiff, fun m => by
      rw [mfderiv_comp m (hw.contMDiff.mdifferentiableAt (by simp))
        (hi.1.contMDiff.mdifferentiableAt (by simp))]
      exact (hw.isImmersion.injective_mfderiv (by simp) _).comp (hi.1.injective_mfderiv m)⟩

variable (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)

include hw

/-- **Embedded manifolds are smooth retracts** of open sets. -/
theorem isSmoothRetract_of_isSmoothEmbedding [Nonempty X] : IsSmoothRetract 𝓘(ℝ, E) X :=
  isSmoothRetract_of_isEmbeddedSubmanifold (w := w)
    ⟨hw.isEmbedding, hw.contMDiff, hw.isImmersion.injective_mfderiv (by simp)⟩

/-- **Curves of one class have one area** in an embedded manifold. -/
theorem area_eq_of_isSmoothEmbedding (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    {u v : BareMap (range i)} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) {A} (h : HasClass (range i) u.toFun A)
    (h' : HasClass (range i) v.toFun A) : area u σ = area v σ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have := Function.isEmpty u.toFun
    have := Function.isEmpty v.toFun
    rw [area_of_isEmpty, area_of_isEmpty]
  · exact area_eq_of_hasClass_of_nonempty (isSmoothRetract_of_isSmoothEmbedding hw)
      (fun _ => isSmoothRetract_of_isLagrangianEmbedding hw hi) hi hu hv h h'

end BareCurves
