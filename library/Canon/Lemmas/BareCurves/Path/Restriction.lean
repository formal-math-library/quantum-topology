/-
Closed forms on the resolved conifold as symplectic forms.
-/
import Canon.Lemmas.BareCurves.ConifoldPath

/-!
# Symplectic forms of the resolved conifold

A closed two-form near the resolved conifold that is nondegenerate on its tangent spaces restricts
to a symplectic form of each embedded copy.

## Main result

* `BareCurves.exists_isRestriction`
-/

open ConifoldTransition Manifold Set SkeinCount
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **A closed form that is nondegenerate on the resolved conifold gives a symplectic form** of an
embedded copy. -/
theorem exists_isRestriction {β : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ∀ x ∈ resolvedConifold, ContDiffAt ℝ ∞ β x ∧ ∀ u ∈ resolvedConifoldTangent x,
      ∀ v ∈ resolvedConifoldTangent x, ∀ w ∈ resolvedConifoldTangent x,
        _root_.extDeriv β x ![u, v, w] = 0)
    (hβ0 : ∀ x ∈ resolvedConifold, ∀ v ∈ resolvedConifoldTangent x,
      (∀ w ∈ resolvedConifoldTangent x, β x ![v, w] = 0) → v = 0) {e : X → Coord}
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold) :
    ∃ σ : SymplecticForm 𝓘(ℝ, E) X, IsRestriction e σ β := by
  have hm : ∀ x, e x ∈ resolvedConifold := fun x => hr ▸ mem_range_self x
  have hs : ∀ x, ContDiffWithinAt ℝ ∞ (formInChartB 𝓘(ℝ, Coord) (e x) β) (range 𝓘(ℝ, Coord))
      (extChartAt 𝓘(ℝ, Coord) (e x) (e x)) := fun x =>
    (hβ _ (hm x)).1.contDiffWithinAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (congrFun (formInChart_modelSpace 𝓘(ℝ, Coord) (e x) β)))
      (congrFun (formInChart_modelSpace 𝓘(ℝ, Coord) (e x) β) _)
  have hpair : ∀ x v w, pullback 𝓘(ℝ, E) 𝓘(ℝ, Coord) e β x ![v, w] =
      β (e x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w] :=
    fun x v w => congrArg (β (e x)) (funext fun i => by fin_cases i <;> rfl)
  have hc : Manifold.extDeriv 𝓘(ℝ, E) (pullback 𝓘(ℝ, E) 𝓘(ℝ, Coord) e β) = 0 := by
    funext x
    rw [extDeriv_pullback_apply (Filter.Eventually.of_forall fun y => he.contMDiff y)
      ((hs x).differentiableWithinAt (by simp)), extDeriv_self]
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : ∀ i, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (v i) ∈ resolvedConifoldTangent (e x) :=
      fun i => (range_mfderiv_eq he hr x).le (mem_range_self _)
    refine Eq.trans ?_ ((hβ (e x) (hm x)).2 _ (hv 0) _ (hv 1) _ (hv 2))
    exact congrArg (_root_.extDeriv β (e x)) (funext fun i => by fin_cases i <;> rfl)
  obtain ⟨σ, hσ⟩ := exists_symplecticForm (isSmoothForm_of_forall_contDiffWithinAt fun x =>
    contDiffWithinAt_formInChart_pullback (Filter.Eventually.of_forall fun y => he.contMDiff y)
      (hs x)) hc fun x v hv => by
    refine he.isImmersion.injective_mfderiv (by simp) x ((hβ0 _ (hm x) _
      ((range_mfderiv_eq he hr x).le (mem_range_self v)) fun w hw => ?_).trans (map_zero _).symm)
    obtain ⟨w, rfl⟩ := (range_mfderiv_eq he hr x).ge hw
    exact (hpair x v w).symm.trans (hv w)
  exact ⟨σ, fun x v w => by rw [hσ]; exact hpair x v w⟩

end BareCurves
