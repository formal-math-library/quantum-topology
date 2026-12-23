/-
Definitions and first lemmas: a criterion for normal discs in charts.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Nearby.NormalBox

/-!
# A criterion for normal discs in charts: definitions and first lemmas

## Main definitions

* `EmbeddedContact.frameInChart x₀ α J e z`: the multiples of the frame, in the chart at `x₀`.
-/

open Complex FarFloer.Taubes Filter Manifold Metric Set
open scoped ComplexConjugate ContDiff Manifold Topology

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace EmbeddedContact

section Moves

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative at `(ζ, w)` of the map `(h + (W w).1, N (V, (W w).2))` for functions `h`, `V` and
`W` of `ζ`, where `A` is the derivative of `(h, V)` together with `W`, and `W'` that of `W`. -/
def moveDeriv (N : F × F → F) (V : F) (A : ℂ × ℂ →L[ℝ] ℝ × F)
    (W' : ℂ →L[ℝ] ℂ →L[ℝ] ℝ × F) (w : ℂ) : ℂ × ℂ →L[ℝ] ℝ × F :=
  let S := (ContinuousLinearMap.apply ℝ (ℝ × F) w).comp (W'.comp (.fst ℝ ℂ ℂ))
  (ContinuousLinearMap.inl ℝ ℝ F).comp ((ContinuousLinearMap.fst ℝ ℝ F).comp (A + S)) +
    (ContinuousLinearMap.inr ℝ ℝ F).comp ((fderiv ℝ N (V, (A (0, w)).2)).comp
      ((ContinuousLinearMap.inl ℝ F F).comp ((ContinuousLinearMap.snd ℝ ℝ F).comp
        (A.comp ((ContinuousLinearMap.inl ℝ ℂ ℂ).comp (.fst ℝ ℂ ℂ)))) +
      (ContinuousLinearMap.inr ℝ F F).comp ((ContinuousLinearMap.snd ℝ ℝ F).comp
        (A.comp ((ContinuousLinearMap.inr ℝ ℂ ℂ).comp (.snd ℝ ℂ ℂ)) + S))))

end Moves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {x₀ : M} {E : TangentBundle (𝓡 3) M → M}

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Parametrisation M}
  {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ}

variable (α J e x₀) in
/-- The multiples of the frame at `z`, in the chart at `x₀`. -/
def frameInChart (z : v.Domain) : ℂ →L[ℝ] ℝ × Space :=
  (lineChange (v.map z).2 x₀ (v.map z).2).comp (complexLine α J (v.map z).2 (e z))

end EmbeddedContact
