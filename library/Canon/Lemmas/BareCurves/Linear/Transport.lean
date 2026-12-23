/-
Transport of tangent vectors from a curve with boundary on a threefold to nearby curves.
-/
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.Linear.Curve

/-!
# Transport to nearby curves

Operators along different curves are compared by carrying the tangent vectors of the target along
one curve to those along the other.

## Main definition

* `BareCurves.IsTransport`: transport from a curve to the nearby curves of a family.

This file contains definitions for lemmas only.
-/

open Manifold SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Near the points of `K` and for parameters `e` near `e₀`, the maps `Θ e p` carry the tangent
space of `X` at `y e₀ p` to that at `y e p`, with the inverse `Θ' e p`.  They are complex, depend
smoothly on `e` and `p`, are the identity for `e₀`, and keep the tangent planes of the surfaces and,
at the boundary, the tangent spaces of the threefold. -/
structure IsTransport (J' : P → EndoField E X) (i : M → X) (e₀ : P) (y : P → S → X) (K : Set S)
    (Θ Θ' : P → S → E →L[ℝ] E) : Prop where
  contMDiffAt : ∀ p ∈ K, ∀ᶠ r in 𝓝 (e₀, p), ∀ w : P × S → E,
    ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y e₀ q.2, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) r →
    ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q.1 q.2, Θ q.1 q.2 (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) r
  contMDiffAt_symm : ∀ p ∈ K, ∀ᶠ r in 𝓝 (e₀, p), ∀ w : P × S → E,
    ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q.1 q.2, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) r →
    ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y e₀ q.2, Θ' q.1 q.2 (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) r
  apply_self : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Θ e₀ q = ContinuousLinearMap.id ℝ E
  symm_apply : ∀ p ∈ K, ∀ᶠ q in 𝓝 (e₀, p), ∀ v,
    Θ' q.1 q.2 (Θ q.1 q.2 v) = v ∧ Θ q.1 q.2 (Θ' q.1 q.2 v) = v
  map_structure : ∀ p ∈ K, ∀ᶠ q in 𝓝 (e₀, p), ∀ v,
    Θ q.1 q.2 (structureAt (J' e₀) (y e₀ q.2) v) = structureAt (J' q.1) (y q.1 q.2) (Θ q.1 q.2 v)
  map_curveDeriv : ∀ p ∈ K, ∀ᶠ q in 𝓝 (e₀, p), ∀ a, ∃ b,
    Θ q.1 q.2 (curveDeriv (y e₀) q.2 a) = curveDeriv (y q.1) q.2 b
  map_threefoldDeriv : ∀ p ∈ K, ∀ᶠ q in 𝓝 (e₀, p), q.2 ∈ (𝓡∂ 2).boundary S → ∀ m v,
    i m = y e₀ q.2 → ∃ m' v', i m' = y q.1 q.2 ∧
      Θ q.1 q.2 (threefoldDeriv i m v) = threefoldDeriv i m' v'

/-- Transport over a part. -/
theorem IsTransport.mono {J' : P → EndoField E X} {i : M → X} {e₀ : P} {y : P → S → X}
    {K K' : Set S} {Θ Θ' : P → S → E →L[ℝ] E} (h : IsTransport J' i e₀ y K Θ Θ') (hK : K' ⊆ K) :
    IsTransport J' i e₀ y K' Θ Θ' :=
  ⟨fun p hp => h.1 p (hK hp), fun p hp => h.2 p (hK hp), fun p hp => h.3 p (hK hp),
    fun p hp => h.4 p (hK hp), fun p hp => h.5 p (hK hp), fun p hp => h.6 p (hK hp),
    fun p hp => h.7 p (hK hp)⟩

end BareCurves

end
