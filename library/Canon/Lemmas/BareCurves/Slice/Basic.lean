/-
Lemmas only: families of complex structures that contain all near surfaces once.
-/
import Canon.Lemmas.BareCurves.Linear.TangentFields

/-!
# Slices of complex structures

The surfaces near a compact surface with boundary are, up to isomorphism, a family with finitely
many parameters.  When the isomorphisms are given at enough points, both the parameters and the
isomorphism are unique.

## Main definitions

* `BareCurves.Straightens`: maps to surfaces that carry a complex structure to the one of the
  surface.
* `BareCurves.IsSlice`: such families.

This file contains definitions for lemmas only.
-/

open Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

open BorderedRiemannSurface (IsHolomorphic)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The map `θ` carries the complex structure `j` to the one of the surface `T`. -/
def Straightens {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
    (j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (θ : S → T) : Prop :=
  ∀ p b, mfderiv (𝓡∂ 2) (𝓡∂ 2) θ p (j p b) = turn (mfderiv (𝓡∂ 2) (𝓡∂ 2) θ p b)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [IsManifold (𝓡∂ 2) ∞ S]

/-- **A slice**: complex structures `j m` of the surface `S` such that each surface near one of them
is isomorphic to exactly one of them by exactly one map near the identity with given values on
`Q`. -/
structure IsSlice (Q : Set S) (r : ℝ)
    (j : V → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) : Prop where
  pos : 0 < r
  apply_zero : ∀ p, j 0 p = turn
  contMDiffOn : ContMDiffOn (𝓘(ℝ, V).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
    (fun x : V × TangentBundle (𝓡∂ 2) S =>
      (⟨x.2.1, j x.1 x.2.1 x.2.2⟩ : TangentBundle (𝓡∂ 2) S)) (ball 0 r ×ˢ univ)
  exists_surface : ∀ m ∈ ball (0 : V) r, ∃ (T : Type) (_ : TopologicalSpace T)
    (_ : ChartedSpace (EuclideanHalfSpace 2) T) (_ : BorderedRiemannSurface T)
    (θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T), Straightens (j m) θ
  /-- Each change `β` of the complex structure is the sum of a change in the slice and of one by a
  vector field that vanishes on `Q`, in exactly one way. -/
  existsUnique_tangent : ∀ m ∈ ball (0 : V) r, ∀ {T : Type} [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T]
    (θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T), Straightens (j m) θ →
      ∀ β : T → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ (fun b : TangentBundle (𝓡∂ 2) T =>
          (⟨b.1, β b.1 b.2⟩ : TangentBundle (𝓡∂ 2) T)) →
        (∀ q b, β q (turn b) = -turn (β q b)) →
          ∃! x : V × (T → EuclideanSpace ℝ (Fin 2)),
            ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
              (fun q => (⟨q, x.2 q⟩ : TangentBundle (𝓡∂ 2) T)) ∧
            (∀ q ∈ (𝓡∂ 2).boundary T, x.2 q 0 = 0) ∧ (∀ p ∈ Q, x.2 (θ p) = 0) ∧
            ∀ p b, let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
                mfderiv (𝓡∂ 2) (𝓡∂ 2) θ p
              fieldEquation x.2 (θ p) (d b) + turn (d (fderiv ℝ (fun m => j m p b) m x.1)) =
                β (θ p) (d b)
  /-- A surface `T` that is `T₀` off a small neighbourhood of a finite set `A` is in the slice. -/
  exists_map : ∀ m₀ ∈ ball (0 : V) r, ∀ {T₀ : Type} [TopologicalSpace T₀]
    [ChartedSpace (EuclideanHalfSpace 2) T₀] [BorderedRiemannSurface T₀]
    (θ₀ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T₀), Straightens (j m₀) θ₀ → ∀ O ∈ 𝓝 m₀, ∀ A : Set T₀, A.Finite →
      ∀ D ∈ 𝓝ˢ (diagonal S), ∃ W : Set T₀, IsOpen W ∧ A ⊆ W ∧ ∃ D' ∈ 𝓝ˢ (diagonal S),
        ∀ {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
          [BorderedRiemannSurface T] (ψ : T₀ ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (s : S → T),
          (∃ N : Opens T₀, Wᶜ ⊆ N ∧ IsHolomorphic fun p : N => ψ p) →
          (∀ q ∈ Q, (q, θ₀.symm (ψ.symm (s q))) ∈ D') →
          ∃ m ∈ O, ∃ e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T, Straightens (j m) e ∧ (∀ q ∈ Q, e q = s q) ∧
            ∀ p, (p, θ₀.symm (ψ.symm (e p))) ∈ D
  /-- Different structures of the slice are not isomorphic near the identity. -/
  eq_of_map : ∃ D ∈ 𝓝ˢ (diagonal S), ∀ m ∈ ball (0 : V) r, ∀ m' ∈ ball (0 : V) r,
    ∀ g : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S,
      (∀ p b, mfderiv (𝓡∂ 2) (𝓡∂ 2) g p (j m p b) = j m' (g p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) g p b)) →
      (∀ q ∈ Q, g q = q) → (∀ p, (p, g p) ∈ D) → m = m' ∧ ⇑g = id

end BareCurves
