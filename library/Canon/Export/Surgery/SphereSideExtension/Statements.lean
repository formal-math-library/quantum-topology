/-
Extension of surface diffeomorphisms over sides of surfaces in the 3-sphere.
-/
import Canon.Manifold.BicollarSide
import Canon.Surface.MaximalCutSystem
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.Homotopy.Contractible

/-!
# Extending diffeomorphisms over sides

The surfaces are given by smooth bicollars in the 3-sphere, each bounding a region on its negative
side.
-/

open scoped Manifold ContDiff
open Metric Function

namespace Export

/-- Let `C`, `C'` be smooth bicollars of closed connected surfaces `S`, `S'` in the 3-sphere,
bounding open regions `V`, `V'`, and `α : S → S'` a diffeomorphism.  Let the smooth circles
`γ i` be a maximal cut system of `S`, each null-homotopic in the closure of `V`, with images
under `α` null-homotopic in the closure of `V'`.  Then a diffeomorphism `Ψ` of an open
neighbourhood of the closure of `V` onto its image carries the closure of `V` onto that of `V'`
and satisfies `Ψ (C (p, t)) = C' (α p, t)` for all small `t`, so that it extends `α`.

Catalogue: qt-thm-w-export-exists-extension-sphere
Convention: each region is the negative side of its bicollar, the same sign for both, without which the equation on the collars is false; maximal means that the complement of the curves is connected and no further disjoint smooth circle keeps it so. -/
theorem exists_extension_sphere
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {S' : Type} [TopologicalSpace S'] [T2Space S'] [CompactSpace S'] [ConnectedSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
    (C : S × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (C' : S' × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (V V' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hC : Manifold.IsBicollarBounding (𝓡 2) (𝓡 3) C V)
    (hC' : Manifold.IsBicollarBounding (𝓡 2) (𝓡 3) C' V')
    (α : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S') {g : ℕ} (γ : Fin g → Circle → S)
    (hγ : Surface.IsMaximalCutSystem (𝓡 2) γ)
    (hnull : ∀ i, ∃ f : C(Circle, closure V), (∀ z, (f z).1 = C (γ i z, 0)) ∧ f.Nullhomotopic)
    (hnull' : ∀ i, ∃ f : C(Circle, closure V'),
      (∀ z, (f z).1 = C' (α (γ i z), 0)) ∧ f.Nullhomotopic) :
    ∃ (Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) (ε : ℝ),
      0 < ε ∧ closure V ⊆ Ψ.source ∧ Ψ '' closure V = closure V' ∧
      ∀ p t, |t| < ε → C (p, t) ∈ Ψ.source ∧ Ψ (C (p, t)) = C' (α p, t) :=
  sorry

end Export
