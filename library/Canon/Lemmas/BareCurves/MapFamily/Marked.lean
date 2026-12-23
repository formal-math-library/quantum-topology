/-
Families of holomorphic maps of the surfaces of a slice, with marked points.
-/
import Canon.Lemmas.BareCurves.MapFamily.Basic
import Canon.Lemmas.BareCurves.Slice.Basic

/-!
# Families of holomorphic maps with marked points

The domains of the maps are the surfaces of a slice.  A map near one of the family is isomorphic to
many of the family, but to one only when functions on `X` have given values at the marked points.

## Main definitions

* `BareCurves.threefoldVectors`: the tangent vectors of a threefold.
* `BareCurves.IsMarking`: functions that mark points.
* `BareCurves.IsMarkedFamily`: families of maps with marked points.

This file contains definitions for lemmas only.
-/

open Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {K F V : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The tangent vectors of the threefold `i` at the point `x`. -/
def threefoldVectors (i : M → X) (x : X) : Set E :=
  {e | ∃ m, i m = x ∧ ∃ v, threefoldDeriv i m v = e}

variable (E) in
/-- For `q` in `Q` the function `H q` on `X` tells the points `w x p` for `p` near `q` apart. -/
structure IsMarking (Q : Set S) (r : ℝ) (w : V → S → X)
    (H : S → X → EuclideanSpace ℝ (Fin 2)) : Prop where
  contMDiffAt : ∀ q ∈ Q, ∀ x ∈ ball (0 : V) r,
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (H q) (w x q)
  injective : ∀ q ∈ Q, ∀ x ∈ ball (0 : V) r,
    let d : E →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (H q) (w x q)
    Injective (d.comp (curveDeriv (E := E) (w x) q))
  exists_injOn : ∀ q ∈ Q, ∃ N ∈ 𝓝 q, ∀ x ∈ ball (0 : V) r, InjOn (fun p => H q (w x p)) N
  eventually_exists_eq : ∀ q ∈ Q, ∀ x₀ ∈ ball (0 : V) r, ∀ N ∈ 𝓝 q,
    ∀ᶠ x in 𝓝 x₀, ∃ p ∈ N, H q (w x p) = H q (w x₀ q)

/-- The holomorphic maps `w x`, with parameters `y x`, of the surfaces with the complex structures
`j x.1` of a slice, with the functions `H` that mark the points of `Q`. -/
structure IsMarkedFamily [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡∂ 2) ∞ S] (i : M → X)
    (J' : P → S → EndoField E X) (Q : Set S) (r : ℝ)
    (j : K → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (y : K × F → P)
    (w : K × F → S → X) (H : S → X → EuclideanSpace ℝ (Fin 2)) : Prop where
  finite : Q.Finite
  subset_interior : Q ⊆ (𝓡∂ 2).interior S
  isSlice : IsSlice Q r j
  isSolutionFamily : IsSolutionFamily (range i) (threefoldVectors i) (fun q : K × P => J' q.2)
    (fun q => j q.1) (w 0) r y w
  isMarking : IsMarking E Q r w H
  isSheetFamily : ∀ x ∈ ball (0 : K × F) r, IsSheetFamily J' (y x) (w x)
  dense : ∀ x ∈ ball (0 : K × F) r, Dense {p | Injective (curveDeriv (E := E) (w x) p)}

end BareCurves
