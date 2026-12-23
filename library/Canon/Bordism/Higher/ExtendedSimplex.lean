import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Extended simplices

The extended simplex `|Δ^l|_e` is the affine hyperplane of `ℝ^(l+1)` of points whose
coordinates sum to one; the standard simplex is the part of it with non-negative coordinates.
Smooth singular simplices of the spaces of intervals and of bordisms are families parametrised
by extended simplices, so that no manifolds with corners are needed as parameter spaces.

## Main definitions

* `HigherBord.ExtSimplex l`: the extended simplex of dimension `l`, in barycentric coordinates.
* `HigherBord.ExtSimplex.pushforward f`: the linear map `ℝ^(m+1) → ℝ^(l+1)` induced by a map
  `f` of vertex sets, which adds up the coordinates over each fibre of `f`.
* `HigherBord.ExtSimplex.map f`: its restriction `|Δ^m|_e → |Δ^l|_e`.
* `HigherBord.ExtSimplex.vertex i`: the `i`-th vertex.
* `HigherBord.ExtSimplex.IsSmooth g`: `g` is the restriction of a smooth map defined on the
  ambient space `ℝ^(l+1)`.
-/

open scoped ContDiff

namespace HigherBord

/-- The extended simplex `|Δ^l|_e`: the points `(x_0, …, x_l)` of `ℝ^(l+1)` with
`x_0 + ⋯ + x_l = 1`, with no sign condition on the coordinates. It is the smooth manifold
`ExtendedSimplex l`, named here for its use as the parameter space of simplices of bordisms.

Convention: `|Δ^l|_e` is the manifold `ExtendedSimplex l`, with the smooth structure that the hyperplane inherits from `ℝ^(l+1)` as an affine subspace: a map out of it is smooth when it is the restriction of a smooth map of the ambient space (`ExtSimplex.IsSmooth`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.3 -/
abbrev ExtSimplex (l : ℕ) : Type :=
  _root_.ExtendedSimplex l

namespace ExtSimplex

/-- The linear map `ℝ^(m+1) → ℝ^(l+1)` induced by a map `f` of index sets: the `j`-th
coordinate of the image of `x` is the sum of the `x i` over the indices `i` with `f i = j`. -/
def pushforward {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    (Fin (m + 1) → ℝ) →L[ℝ] (Fin (l + 1) → ℝ) :=
  ContinuousLinearMap.pi fun j => ∑ i with f i = j, ContinuousLinearMap.proj i

/-- The pushforward preserves the sum of the coordinates. -/
theorem sum_pushforward {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (x : Fin (m + 1) → ℝ) :
    ∑ j, pushforward f x j = ∑ i, x i := by
  simp only [pushforward, ContinuousLinearMap.coe_pi', FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.proj_apply]
  exact Finset.sum_fiberwise _ _ _

/-- The pushforward of a point of an extended simplex is a point of an extended simplex. -/
theorem pushforward_mem {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) :
    ∑ j, pushforward f s.1 j = 1 :=
  (sum_pushforward f s.1).trans s.2

/-- The map `|Δ^m|_e → |Δ^l|_e` induced by a map `f` of vertex sets; for a monotone `f` this is
the affine map `|f|` extending the map of standard simplices. -/
def map {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) : ExtSimplex l :=
  ⟨pushforward f s.1, pushforward_mem f s⟩

/-- The basis vectors of `ℝ^(l+1)` are points of the extended simplex. -/
theorem single_mem {l : ℕ} (i : Fin (l + 1)) :
    ∑ j, (Pi.single i 1 : Fin (l + 1) → ℝ) j = 1 := by
  simp

/-- The `i`-th vertex of the extended simplex: the point with `i`-th coordinate one and all
other coordinates zero. -/
def vertex {l : ℕ} (i : Fin (l + 1)) : ExtSimplex l :=
  ⟨Pi.single i 1, single_mem i⟩

/-- A map from the extended simplex to a normed space is smooth when it is the restriction of
a smooth map defined on all of `ℝ^(l+1)`. -/
def IsSmooth {l : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ExtSimplex l → F) : Prop :=
  ∃ G : (Fin (l + 1) → ℝ) → F, ContDiff ℝ ∞ G ∧ ∀ s : ExtSimplex l, G s.1 = g s

end ExtSimplex

end HigherBord
