import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

/-!
# The local weight of an ordered tetrahedron under a `U(1)`-valued cochain

In the lattice form of a topological gauge theory the action is a `U(1)`-valued singular
`3`-cochain `α` of a space, and a tetrahedron `T` with ordered vertices and a continuous map `γ`
to that space gets the weight `W(T) = α(σ_γ)`, where `σ_γ` is `γ` read on the standard
`3`-simplex through the vertex order.

## Main definitions

* `DijkgraafWitten.localWeight.simplexMap`: the identification of the standard `3`-simplex with an
  ordered tetrahedron, by barycentric coordinates.
* `DijkgraafWitten.localWeight`: the weight `W(T) = α(σ_γ)`.
-/

namespace DijkgraafWitten

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] {X : Type*} [TopologicalSpace X]

/-- The identification of the standard `3`-simplex with an ordered tetrahedron `T`: the point
with barycentric coordinates `w` goes to the affine combination `∑ i, w i • T.points i` of the
vertices, so the `i`-th standard vertex goes to the `i`-th vertex of `T`. -/
noncomputable def localWeight.simplexMap (T : Affine.Simplex ℝ P 3) :
    C(stdSimplex ℝ (Fin 4), T.closedInterior) where
  toFun w := ⟨Finset.univ.affineCombination ℝ T.points w,
    (Affine.Simplex.affineCombination_mem_closedInterior_iff (stdSimplex.sum_eq_one w)).2
      fun i => ⟨stdSimplex.zero_le w i, stdSimplex.le_one w i⟩⟩
  continuous_toFun :=
    ((Finset.univ.affineCombination ℝ T.points).continuous_of_finiteDimensional.comp
      continuous_subtype_val).subtype_mk _

/-- The local weight `W(T) = α(σ_γ)` of a tetrahedron `T` with ordered vertices `0, 1, 2, 3` and
a continuous map `γ` from `T` to a space `X`, under a `U(1)`-valued singular `3`-cochain `α` of
`X`: the value of `α` at the singular simplex `σ_γ`, which is `γ` composed with the
identification `localWeight.simplexMap T` of the standard `3`-simplex with `T`.

See more: standard textbooks
Convention: stated for any space `X` in place of `BG` and any cochain `α`, a function from singular 3-simplices `C(Δ³, X)` to `Circle`, cocycle or not (the weight uses neither); `T` is an affine 3-simplex of a real normed affine space, `γ` a map on its closed hull `T.closedInterior`. -/
noncomputable def localWeight (α : C(stdSimplex ℝ (Fin 4), X) → Circle) (T : Affine.Simplex ℝ P 3)
    (γ : C(T.closedInterior, X)) : Circle :=
  α (γ.comp (localWeight.simplexMap T))

end DijkgraafWitten
