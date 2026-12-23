/-
The contribution of short loops to the master equation.
-/
import Canon.FieldTheoryResults.BVBFV.BoundaryOperator
import Canon.FieldTheoryResults.BVBFV.GraphSum

/-!
# Short loops in the master equation

The Laplacian on a state joins two residual fields.  If both lie at one vertex, it closes a short
loop there.  The sum of the graphs with such a loop has to vanish for the master equation.

## Main definitions

* `FieldTheoryResults.BVBFV.ResidualSpace.shortLoopSum`: the sum of the graphs with a short loop.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV _root_.BVBFV.FeynmanGraph

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] (W : ResidualSpace P)

open Classical in
/-- The **sum of the Feynman graphs with a short loop** in the master equation, with `k` bulk
vertices and the outer fields `l`.  A short loop is an edge from `A^i` to `B_i` at one bulk vertex.
In the equation it carries the differential of its form, `Σ ± χ_r χ^r`.  So it stands for two leaves
at this vertex with the residual fields `z^{i,r}` and `z⁺_{i,r}`, summed over `r` with the signs of
the Laplacian.

See more: cmr-perturbative-quantum-gauge p.51
See more: cmr-perturbative-quantum-gauge p.59
Convention: one loop in each graph, since the Laplacian closes one; numbered vertices. -/
def shortLoopSum (V : BFLikeTheory n P.M (1 : ι → ℤ)) (k : ℕ) (l : List (W.fields ι).Point) :
    LaurentPolynomial ℂ :=
  coordinateLaplacian (fun l' : List (W.fields ι).Point =>
    ∑ Γ : FeynmanGraph V k (boundaryWord l'), ∑ δ : Γ.Decoration,
      if ∃ h h' v, (δ.1 h).1.val = 0 ∧ (δ.1 h').1.val = 1 ∧ h.1.vertex = Sum.inl v ∧
          h'.1.vertex = Sum.inl v then W.graphWeight Γ δ else 0) l

end FieldTheoryResults.BVBFV.ResidualSpace
