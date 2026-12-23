/-
The part of a cover of an invariant line in the virtual normal bundle of torus-fixed stable maps.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.EdgeWeights

/-!
# Covers of invariant lines

A torus acts on a smooth variety with isolated fixed points.  An invariant line joins two of them,
and a component of a fixed stable map that is not contracted covers such a line, with branching over
its two fixed points only.  The tangent bundle splits along the line into line bundles.

## Main definitions

* `FurtherNotions.coverClass`: the part of a cover of a line in `H⁰` and `H¹` of the tangent bundle.
-/

noncomputable section

namespace FurtherNotions

/-- The **contribution of a cover of an invariant line** to the virtual normal bundle: the Euler
class of `H¹(f^*T)` over that of the moving part of `H⁰(f^*T)`, for the cover `f` of degree `d` that
is ramified over the two fixed points of the line.  Along the line `T` is the sum of line bundles of
the degrees `l i`, with the weights `a i` at a fixed point, where the line has the tangent weight
`t`.  The two spaces are written with Laurent polynomials.  They are the holomorphic sections on the
cover `z ↦ z ^ d` of the sphere and the dual of its differentials with values in the dual bundle:
`GromovWitten.FixedMaps.coverClass_eq_det`.

See more: Graber–Pandharipande, Localization of virtual classes (1999), §4
Convention: all of `H¹` counts, so fixed obstructions give zero; the `d` automorphisms of the cover are not divided out; meant for `d ≥ 1` and fields of characteristic `0`, elsewhere `t / d` may be the default value `0`. -/
def coverClass {K : Type*} [Field K] {r : ℕ} (t : K) (a : Fin r → K) (l : Fin r → ℤ) (d : ℕ) : K :=
  ∏ i, LinearMap.det (EdgeWeights.obstructionAction (t / d) (a i) (l i * d)) /
    EdgeWeights.movingDet (EdgeWeights.globalAction (t / d) (a i) (l i * d))

end FurtherNotions
