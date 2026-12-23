/-
The trace of a knot in the three-sphere with an integer framing.
-/
import Canon.Kirby.TwoHandlebody
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Knot traces

For a knot `K` in `S³ = ∂B⁴` and an integer `n`, the trace `Xₙ(K)` is the compact smooth oriented
4-manifold with boundary made from the ball and a single 2-handle, attached along `K` with
framing `n` measured against the Seifert framing, the corner rounded.  It is the 2-handlebody
`Kirby.IsTwoHandlebody` of `K` with this framing, on manifolds modelled on the half-space.

## Main definitions

* `Kirby.IsKnotTrace K n W o`: the oriented 4-manifold `(W, o)` is the trace `Xₙ(K)`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Kirby

/-- The oriented manifold with smooth boundary `(W, o)` is the **`n`-trace** `Xₙ(K)` of the knot
`K` of the three-sphere: the 2-handlebody of `K` with framing `n`, so the manifold obtained from
`B⁴` by attaching one 2-handle along `K` with linking number `n` of the knot and its parallel.

See more: ren-willis-khovanov-homology-exotic p.2
Convention: framing `n` is the linking number `n` of a parallel with the knot, so measured against the Seifert framing; the rounded manifold is modelled on the half-space, so it has smooth boundary and no corners; `o` extends the standard orientation of `B⁴ ⊂ ℝ⁴`; the orientation of `K` plays no part. -/
def IsKnotTrace (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℤ)
    (W : Type*) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) 1 W] (o : Manifold.Orientation (𝓡∂ 4) W) : Prop :=
  IsTwoHandlebody
    (⟨K, fun _ => n⟩ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) W o

end Kirby

end
