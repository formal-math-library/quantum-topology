import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic


open scoped Manifold ContDiff

/-- A Riemann surface: a Hausdorff space `X` with an atlas of charts in `ℂ` whose changes of charts
are holomorphic, that is, a complex manifold of complex dimension one. `X` need not be connected.
Convention: a countable basis of the topology, which the sources put into the word manifold, is not asked for; their notion is `RiemannSurface X` together with `SecondCountableTopology X`, and on a σ-compact space, where a countable basis is automatic, it is `RiemannSurface X` itself. -/
class RiemannSurface (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] : Prop
    extends IsManifold 𝓘(ℂ) ω X, T2Space X

instance : RiemannSurface ℂ :=
  { toIsManifold := inferInstance, toT2Space := inferInstance }

instance {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    (U : TopologicalSpace.Opens X) : RiemannSurface U :=
  { toIsManifold := inferInstance, toT2Space := inferInstance }

instance {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] : RiemannSurface (X ⊕ Y) :=
  { toIsManifold := inferInstance, toT2Space := inferInstance }
