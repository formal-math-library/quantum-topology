import Canon.Geometry.Manifold.RiemannSurface
import Mathlib.Topology.Bases

open scoped Manifold ContDiff

namespace RiemannSurface.Widening

variable (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]

/-- For a topological space `X` with an atlas modelled on `ℂ`: `X` is a Riemann surface with a
countable basis of open subsets if and only if `X` is Hausdorff, has a countable basis of open
subsets, and its transition maps are holomorphic (complex-analytic). So the class, together with
second countability, is the source's notion of a one-dimensional complex manifold, whose
underlying manifold is a separated space with a countable basis.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), §1,
unnumbered (Complex manifolds), pp. 267–268.
Catalogue: nt-def-riemann-surface. -/
theorem riemannSurface_clay_iff :
    (RiemannSurface X ∧ SecondCountableTopology X) ↔
      (T2Space X ∧ SecondCountableTopology X ∧ IsManifold 𝓘(ℂ) ω X) :=
  ⟨fun ⟨h, hs⟩ => ⟨h.toT2Space, hs, h.toIsManifold⟩,
    fun ⟨h₂, hs, h₁⟩ => ⟨{ toIsManifold := h₁, toT2Space := h₂ }, hs⟩⟩

end RiemannSurface.Widening
