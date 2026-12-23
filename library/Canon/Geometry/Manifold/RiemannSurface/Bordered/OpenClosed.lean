import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.UnitInterval

/-!
# Riemann surfaces with open-closed boundary

On a Riemann surface with boundary some boundary circles are parametrised and called closed
boundaries, some parametrised intervals in the other boundary curves are called open boundaries,
each of them incoming or outgoing, and what is left of the boundary is free.

## Main definitions

* `OpenClosedRiemannSurface`: the surface with these choices.
* `OpenClosedRiemannSurface.freeBoundary`: the free part of the boundary.
* `OpenClosedRiemannSurface.IsoVia`: isomorphisms.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

/-- A Riemann surface with open-closed boundary, the incoming and outgoing closed boundaries
indexed by `CIn` and `COut` and the incoming and outgoing open boundaries by `OIn` and `OOut`.
A closed boundary is a whole boundary component parametrised by the circle; an open boundary is
an embedded boundary interval parametrised by `[0, 1]`, off the closed ones; the pieces are
disjoint; every component of the surface contains a free boundary point or an incoming closed
boundary.

See more: costello-tcft-calabi-yau p.5
See more: costello-tcft-calabi-yau p.5
Convention: parametrisations are smooth embeddings, up to the end points for intervals, and run with the boundary orientation (surface on the left) when incoming and against it when outgoing, as in §3 of the source (p. 17).
Convention: the surface may be non-compact and the index types infinite; the open intervals are then asked to be locally finite, so that the free pieces are circles and intervals; for finitely many this is automatic. -/
structure OpenClosedRiemannSurface (CIn COut OIn OOut : Type) where
  /-- The surface `Σ`. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [borderedRiemannSurface : BorderedRiemannSurface carrier]
  /-- The parametrised closed boundaries, incoming ones to the left of the sum. -/
  closedParam : CIn ⊕ COut → Circle → carrier
  /-- The parametrised open boundaries, incoming ones to the left of the sum. -/
  arcParam : OIn ⊕ OOut → unitInterval → carrier
  contMDiff_closedParam : ∀ c,
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t => closedParam c (Circle.exp t)
  injective_closedParam : Function.Injective fun p : (CIn ⊕ COut) × Circle => closedParam p.1 p.2
  range_closedParam : ∀ c,
    range (closedParam c) = connectedComponentIn ((𝓡∂ 2).boundary carrier) (closedParam c 1)
  closedParam_sense : ∀ c t, 0 < (Sum.elim 1 (-1) c : ℝ) *
    BorderedRiemannSurface.boundarySpeed (fun u => closedParam c (Circle.exp u)) univ t
  contMDiff_arcParam : ∀ o,
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (arcParam o ∘ projIcc 0 1 zero_le_one) (Icc 0 1)
  injective_arcParam : Function.Injective fun p : (OIn ⊕ OOut) × unitInterval => arcParam p.1 p.2
  arcParam_mem_boundary : ∀ o t, arcParam o t ∈ (𝓡∂ 2).boundary carrier
  arcParam_notMem_closed : ∀ o t c, arcParam o t ∉ range (closedParam c)
  locallyFinite_arcParam : LocallyFinite fun o => range (arcParam o)
  arcParam_sense : ∀ o, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (Sum.elim 1 (-1) o : ℝ) *
    BorderedRiemannSurface.boundarySpeed (arcParam o ∘ projIcc 0 1 zero_le_one) (Icc 0 1) t
  standing : ∀ x, (∃ c ζ, closedParam (Sum.inl c) ζ ∈ connectedComponent x) ∨
    ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary carrier ∧
      (∀ c, y ∉ range (closedParam c)) ∧ ∀ o, y ∉ range (arcParam o)

namespace OpenClosedRiemannSurface

variable {CIn COut OIn OOut : Type} (S T : OpenClosedRiemannSurface CIn COut OIn OOut)

instance : TopologicalSpace S.carrier := S.topologicalSpace

instance : ChartedSpace (EuclideanHalfSpace 2) S.carrier := S.chartedSpace

instance : BorderedRiemannSurface S.carrier := S.borderedRiemannSurface

/-- The free boundary: what is left of the boundary outside the closed boundaries and the open
boundary intervals. Its connected components are the free boundary circles and intervals.

See more: costello-tcft-calabi-yau p.5
See more: costello-tcft-calabi-yau p.5 -/
def freeBoundary : Set S.carrier :=
  (𝓡∂ 2).boundary S.carrier \ ((⋃ c, range (S.closedParam c)) ∪ ⋃ o, range (S.arcParam o))

/-- `Φ` is an isomorphism from `S` to `T`: a biholomorphism up to the boundary which carries every
parametrisation to the parametrisation of the same index, hence incoming boundaries to incoming
ones, outgoing to outgoing and free to free.

See more: costello-tcft-calabi-yau p.5
See more: costello-tcft-calabi-yau p.5 -/
def IsoVia (Φ : S.carrier → T.carrier) : Prop :=
  ∃ e : S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T.carrier, ⇑e = Φ ∧
    BorderedRiemannSurface.IsBiholomorphism e ∧
    (∀ c ζ, Φ (S.closedParam c ζ) = T.closedParam c ζ) ∧
    ∀ o t, Φ (S.arcParam o t) = T.arcParam o t

end OpenClosedRiemannSurface
