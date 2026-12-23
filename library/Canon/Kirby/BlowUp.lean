/-
The first Kirby move: insertion or elimination of an unknotted component with framing `±1` that
is unlinked from the other components.
-/
import Canon.Knot.IntFramed

/-!
# The first Kirby move

The first of the two moves of the Kirby calculus adds to a framed link a new component which is
unknotted, is not linked with the components already present, and carries the framing `+1` or
`-1`; or it removes such a component.  Surgery on the two framed links gives the same 3-manifold.

## Main definitions

* `Kirby.IsSplitUnknot L k`: the component `k` of the link `L` spans an embedded disc that the
  other components do not meet.
* `Kirby.IsBlowUp L L'`: the framed link `L'` arises from the framed link `L` by inserting a
  component of this kind with framing `±1`.
* `Kirby.IsStabilization L L'`: the first Kirby move, in either direction: one of the two framed
  links arises from the other by such an insertion.
-/

open scoped Manifold ContDiff

namespace Kirby

section SplitUnknot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The component `k` of the link `L` in the 3-manifold `M` is unknotted and unlinked from the
other components: it is the boundary of a smoothly embedded closed disc that no other component
meets.  The disc is the image of the closed unit disc of `ℂ` under a smooth map `d : ℂ → M` which,
on the closed unit disc, is injective and has injective differential; its boundary circle is run
through as the component is, `d (exp (i t)) = L k t`. -/
def IsSplitUnknot (L : Knot.Link (𝓡 3) M n) (k : Fin n) : Prop :=
  ∃ d : ℂ → M, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d ∧
    Set.InjOn d (Metric.closedBall 0 1) ∧
    (∀ w ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d w)) ∧
    (∀ t : ℝ, d (Complex.exp (t * Complex.I)) = L k t) ∧
    ∀ j, j ≠ k → ∀ t, L j t ∉ d '' Metric.closedBall 0 1

end SplitUnknot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [Fact (Knot.IsSphereOrSpace (𝓡 3) M)] {m n : ℕ}

/-- The insertion of an unknotted, unlinked component with framing `±1`: the framed link `L'` is
obtained from the framed link `L` by adding one component.  The added component, labelled `k` in
`L'`, has framing `1` or `-1`, and it is unknotted and unlinked from the other components of `L'`:
it bounds a smoothly embedded disc disjoint from them (`Kirby.IsSplitUnknot`).  The other
components of `L'` are the components of `L`, with the same parametrizations and the same
framings; the injection `ι` says which component of `L'` each component of `L` becomes. -/
def IsBlowUp (L : Knot.IntFramedLink (𝓡 3) M m) (L' : Knot.IntFramedLink (𝓡 3) M n) : Prop :=
  ∃ (k : Fin n) (ι : Fin m ↪ Fin n), Set.range ι = {k}ᶜ ∧
    L'.toLink.sublink ι = L.toLink ∧
    (∀ i, L'.framing (ι i) = L.framing i) ∧
    (L'.framing k = 1 ∨ L'.framing k = -1) ∧
    IsSplitUnknot L'.toLink k

/-- The first Kirby move between two framed links in the 3-sphere, or in `ℝ³`: one of them is
obtained from the other by inserting a component with framing `1` or `-1` that is unknotted and
unlinked from the other components (`Kirby.IsBlowUp`).  So either `L'` is `L` with such a
component inserted, or `L'` is `L` with such a component eliminated.

See more: lyubashenko-invariants-mcg p.52
Convention: an unknotted component unlinked with the others is taken to be one bounding a smoothly embedded disc that misses the others; the ambient manifold is the 3-sphere or `ℝ³`, as for framed links. -/
def IsStabilization (L : Knot.IntFramedLink (𝓡 3) M m) (L' : Knot.IntFramedLink (𝓡 3) M n) :
    Prop :=
  IsBlowUp L L' ∨ IsBlowUp L' L

end Kirby
