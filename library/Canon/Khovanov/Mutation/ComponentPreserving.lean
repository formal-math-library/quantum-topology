/-
Component-preserving Conway mutation.
-/
import Canon.Knot.ConwayMutation

/-!
# Component-preserving mutation

A Conway mutation is component-preserving when turning the ball does not change which outer arc
lies on one component with which inner arc.  An inner arc and an outer arc make up a component
exactly when they have the same two ends, and a half turn either fixes each of the three ways of
pairing the four points or exchanges the two pairs in it.  So the mutation is component-preserving
exactly when each of the four points lies on one component with the point to which it is turned.

## Main definitions

* `KhovanovB.Wehrli.TurnKeepsComponents L φ a`: each of the four points lies on one component of
  `L` with its image under the half turn.
* `KhovanovB.Wehrli.IsComponentPreservingMutant L L'`: `L'` is a component-preserving mutant of
  `L`, both up to isotopy.
-/

open scoped Manifold

noncomputable section

namespace KhovanovB.Wehrli

open Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- In the coordinates `φ` the half turn about the `a`-th axis keeps the components of the link
`L`: for each of the four points of the sphere at which a mutation cuts a link, some component of
`L` passes through that point and through the turned one. Equivalently, a turned inner arc and an
outer arc make up a component of the turned link exactly when the inner arc and the outer arc make
up one of the link (`KhovanovB.Wehrli.turnKeepsComponents_iff_arcs`).

See more: wehrli-mutation-invariance-khovanov p.3
Convention: the source's condition on the pairs of arcs is stated at the four end points: two arcs form a component just when they have both ends in common, and a half turn permutes the ends. -/
def TurnKeepsComponents (L : Link (𝓡 3) M n) (φ : EuclideanSpace ℝ (Fin 3) → M) (a : Fin 3) :
    Prop :=
  ∀ p ∈ mutationPoints, ∃ i, φ p ∈ Set.range (L i) ∧ φ (halfTurn a p) ∈ Set.range (L i)

/-- The oriented link `L'` is a component-preserving mutant of the oriented link `L`: some link
isotopic to `L` becomes a link isotopic to `L'` by a Conway mutation whose half turn keeps the
components.  Equivalently, a turned inner arc and an outer arc make up a component of the turned
link exactly when the inner and the outer arc make up one of the link
(`KhovanovB.Wehrli.isComponentPreservingMutant_iff_arcs`).

See more: wehrli-mutation-invariance-khovanov p.3
See more: wehrli-mutation-invariance-khovanov p.2
Convention: one half turn about any of the three axes, up to smooth isotopy; orientations as in `Knot.Link.IsMutant`; the ambient space is any 3-manifold, the source's case being the 3-sphere. -/
def IsComponentPreservingMutant (L L' : Link (𝓡 3) M n) : Prop :=
  ∃ (L₁ L₁' : Link (𝓡 3) M n) (φ : EuclideanSpace ℝ (Fin 3) → M) (a : Fin 3),
    L.IsotopicB L₁ ∧ (L₁.IsMutationAlong L₁' φ a ∧ TurnKeepsComponents L₁ φ a) ∧
      L₁'.IsotopicB L'

end KhovanovB.Wehrli

end
