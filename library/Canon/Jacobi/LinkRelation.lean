import Canon.Jacobi.MixedSpace
import Canon.Jacobi.DiagramEquivalence

/-!
# Link relations

A link relation is attached to a mixed Jacobi diagram, a label and a leg with that label: the
edge at the chosen leg is glued, in turn, to the edge at every other leg with the label, and the
sum of the diagrams obtained is declared to vanish.

## Main definitions

* `Jacobi.TangleDiagram.linkRelation k closed D y ℓ`: the formal sum `∑_v D_v` of the link
  relation of the mixed diagram presented by `D`, the label `y` and the leg `ℓ` with the label
  `y`, on a skeleton whose circles are marked by `closed`.
-/

namespace Jacobi

namespace TangleDiagram

/-- The link relation of a mixed Jacobi diagram `D`, a label `y` and a leg `ℓ` of `D` with the
label `y`, given by the formal combination that it sets to zero: the sum, over the
legs `v` of `D` with the label `y` other than `ℓ`, of the diagram `D_v` in which the free end of
the edge at `ℓ`, its label forgotten, is glued to an interior point of the edge at `v`. The
diagram `D_v` is `D.fuse v ℓ`: it has one leg less and one new trivalent vertex, whose
half-edges are, in their cyclic order, the one that goes to `v`, the one that comes from `ℓ` and
the one that goes to the rest of `D`; nothing else is changed.

The skeleton may have circles as well as intervals: `closed x` says whether the component `x`
is a circle. A mixed diagram on it is a class of presentations on the sites `X ⊕ Y` under
`Jacobi.TangleDiagram.EquivalentAt (mixedKinds closed Y)`: the vertices on an interval are in
order, those on a circle in cyclic order, the legs with one label have no order, and at each
trivalent vertex only the cyclic order counts. In `Jacobi.MixedSpace` the relation is zero.

See more: cdm-vassiliev-book p.156
See more: bar-natan-le-thurston-wheels p.10
See more: cdm-vassiliev-book p.157
See more: cdm-vassiliev-book p.156
See more: bar-natan-le-thurston-wheels p.10

Convention: `closed` marks the circles among the components `X`, `Y` indexes the labels; a mixed diagram is a presentation `D` on `X ⊕ Y`, legs listed along each component, from any point on a circle; `y` is a label and `ℓ` a leg labelled `y`; the sum is taken before the other relations are imposed. -/
noncomputable def linkRelation (k : Type*) [Semiring k] {X Y : Type} (closed : X → Bool)
    (D : TangleDiagram (X ⊕ Y)) (y : Y) (ℓ : {l : D.L // l ∈ D.legs (Sum.inr y)}) :
    Quot (TangleDiagram.EquivalentAt (mixedKinds closed Y)) →₀ k :=
  ∑ v : {v : D.L // v ≠ ℓ.1},
    if v.1 ∈ D.legs (Sum.inr y) then Finsupp.single (Quot.mk _ (D.fuse v.1 ℓ.1 v.2)) 1 else 0

end TangleDiagram

end Jacobi
