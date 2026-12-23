/-
String links in a thickened surface and their composition, after Habiro, Claspers and finite type
invariants of links, §5.1.
-/
import Canon.Clasper.Link
import Mathlib.Topology.UnitInterval

/-!
# String links in a thickened surface

Let `S` be a surface and `x 0, …, x (n - 1)` points of `S`.  The thickened surface is the product
`S × [0, 1]`, a manifold with boundary (and with corners when `S` has boundary) modelled on the
product of the model of `S` with the half line.  A string link is a link in the thickened surface
made of `n` arcs, the `i`-th of which runs from the bottom point `(x i, 0)` to the top point
`(x i, 1)`.  Two string links are composed by squeezing the first into the lower half
`S × [0, 1/2]` and the second into the upper half `S × [1/2, 1]`.

## Main definitions

* `Clasper.StringLink I x`: the string links over the points `x`, the links of `n` arcs in
  `S × [0, 1]` whose `i`-th arc runs from `(x i, 0)` to `(x i, 1)`.
* `Clasper.IsComposition γ γ' γ''`: the string link `γ''` is the composition of the string links
  `γ` and `γ'` over the same points.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- The map `(x, t) ↦ (x, t / 2)` of the thickened space `S × [0, 1]` onto its lower half
`S × [0, 1/2]`. -/
def lowerHalf {S : Type*} (p : S × unitInterval) : S × unitInterval :=
  (p.1, ⟨(p.2 : ℝ) / 2, by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩)

/-- The map `(x, t) ↦ (x, 1/2 + t / 2)` of the thickened space `S × [0, 1]` onto its upper half
`S × [1/2, 1]`. -/
def upperHalf {S : Type*} (p : S × unitInterval) : S × unitInterval :=
  (p.1, ⟨1 / 2 + (p.2 : ℝ) / 2, by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩)

/-- The `n`-string links over the points `x 0, …, x (n - 1)` of `S` in the thickened surface
`S × [0, 1]`: the links made of `n` arcs and no circle in which, for each `i`, the `i`-th arc
runs from `(x i, 0)` to `(x i, 1)`.  In the terms of `Clasper.Link` these are the links of the
pattern with `n` intervals and no circle which places the initial point of the `i`-th interval
at `(x i, 0)` and its final point at `(x i, 1)`.

The source fixes distinct points in the interior of a connected oriented surface.  Here `S` is
any manifold and the points are arbitrary; there are string links over them only if they are
distinct points of the interior of `S`, because the arcs of a link are disjoint and are not
tangent to the boundary at their end points.

See more: habiro-claspers p.38
See more: habiro-claspers p.37 -/
abbrev StringLink (I : ModelWithCorners ℝ E H) (x : Fin n → S) : Type _ :=
  Link (I.prod (𝓡∂ 1)) (S × unitInterval)
    (fun e : Fin n × Bool => (x e.1, if e.2 then 1 else 0)) 0

/-- The string link `γ''` is the composition `γ γ'` of the string links `γ` and `γ'` over the
same points `x` in the thickened surface `S × [0, 1]`: for each `i`, the image of the `i`-th arc
of `γ''` is the union of the image of the `i`-th arc of `γ` under `(y, t) ↦ (y, t / 2)` and of
the image of the `i`-th arc of `γ'` under `(y, t) ↦ (y, 1/2 + t / 2)`.  So `γ` sits in the lower
half, `γ'` in the upper half, and the `i`-th arc of `γ''`, which runs from `(x i, 0)` to
`(x i, 1)`, passes first along the squeezed arc of `γ` and then along that of `γ'`.

See more: habiro-claspers p.38
Convention: composition is a relation between three string links over the same points, since the union of the two squeezed string links is a smooth link only when they fit together smoothly at the level 1/2; a composite of two classes is formed from representatives that do. -/
def IsComposition {x : Fin n → S} (γ γ' γ'' : StringLink I x) : Prop :=
  ∀ i, Set.range (γ''.arc i) =
    lowerHalf '' Set.range (γ.arc i) ∪ upperHalf '' Set.range (γ'.arc i)

end Clasper
