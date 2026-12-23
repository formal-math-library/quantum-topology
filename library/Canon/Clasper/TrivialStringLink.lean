/-
The trivial string link in a thickened surface, after Habiro, Claspers and finite type invariants
of links, §5.1.
-/
import Canon.Clasper.StringLink

/-!
# The trivial string link

Let `x 0, …, x (n - 1)` be points of a surface `S`.  The trivial string link over these points in
the thickened surface `S × [0, 1]` is made of the vertical arcs `{x i} × [0, 1]`.  It is the unit
for the composition of string links.

## Main definition

* `Clasper.StringLink.IsTrivial γ`: the string link `γ` over the points `x` is the trivial string
  link, that is, its `i`-th arc is the vertical arc `{x i} × [0, 1]` for each `i`.
-/

open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- The string link `γ` over the points `x 0, …, x (n - 1)` in the thickened surface `S × [0, 1]`
is the trivial string link `1_n`: for each `i`, the image of its `i`-th arc is the vertical arc
`{x i} × [0, 1]`.  As an arc of a string link over `x` it runs from `(x i, 0)` to `(x i, 1)`.

See more: habiro-claspers p.38
See more: habiro-claspers p.38
Convention: links are parametrised maps, so the trivial string link is given by a property of string links, which fixes the arcs as sets and leaves their parametrisation free; `S` is any manifold and the points are arbitrary, and a string link with this property exists only over distinct points of the interior of `S`. -/
def StringLink.IsTrivial {x : Fin n → S} (γ : StringLink I x) : Prop :=
  ∀ i, Set.range (γ.arc i) = {x i} ×ˢ (Set.univ : Set unitInterval)

end Clasper
