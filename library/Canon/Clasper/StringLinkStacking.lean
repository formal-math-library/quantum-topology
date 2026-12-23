/-
Stacking of string links in a thickened surface, after Habiro, Claspers and finite type invariants
of links, §5.1.
-/
import Canon.Clasper.StringLink

/-!
# Stacking of string links

Two string links over the same points of a surface `S` are stacked by squeezing the first into
the lower half `S × [0, 1/2]` of the thickened surface and the second into the upper half
`S × [1/2, 1]`.  The result is their composition, the product in the monoid of string links.

## Main definition

* `Clasper.StringLink.IsStacking γ γ' δ`: the string link `δ` is the stacking of `γ` (below) and
  `γ'` (above).
-/

open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- The string link `δ` is the stacking `γ γ'` of the string links `γ` and `γ'`, all three over
the same points `x 0, …, x (n - 1)` in the thickened surface `S × [0, 1]`: it is their
composition in the sense of `Clasper.IsComposition`, with `γ` as the first factor, squeezed into
the lower half by `(y, t) ↦ (y, t / 2)`, and `γ'` as the second factor, squeezed into the upper
half by `(y, t) ↦ (y, 1/2 + t / 2)`.

See more: habiro-claspers p.38
See more: habiro-claspers p.38
Convention: stacking is a relation between three string links over the same points, since the union of the two squeezed string links is a smooth link only when they fit together smoothly at the level 1/2; `S` is any manifold and the points are arbitrary, and there are string links over them only if they are distinct points of the interior of `S`. -/
def StringLink.IsStacking {x : Fin n → S} (γ γ' δ : StringLink I x) : Prop :=
  IsComposition γ γ' δ

end Clasper
