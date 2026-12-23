/-
Homotopically trivial string links in a thickened surface, after Habiro, Claspers and finite type
invariants of links, §5.2.
-/
import Canon.Clasper.StringLink

/-!
# Homotopically trivial string links

A string link over the points `x 0, …, x (n - 1)` of a surface `S` is homotopically trivial if it
can be deformed into the trivial string link, made of the vertical arcs `{x i} × [0, 1]`, by a
homotopy that keeps the end points fixed.  During the homotopy the arcs are arbitrary paths in
the thickened surface `S × [0, 1]`: they may cross themselves and each other.

## Main definition

* `Clasper.StringLink.IsHomotopicallyTrivial γ`: each arc of the string link `γ` is homotopic,
  with fixed end points, to the vertical arc over its point.
-/

open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- The string link `γ` over the points `x 0, …, x (n - 1)` in the thickened surface `S × [0, 1]`
is homotopically trivial: there is a homotopy with fixed end points from `γ` to the trivial
string link.  In full: for each `i` there is a continuous map `F` of the square into `S × [0, 1]`
such that `t ↦ F (0, t)` is the `i`-th arc of `γ`, `t ↦ F (1, t)` is the vertical arc
`t ↦ (x i, t)`, and `F (s, 0) = (x i, 0)` and `F (s, 1) = (x i, 1)` for all `s`.

See more: habiro-claspers p.39
See more: habiro-claspers p.39
Convention: a homotopy of string links is a family of continuous maps of the strings with fixed end points, which need not be embeddings: a string may cross itself and the other strings, so this is not link-homotopy, and over the disc and the sphere every string link is homotopically trivial, as the source says; the trivial string link enters through the vertical arcs `t ↦ (x i, t)`, whose parametrisation does not matter up to homotopy; `S` is any manifold and `n` may be zero. -/
def StringLink.IsHomotopicallyTrivial {x : Fin n → S} (γ : StringLink I x) : Prop :=
  ∀ i, ∃ F : unitInterval × unitInterval → S × unitInterval, Continuous F ∧
    (∀ t, F (0, t) = γ.arc i t) ∧ (∀ t, F (1, t) = (x i, t)) ∧
    ∀ s, F (s, 0) = (x i, 0) ∧ F (s, 1) = (x i, 1)

end Clasper
