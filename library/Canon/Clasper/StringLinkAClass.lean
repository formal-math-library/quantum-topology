/-
The set of `A_k`-equivalence classes of string links in a thickened surface.
-/
import Canon.Clasper.AEquivalence
import Canon.Clasper.StringLink
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod

/-!
# `A_k`-equivalence classes of string links

For an oriented surface `S` and points `x 0, …, x (n - 1)` of `S`, the `n`-string links over `x`
in the thickened surface `S × [0, 1]`, taken up to `A_k`-equivalence, form a set.  This file
names this set and the map which sends a string link to its class; that the composition of
string links makes it a group is a theorem and not part of the definitions.

## Main definitions

* `Clasper.StringLinkAClass o x k`: the set of `A_k`-equivalence classes of the `n`-string links
  over `x` in `S × [0, 1]`, where `o` is the orientation of `S`.
* `Clasper.StringLinkAClass.mk o k γ`: the class of the string link `γ`.
-/

open scoped Manifold ContDiff

namespace Clasper

/-- The set of **`A_k`-equivalence classes of `n`-string links** over the points `x` in the
thickened surface `S × [0, 1]`: the quotient of the set of string links over `x` by
`A_k`-equivalence.  The surface `S` is oriented by `o`, and the thickened surface, in which the
claspers of the `A_k`-moves lie, carries the product of `o` and the orientation of the
interval.

See more: habiro-claspers p.72
Convention: for `k = 0`, outside the source's range `k ≥ 1`, the classes are those up to equivalence of links; `S` is any oriented manifold and the points are arbitrary, and there are classes only if the points are distinct points of the interior of `S`. -/
def StringLinkAClass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] {n : ℕ}
    (o : Manifold.Orientation I S) (x : Fin n → S) (k : ℕ) : Type _ :=
  Quot fun γ γ' : StringLink I x => γ.AEquivalent (o.prod (Manifold.Orientation.icc 0 1)) k γ'

/-- The `A_k`-equivalence class of the string link `γ`.

See more: habiro-claspers p.72 -/
def StringLinkAClass.mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] {n : ℕ}
    (o : Manifold.Orientation I S) (k : ℕ) {x : Fin n → S} (γ : StringLink I x) :
    StringLinkAClass o x k :=
  Quot.mk _ γ

end Clasper
