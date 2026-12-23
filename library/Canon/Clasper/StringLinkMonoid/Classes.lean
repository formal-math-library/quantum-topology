/-
String links that are vertical near the two faces of a thickened surface, and their classes, after
Habiro, Claspers and finite type invariants of links, §5.1.
-/
import Canon.Clasper.StringLink
import Canon.Clasper.StringLinkMonoid

/-!
# String links that are vertical near the two faces

Let `x 0, …, x (n - 1)` be distinct points of the interior of a surface `S`.  The string links over
these points are links in the thickened surface `S × [0, 1]`, compared by ambient isotopies of
`S × [0, 1]` that fix the end points of the arcs.  The monoid `Clasper.StringLinkClass.monoid` is
made from fewer string links and fewer isotopies: its string links run vertically near the two
faces, and so do all those through which an isotopy passes.  This file says which string links these
are, when two of them are isotopic in this way, and to which class each of them belongs.

## Main definitions

* `ComparisonTheorems.StringLinkMonoid.IsVertical γ`: the string link `γ` is vertical near the two faces.
* `ComparisonTheorems.StringLinkMonoid.CollaredIsotopic γ γ'`: the string links `γ` and `γ'` are joined by
  a smooth family of string links that are vertical near the two faces.
* `ComparisonTheorems.StringLinkMonoid.VerticalClass I x`: the set of the string links that are vertical
  near the two faces, up to such families.
* `ComparisonTheorems.StringLinkMonoid.IsClassOf c γ`: the class `c` is the class of the string link `γ`,
  which need not be vertical.
-/

open Clasper

noncomputable section

namespace ComparisonTheorems.StringLinkMonoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- The string link `γ` is **vertical** near the two faces of the thickened surface: for some
`ε > 0` its `i`-th arc is `t ↦ (x i, t)` for the parameters `t` in `[0, ε]` and in `[1 - ε, 1]`.

See more: standard textbooks -/
def IsVertical {x : Fin n → S} (γ : StringLink I x) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ (i : Fin n) (t : unitInterval), (t : ℝ) ≤ ε ∨ 1 - ε ≤ (t : ℝ) → γ.arc i t = (x i, t)

variable {x : Fin n ↪ I.interior S}

/-- The arcs of the string link `γ` are the parts `0 ≤ t ≤ 1` of the strands `t ↦ (σ i t, h i t)`
of `v`. -/
def IsTracedBy (γ : StringLink I fun i => (x i : S)) (v : VerticalStringLink I x) : Prop :=
  ∀ (i : Fin n) (t : unitInterval),
    (γ.arc i t).1 = v.strand i t ∧ ((γ.arc i t).2 : ℝ) = v.height i t

/-- Two string links are **collared-isotopic** if a smooth family of string links leads from the one
to the other, all of them vertical near the two faces, with a common collar.  The relation is one
between vertical string links: a string link that is not vertical in the sense of `IsVertical`, be
it only for the speed at which its arcs leave the faces, is collared-isotopic to none, not even to
itself.

See more: standard textbooks -/
def CollaredIsotopic (γ γ' : StringLink I fun i => (x i : S)) : Prop :=
  ∃ Γ : ℝ → VerticalStringLink I x,
    VerticalStringLink.IsIsotopy Γ ∧ IsTracedBy γ (Γ 0) ∧ IsTracedBy γ' (Γ 1)

variable (I x) in
/-- The set of the **classes of vertical string links** over the points `x 0, …, x (n - 1)` of the
interior of the surface `S`.

See more: habiro-claspers p.38
Convention: as for tangles, the ambient isotopy fixing the end points is presented by a smooth family of string links with fixed end points; string links are vertical near the two faces, with a collar common to a family, so that stacks are smooth; S is any manifold, the points lie in its interior. -/
def VerticalClass : Type _ := StringLinkClass I x

/-- The class of the string link `v` in vertical position. -/
def VerticalClass.mk (v : VerticalStringLink I x) : VerticalClass I x := Quot.mk _ v

/-- The class `c` is the class of the string link `γ`: an ambient isotopy relative to the end points
carries `γ` onto a string link in `c`.

See more: standard textbooks -/
def IsClassOf (c : VerticalClass I x) (γ : StringLink I fun i => (x i : S)) : Prop :=
  ∃ (v : VerticalStringLink I x) (γ' : StringLink I fun i => (x i : S)),
    VerticalClass.mk v = c ∧ IsTracedBy γ' v ∧ γ.Equivalent γ'

end ComparisonTheorems.StringLinkMonoid
