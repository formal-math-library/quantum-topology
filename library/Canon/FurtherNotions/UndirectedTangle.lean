/-
Framed tangles without directions in a box, up to isotopy, and their stacking.
-/
import Canon.Tangle.Category

/-!
# Framed tangles without directions

A framed tangle in a box is a family of ribbons, given by their cores and by a framing, a vector
field that points out of the ribbons.  The ribbons end on the top and on the bottom of the box, in
intervals of a line parallel to the `x`-axis.  The framed tangles `FramedTangleB` of the library are
parametrised, so each of their components has a direction.  Here the directions are forgotten: the
framed tangles with `m` end points at the bottom and `n` at the top are taken up to isotopy and up
to the directions of their components.  A tangle can be stacked on another one when there are as
many end points at the bottom of the first as at the top of the second.

## Main definitions

* `FurtherNotions.UndirectedTangle m n`: the framed tangles without directions, up to isotopy.
* `FurtherNotions.UndirectedTangle.mk`: the class of a framed tangle.
* `FurtherNotions.UndirectedTangle.IsComp`: one tangle stacked on another one.
-/

namespace Supplements

/-- The framed tangle `T` has `m` end points on the bottom face of its box and `n` on the top face,
and its ribbons, whose normals are the framing vectors, meet these faces transversally, in intervals
parallel to the `x`-axis: the velocity of an arc at an end point is not horizontal. -/
def MeetsFaces (m n : ℕ) {a c : ℕ} (T : FramedTangleB a c) : Prop :=
  T.botWord.length = m ∧ T.topWord.length = n ∧
    ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0

end Supplements

namespace FurtherNotions

open Supplements (MeetsFaces)

/-- The framed tangles without directions that have `m` end points at the bottom and `n` at the top
of their box, up to isotopy. Two framed tangles in one box with the same end points give the same
member exactly if, some components being reversed, they are joined by a smooth family of framed
tangles with fixed end points:
`FurtherNotions.UndirectedTangle.mk_eq_mk_iff_exists_family`.  Ribbons, as the source draws them,
determine a framed tangle, and every framed tangle that meets the faces transversally comes from
ribbons: `Checks.FramedTangleRibbon.existsUnique_framedTangle`,
`Checks.FramedTangleRibbon.eventually_isRibbon`.

Convention: `S = ℝ²`, boxes of any size; `m` ends below, `n` above; smooth (not piecewise smooth) ribbons, given by core and normal field, which is `(0, -1, 0)` at the ends, intervals of the `x`-axis: no half twists; closed ones are annuli; in isotopies ends may slide and ribbons touch the faces: same classes. In full: a ribbon is given by its core and its normal field: as its ends are intervals of the `x`-axis, the normal is `(0, -1, 0)` there; during an isotopy the ends may slide and ribbons may touch the faces tangentially, which gives the same classes.

The members are the framed tangles `FramedTangleB a c`, for all numbers `a` of arcs and `c` of
closed components, with `m` end points on the bottom face and `n` on the top face, whose ribbons
meet these faces transversally, in intervals parallel to the `x`-axis; the framing vectors are the
normals of the ribbons.  Two of them are identified when they are joined by a chain in which each
step is an isotopy of framed tangles (`FramedTangleB.FreeEndIsotopic`) or leaves the tangle and its
framing as they are, as subsets of the same box, and changes only the parametrisation, which may
reverse the directions of components.

See more: goodman-hauschild-affine-bmw p.3
See more: goodman-hauschild-affine-bmw p.4 -/
def UndirectedTangle (m n : ℕ) : Type :=
  Quot fun S S' : {S : Σ a c : ℕ, FramedTangleB a c // MeetsFaces m n S.2.2} =>
    ∃ (a c : ℕ) (T T' : FramedTangleB a c), S.1 = ⟨a, c, T⟩ ∧ S'.1 = ⟨a, c, T'⟩ ∧
      (T.FreeEndIsotopic T' ∨
        T.width = T'.width ∧ T.height = T'.height ∧ T.framing = T'.framing)

namespace UndirectedTangle

/-- The class of a framed tangle with `m` end points at the bottom and `n` at the top. -/
def mk {m n a c : ℕ} (T : FramedTangleB a c) (h : MeetsFaces m n T) : UndirectedTangle m n :=
  Quot.mk _ ⟨⟨a, c, T⟩, h⟩

/-- The class `h` is the tangle `g` stacked on the tangle `f`: some member of `g`, put on top of
some member of `f` whose directions fit, is a member of `h`. Two tangles have exactly one composite
(`FurtherNotions.UndirectedTangle.existsUnique_isComp`).

See more: goodman-hauschild-affine-bmw p.4
Convention: the lower tangle `f` is written first and the upper one `g` second, in the order of the ends, as `UndirectedTangle m n` has its `m` ends below; the source, whose first number counts the ends above, writes the upper tangle first. -/
def IsComp {k m n : ℕ} (f : UndirectedTangle k m) (g : UndirectedTangle m n)
    (h : UndirectedTangle k n) : Prop :=
  ∃ (a₁ c₁ a₂ c₂ a c : ℕ) (S : FramedTangleB a₁ c₁) (T : FramedTangleB a₂ c₂)
    (U : FramedTangleB a c) (hS : _) (hT : _) (hU : _),
    f = mk S hS ∧ g = mk T hT ∧ h = mk U hU ∧ T.IsProduct S U

end UndirectedTangle

end FurtherNotions
