import Mathlib.Combinatorics.Quiver.Basic

/-!
# Quivers given by source and target maps

Mathlib's `Quiver V` attaches a type of arrows to every ordered pair of vertices in `V`. Many
sources instead present a quiver as a quadruple `(I₀, I₁, s, t)`: one set of vertices, one set of
arrows, and the two maps sending an arrow to its source and to its target. This file holds that
presentation and its translation to Mathlib's.

## Main definitions

* `SourceTargetQuiver`: the quadruple `(I₀, I₁, s, t)`.
* `SourceTargetQuiver.Hom`: the arrows with a given source and target.
* `SourceTargetQuiver.toQuiver`: the Mathlib quiver on the vertices.
-/

universe u v

set_option linter.checkUnivs false in
/-- A quiver `(I₀, I₁, s, t)`: a type `I₀` of vertices, a type `I₁` of arrows, and two maps
`s t : I₁ → I₀` giving the source and the target of each arrow. No condition is imposed: distinct
arrows may have the same source and the same target, and the source of an arrow may be its target.

See more: rouquier-2-kac-moody p.7
See more: schommer-pries-dualizability-low-dimensional p.25 -/
structure SourceTargetQuiver where
  /-- The vertices. -/
  I₀ : Type u
  /-- The arrows. -/
  I₁ : Type v
  /-- The source of an arrow. -/
  s : I₁ → I₀
  /-- The target of an arrow. -/
  t : I₁ → I₀

namespace SourceTargetQuiver

/-- The arrows of `Q` with source `a` and target `b`. -/
def Hom (Q : SourceTargetQuiver.{u, v}) (a b : Q.I₀) : Type v :=
  {e : Q.I₁ // Q.s e = a ∧ Q.t e = b}

/-- The Mathlib quiver on the vertices of `Q`: the arrows from `a` to `b` are the arrows of `Q`
with source `a` and target `b`. -/
@[reducible]
def toQuiver (Q : SourceTargetQuiver.{u, v}) : Quiver.{v} Q.I₀ :=
  ⟨Q.Hom⟩

end SourceTargetQuiver
