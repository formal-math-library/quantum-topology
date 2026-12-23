/-
Functions on stated tangles that satisfy the defining rules of the stated skein algebra.
-/
import Canon.Skein.StatedAlgebra

/-!
# Invariants of stated tangles

A function on the stated tangles of a surface with values in an algebra obeys the rules of the
stated skein algebra when it does not see isotopy, turns stacking into the product, and satisfies
the four kinds of relations that define this algebra.

## Main definitions

* `Export.IsStatedSkeinInvariant o u v`: the function `v` obeys these rules at `q ^ (1/2) = u`.
-/

open scoped Manifold ContDiff

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

/-- The function `v` from the stated tangles of the oriented surface `S` to the `R`-algebra `B`
**obeys the rules of the stated skein algebra** at the unit `u`, in the role of `q ^ (1/2)`: it
satisfies what the defining relations, the unit and the product of that algebra impose on the
images of tangle classes, which is the hypothesis of its universal property.  In detail, it
takes one value on isotopic tangles and the value `1` on the empty tangle, and sends a stack to
the product, the upper tangle first.  At a crossing it is `u ^ 2` times the smoothing of weight
`q` plus `u ^ (-2)` times the other one; a trivial loop multiplies it by `-(u ^ 4 + u ^ (-4))`.
At the boundary, for two consecutive ends in positive order, a trivial arc with higher state `+`
and lower state `-` multiplies it by `u⁻¹`, a trivial arc with two equal states makes it zero,
and strands with states `-` above `+` give `u ^ 4` times the exchanged states plus `u⁻¹` times
the cap.

See more: le-triangular p.7
Convention: the predicate is the page's relations (10)-(13), unit and stacking product read on a function on tangles with values in an R-algebra, not the module; u is q^(1/2), states + and - are 1 and -1 of ℤ, tangles, pictures and positive order are those of `Skein.StatedSkein`. -/
structure IsStatedSkeinInvariant (o : Manifold.Orientation I S) (u : Rˣ)
    (v : Skein.StatedSurfaceTangle I S → B) : Prop where
  /-- Isotopic stated tangles have the same value. -/
  isotopic : ∀ T T', Skein.StatedTangle.IsotopicB T T' → v T = v T'
  /-- The empty tangle has the value `1`. -/
  empty : v (Skein.StatedTangle.empty I (I.boundary S) ℤˣ) = 1
  /-- Stacking becomes multiplication. -/
  stack : ∀ T₁ T₂, v (Skein.StatedTangle.stack T₁ T₂) = v T₁ * v T₂
  /-- The skein relation at a crossing. -/
  skein : ∀ Tp TA TB, Skein.StatedTangle.IsSkeinTriple o Tp TA TB →
    v Tp = ((u ^ 2 : Rˣ) : R) • v TA + (((u ^ 2)⁻¹ : Rˣ) : R) • v TB
  /-- A trivial loop multiplies the value by `-(u ^ 4 + u ^ (-4))`. -/
  loop : ∀ T T', Skein.StatedTangle.IsTrivialLoopUnion o T T' →
    v T' = -(((u ^ 4 : Rˣ) : R) + (((u ^ 4)⁻¹ : Rˣ) : R)) • v T
  /-- A trivial arc with higher state `+` and lower state `-` multiplies the value by `u⁻¹`. -/
  trivialArc : ∀ T T', Skein.StatedTangle.IsTrivialArcUnion o 1 (-1) T T' →
    v T' = ((u⁻¹ : Rˣ) : R) • v T
  /-- A trivial arc with two equal states makes the value zero. -/
  trivialArc_same : ∀ ε T T', Skein.StatedTangle.IsTrivialArcUnion o ε ε T T' → v T' = 0
  /-- The exchange of the states of two consecutive ends. -/
  stateExchange : ∀ T₁ T₂ T₃, Skein.StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃ →
    v T₁ = ((u ^ 4 : Rˣ) : R) • v T₂ + ((u⁻¹ : Rˣ) : R) • v T₃

end Export
