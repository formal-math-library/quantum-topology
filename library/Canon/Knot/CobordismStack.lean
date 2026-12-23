/-
Stacking of link cobordisms.
-/
import Canon.Knot.Cobordism
import Canon.Lemmas.Knot.Cobordism.StackData

/-!
# Stacking link cobordisms

A link cobordism from `L₀` to `L₁` and one from `L₁` to `L₂` are stacked to a link cobordism from
`L₀` to `L₂`: the first one is squeezed into `ℝ³ × [0, 1 / 2]` and the second one into
`ℝ³ × [1 / 2, 1]`.  This is the composition of link cobordisms.

## Main definitions

* `Knot.LinkCobordism.stack S S'`: the cobordism `S` followed by the cobordism `S'`.
-/

open scoped Manifold ContDiff

namespace Knot

namespace LinkCobordism

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- The stack of two link cobordisms, the composite of `S` from `L₀` to `L₁` and `S'` from `L₁`
to `L₂`: the surface of `S`, with all heights halved, followed by the surface of `S'`, with its
heights `t` replaced by `(t + 1) / 2`.  The two parts meet along `L₁` at the height `1 / 2`, where
both are cylinders over `L₁`, so that the union is a smooth surface.  The orientation is given by
the pairs of forms of `S` and of `S'`, pulled back by the two changes of height. -/
noncomputable def stack (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    LinkCobordism L₀ L₂ where
  carrier := {p | p.2 ≤ 1 / 2 ∧ (p.1, 2 * p.2) ∈ S.carrier} ∪
    {p | 1 / 2 ≤ p.2 ∧ (p.1, 2 * p.2 - 1) ∈ S'.carrier}
  coframe p :=
    if p.2 ≤ 1 / 2 then rescaleCoframe 2 (S.coframe (p.1, 2 * p.2))
    else rescaleCoframe 2 (S'.coframe (p.1, 2 * p.2 - 1))
  exists_chart' := stack_exists_chart S S'
  isCompact' := stack_isCompact S S'
  bottom' := stack_bottom S S'
  top' := stack_top S S'

end LinkCobordism

end Knot
