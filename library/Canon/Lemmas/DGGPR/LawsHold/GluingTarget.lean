import Canon.Lemmas.DGGPR.LawsHold.GluingAssoc
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.StatementNotions.DGGPR.GluingTarget

/-!
# Associativity of gluing, read backwards

A gluing of three pieces is one of the first two and the third as soon as it is one of the first
and the last two.

## Main results

* `DGGPR.DecoratedCobordism.IsGluing.assoc_symm`
-/

open CategoryTheory MonoidalCategory

universe v u

namespace DGGPR

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]
  {R S T U : DecoratedSurface K} {M : DecoratedCobordism R S} {N : DecoratedCobordism S T}
  {L : DecoratedCobordism T U} {X : DecoratedCobordism R T} {NL : DecoratedCobordism S U}
  {Z : DecoratedCobordism R U}

/-- **Gluing is associative**, read backwards. -/
theorem DecoratedCobordism.IsGluing.assoc_symm (h₁ : M.IsGluing N X) (h₂ : N.IsGluing L NL)
    (h : M.IsGluing NL Z) : X.IsGluing L Z := by
  obtain ⟨Z', hZ'⟩ := exists_isGluing X L
  exact StatementNotions.DGGPR.isGluing_of_isDiffeomorphic hZ'
    ((h₁.assoc h₂ hZ').isDiffeomorphic h)

end DGGPR
