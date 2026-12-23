import Canon.Lemmas.ComplementaryLemmas.ConstantGroup.Equivalence

/-!
# Tests for bundles under a constant group scheme

The library has two categories of families of principal bundles: `AlgebraicGeometry.Bun` for a group
scheme over `X`, and `ClassicalLanglands.Bun` for a group scheme over the base. They agree for the
constant group scheme.
-/

namespace AlgebraicGeometry.BunG

universe u

open CategoryTheory Limits

attribute [local instance] Over.grpObjMkPullbackSnd

variable {X S G : Scheme.{u}} (p : X ⟶ S) (f : G ⟶ S) [GrpObj (Over.mk f)]

/-- The stack `Bun_G` of `X` is the stack of families of torsors under `G` on `X`, by a functor that
keeps the base of a family.
Catalogue: rt-def-moduli-stack-g-bundles-4. -/
theorem exists_isEquivalence_bun :
    ∃ F : BunG p f ⥤ ClassicalLanglands.Bun (Over.mk p) (Over.mk f),
      F.IsEquivalence ∧ ∀ a, (F.obj a).base = a.base :=
  ⟨ComplementaryLemmas.ConstantGroup.toBun p f, ComplementaryLemmas.ConstantGroup.isEquivalence_toBun p f,
    fun _ => rfl⟩

end AlgebraicGeometry.BunG
