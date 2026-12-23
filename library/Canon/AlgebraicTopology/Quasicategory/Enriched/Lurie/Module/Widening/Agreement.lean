import Canon.AlgebraicTopology.Quasicategory.Enriched.Lurie.Module

/-!
# The objects of the right module operad

The condition on an object of `RM` is the disjunction that defines it: the constant simplex at
`1`, or the simplex with value `0` at `0` and `1` everywhere else.
-/

namespace SSet.PlanarModuleAgreement

open CategoryTheory Simplicial

/-- An object `X` of `Simp(Δ¹)` lies in `RM` iff the simplex `X.2` is the constant simplex at `1`,
or it takes the value `0` at `0` and the value `1` at every `j ≠ 0`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.4.
Catalogue: ht-def-right-module. -/
theorem isPlanarRMObject_iff (X : Functor.Elements (Δ[1] : SSet.{0})) :
    IsPlanarRMObject X ↔
      X.2 = stdSimplex.const 1 1 X.1 ∨
        ((stdSimplex.objEquiv X.2).toOrderHom 0 = 0 ∧
          ∀ j : Fin (X.1.unop.len + 1), j ≠ 0 → (stdSimplex.objEquiv X.2).toOrderHom j = 1) := by
  obtain ⟨n, x⟩ := X
  constructor
  · intro h
    rcases Fin.exists_fin_two.mp ⟨_, rfl⟩ with h0 | h0
    · exact Or.inr ⟨h0, h⟩
    · left
      apply stdSimplex.objEquiv.injective
      ext j
      by_cases hj : j = 0
      · subst hj
        exact congrArg Fin.val h0
      · exact congrArg Fin.val (h j hj)
  · rintro (hx | ⟨-, h⟩)
    · change x = stdSimplex.const 1 1 n at hx
      subst hx
      intro j _
      rfl
    · exact h

end SSet.PlanarModuleAgreement
