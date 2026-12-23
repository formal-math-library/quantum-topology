import Canon.Lemmas.AlgebraicGeometry.QuotientStack.Criterion
import Canon.Lemmas.AlgebraicGeometry.QuotientStack.TrivialTorsors

/-!
# Quotient stacks exist

Let a smooth affine group scheme `G` act on a scheme `X`. The torsors under `G` with an equivariant
map to `X` form the quotient stack.

## Main results

* `AlgebraicGeometry.exists_isQuotientStack`: the quotient stack exists.
-/

open CategoryTheory Bicategory MonoidalCategory ClassicalLanglands

universe u

namespace AlgebraicGeometry

/-- **Quotient stacks exist.** For every action of a smooth affine group scheme on a scheme there is
a quotient stack, namely that of the torsors with an equivariant map to the scheme. -/
theorem exists_isQuotientStack {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X]
    [Smooth G.hom] [IsAffineHom G.hom] :
    ∃ (M : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
      (φ : Pseudofunctor.StrongTrans (actionPrestack.{u + 1} G X) M), IsQuotientStack φ := by
  have := Bun.isStackInGroupoids_equivariant (𝟙_ (Over S)) G X
  refine ⟨_, _, isQuotientStack_toFibres (Bun.ofActionPoint_comp_equivariantProj.{u + 1} (G := G)
    (X := X)) ‹_› fun T y ↦ ?_⟩
  obtain ⟨y, rfl⟩ := y
  obtain ⟨R, hR, h⟩ := Bun.exists_hom_total.{u + 1} y
  refine ⟨R, hR, fun T f hf ↦ ?_⟩
  obtain ⟨x, m, rfl⟩ := h f hf
  exact ⟨x, m, .map m⟩

end AlgebraicGeometry
