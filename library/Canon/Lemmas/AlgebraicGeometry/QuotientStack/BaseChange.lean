import Canon.Lemmas.AlgebraicGeometry.QuotientStack.Atlas
import Canon.Lemmas.AlgebraicGeometry.StackBaseChange

/-!
# The base change of a quotient stack

Let a smooth affine group scheme `G` act on a separated scheme `X`. A map from a scheme `T` to the
base change of the quotient stack to a scheme `Z` is smooth if and only if its base change to the
product of `X` and `Z` is.

## Main results

* `AlgebraicGeometry.IsQuotientStack.isSchematicAt_baseProjection_iff`: the points of the space that
  are smooth over the base change of the quotient stack.
-/

open CategoryTheory Bicategory Limits Opposite CartesianMonoidalCategory MonoidalCategory
open Pseudofunctor.CoGrothendieck
open scoped MonObj

noncomputable section

universe w u

namespace AlgebraicGeometry.IsQuotientStack

open ActionPoint

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X]
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, max u w}}
  {φ : Pseudofunctor.StrongTrans (actionPrestack.{w} G X) F} (hφ : IsQuotientStack φ)

include hφ

set_option backward.isDefEq.respectTransparency.types false in
/-- **Smooth maps to the base change of a quotient stack.** A point `x` of the space over `T` and a
map `r` from `T` to `Z` give a map from `T` to the base change of the quotient stack to `Z`. It is
smooth if and only if the map that takes `(t, g)` to `(g • x t, r t)` is smooth. -/
theorem isSchematicAt_baseProjection_iff [IsAffineHom G.hom] [IsSeparated X.hom] {T Z : Over S}
    (x : T ⟶ X) (r : T ⟶ Z) :
    ((forget F).baseProjection Z).IsSchematicAt @Smooth
        (CostructuredArrow.mk (Y := (map φ).obj (total x)) r) ↔
      Smooth (lift (snd T G • (fst T G ≫ x)) (fst T G ≫ r)).left := by
  have := hφ.isFiberedInGroupoids_forget
  obtain ⟨hx⟩ := hφ.nonempty_isLimit x
  exact Functor.isSchematicAt_baseProjection_iff hφ.isAlgebraicStack.hasSchematicDiagonal
    hφ.isSchematicAt_total_id
    (tensorProductIsBinaryProduct X Z) (t := CostructuredArrow.mk (Y := (map φ).obj (total x)) r)
    (φ := (map φ).map (totalSnd x)) (ψ := (map φ).map (totalFst x)) (BinaryFan.isLimitFlip hx)
    (g := lift (snd T G • (fst T G ≫ x)) (fst T G ≫ r)) (lift_fst _ _) (lift_snd _ _)

end AlgebraicGeometry.IsQuotientStack
