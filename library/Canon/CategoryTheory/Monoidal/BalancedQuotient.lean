import Canon.AlgebraicGeometry.Group.Torsor
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Quotients by a group and twisted products of spaces

Let a group object `K` act on a space `L` from the right and on a space `Y` from the left. The
twisted product `L ×^K Y` is the quotient of `L × Y` by `(l g, y) ∼ (l, g y)`. It maps to `L/K`,
with fibre `Y`.

## Main definitions

* `ComplementaryLemmas.BalancedQuotient K L Y X Z`: the quotients `X = L/K` and `Z = L ×^K Y`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The quotient `X = L/K` of a space `L` by the right action of a group object `K`, and the
quotient `Z = L ×^K Y` of `L × Y` by `(l g, y) ∼ (l, g y)`, for a space `Y` with a left action of
`K`. -/
structure BalancedQuotient (K : C) [GrpObj K] (L : C) [RightActObj K L] (Y : C) [ModObj K Y]
    (X Z : C) where
  /-- The quotient map `L ⟶ L/K`. -/
  π : L ⟶ X
  /-- `π (l g) = π l`. -/
  act_π : (RightActObj.act : L ⊗ K ⟶ L) ≫ π = fst L K ≫ π
  /-- `X` is the quotient of `L` by `K`. -/
  isColimit_π : Nonempty (IsColimit (Cofork.ofπ π act_π))
  /-- The quotient map `L × Y ⟶ L ×^K Y`. -/
  q : L ⊗ Y ⟶ Z
  /-- `[l g, y] = [l, g y]`. -/
  act_q : (RightActObj.act : L ⊗ K ⟶ L) ▷ Y ≫ q = ((α_ L K Y).hom ≫ L ◁ γ[K, Y]) ≫ q
  /-- `Z` is the quotient of `L × Y` by `(l g, y) ∼ (l, g y)`. -/
  isColimit_q : Nonempty (IsColimit (Cofork.ofπ q act_q))

namespace BalancedQuotient

variable {K L Y X Z : C} [GrpObj K] [RightActObj K L] [ModObj K Y] (d : BalancedQuotient K L Y X Z)

lemma lift_act_π {T : C} (l : T ⟶ L) (g : T ⟶ K) :
    (lift l g ≫ RightActObj.act) ≫ d.π = l ≫ d.π := by
  rw [Category.assoc, d.act_π, lift_fst_assoc]

lemma lift_act_q {T : C} (l : T ⟶ L) (g : T ⟶ K) (y : T ⟶ Y) :
    lift (lift l g ≫ RightActObj.act) y ≫ d.q = lift l (g • y) ≫ d.q := by
  have h := lift (lift l g) y ≫= d.act_q
  rw [lift_whiskerRight_assoc, Category.assoc, lift_lift_associator_hom_assoc,
    lift_whiskerLeft_assoc] at h
  exact h

end BalancedQuotient

end ComplementaryLemmas
