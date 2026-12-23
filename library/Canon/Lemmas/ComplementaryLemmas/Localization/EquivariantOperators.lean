import Canon.RepresentationTheory.Lie.Localization.EquivariantOperators

/-!
# Equivariant modules over the differential operators on an affine group

Maps of modules over the equivariant operators commute with the differential operators, with the
action of the subgroup and with scalars.
-/

universe u

noncomputable section

open CategoryTheory HopfAlgebra
open scoped ModuleCat

namespace ComplementaryLemmas.RegularFunctions

variable {k G : Type u} [Field k] [Group G] {S : RegularFunctions k G} {B : Subgroup G}
  {M N : ModuleCat.{u} (S.EquivariantOperators B)}

/-- An element `b` of `B` and a differential operator `P` satisfy `b P = (R P R⁻¹) b`, for the right
translation `R` by `b`. -/
theorem ofGroup_mul_ofOperator (b : B) (P : S.Operators) :
    S.ofGroup B b * S.ofOperator B P = S.ofOperator B (b • P) * S.ofGroup B b := by
  have h : (SkewMonoidAlgebra.single b 1 * SkewMonoidAlgebra.single 1 P :
      SkewMonoidAlgebra S.Operators B) =
      SkewMonoidAlgebra.single 1 (b • P) * SkewMonoidAlgebra.single b 1 := by
    simp [SkewMonoidAlgebra.single_mul_single]
  exact h

/-- A map of modules commutes with the action of `B`. -/
theorem map_translation (g : M ⟶ N) (b : B) (x : M) :
    g.hom (translation M b x) = translation N b (g.hom x) :=
  g.hom.map_smul (S.ofGroup B b) x

/-- A map of modules commutes with differential operators. -/
theorem map_operator (g : M ⟶ N) (P : S.Operators) (x : M) :
    g.hom (operator M P x) = operator N P (g.hom x) :=
  g.hom.map_smul (S.ofOperator B P) x

/-- A map of modules is linear over the field. -/
theorem map_scalar (g : M ⟶ N) (c : k) (x : M) : g.hom (c • x) = c • g.hom x :=
  g.hom.map_smul (algebraMap k (S.EquivariantOperators B) c) x

/-- A map of modules, as a linear map over the field. -/
def toLinearMap (g : M ⟶ N) : M →ₗ[k] N where
  toFun := g.hom
  map_add' := map_add g.hom
  map_smul' := map_scalar g

end ComplementaryLemmas.RegularFunctions
