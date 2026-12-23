import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Yoneda

/-!
# The additive and the multiplicative group as affine group schemes

Over a commutative ring `k`, the functors `R ↦ (R, +)` and `R ↦ Rˣ` from commutative
`k`-algebras to groups, with the `k`-algebras `k[X]` and `k[T, T⁻¹]` that corepresent them.
They serve as examples wherever an affine group scheme is a group functor with a corepresentable
underlying functor.
-/

universe u

open CategoryTheory Polynomial LaurentPolynomial

namespace AlgebraicGeometry.AffineGroupScheme.PointsExample

variable (k : Type u) [CommRing k]

/-- The additive group `𝔾_a` over `k`: the functor `R ↦ (R, +)`, written multiplicatively. -/
def additiveGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Multiplicative R)
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative (φ.hom : _ →+ _))

/-- `k[X]` corepresents `𝔾_a`: a `k`-algebra map `k[X] → R` is its value at `X`. -/
noncomputable def additiveGroupCorep :
    (additiveGroup k ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k k[X]) where
  homEquiv {R} :=
    { toFun f := Multiplicative.ofAdd (f.hom X)
      invFun := fun (r : Multiplicative R) => CommAlgCat.ofHom (aeval r.toAdd)
      left_inv _ := CommAlgCat.hom_ext (Polynomial.algHom_ext (aeval_X _))
      right_inv := fun (r : Multiplicative R) => congrArg Multiplicative.ofAdd (aeval_X r.toAdd) }
  homEquiv_comp _ _ := rfl

instance : (additiveGroup k ⋙ forget GrpCat).IsCorepresentable :=
  (additiveGroupCorep k).isCorepresentable

/-- The multiplicative group `𝔾_m` over `k`: the functor `R ↦ Rˣ`. -/
def unitsGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of Rˣ
  map φ := GrpCat.ofHom (Units.map (φ.hom : _ →* _))

/-- The coordinate `T` of the Laurent polynomial ring, as a unit with inverse `T⁻¹`. -/
noncomputable def laurentUnit : k[T;T⁻¹]ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add, add_neg_cancel, T_zero]
  inv_val := by rw [← T_add, neg_add_cancel, T_zero]

/-- `k[T, T⁻¹]` corepresents `𝔾_m`: a `k`-algebra map `k[T, T⁻¹] → R` is the unit that `T`
goes to. -/
noncomputable def unitsGroupCorep :
    (unitsGroup k ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k k[T;T⁻¹]) where
  homEquiv {R} :=
    { toFun f := Units.map (f.hom : _ →* _) (laurentUnit k)
      invFun := fun (a : Rˣ) => CommAlgCat.ofHom
        (AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ a)))
      left_inv f := by
        refine CommAlgCat.hom_ext ((AddMonoidAlgebra.lift k R ℤ).symm.injective ?_)
        refine MonoidHom.ext_mint ?_
        rw [CommAlgCat.hom_ofHom, Equiv.symm_apply_apply, AddMonoidAlgebra.lift_symm_apply]
        simp only [MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one,
          Units.coeHom_apply, Units.coe_map]
        rfl
      right_inv := fun (a : Rˣ) => Units.ext (by
        change AddMonoidAlgebra.lift k R ℤ _ (AddMonoidAlgebra.single 1 1) = (a : R)
        rw [AddMonoidAlgebra.lift_single, one_smul]
        simp only [MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one,
          Units.coeHom_apply]) }
  homEquiv_comp _ _ := Units.ext rfl

instance : (unitsGroup k ⋙ forget GrpCat).IsCorepresentable :=
  (unitsGroupCorep k).isCorepresentable

end AlgebraicGeometry.AffineGroupScheme.PointsExample
