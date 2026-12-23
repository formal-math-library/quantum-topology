import Canon.ClassicalLanglands.Picard.Maps
import Canon.ClassicalLanglands.Picard.IdealModule

/-!
# Values of maps to the Picard stack

For many purposes it is enough to know the values of a map to the Picard stack up to isomorphism,
without their dependence on the point.

## Main definitions

* `ClassicalLanglands.HasPointValues a`: the value of `a` at a point `x` of `X` is `O(x)`.
* `ClassicalLanglands.HasTensorValues m`: the value of `m` at a pair of line bundles is their tensor
  product.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry ClassicalLanglands

namespace ClassicalLanglands

variable {k : CommRingCat.{u}} {X : Over (Spec k)}

/-- The value of `a` at a point `x` over `R` is `O(x)`: a line bundle on `X_R` whose tensor product
with the ideal sheaf of the graph `Spec R ⟶ X_R` of `x` is trivial. -/
def HasPointValues
    (a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) : Prop :=
  ∀ p : ((Scheme.schemePoints k).obj X).Elements,
    Nonempty (Scheme.Modules.tensorObj (bundleAt (a.obj p))
      (Scheme.Modules.idealModule (CartesianMonoidalCategory.lift
        (show (algSpec k).obj (op ((picardPrestack X).p.obj (a.obj p))) ⟶ X from
          ((Scheme.schemePoints k).obj X).map (eqToHom (a.w_obj p).symm) p.2) (𝟙 _)).left) ≅
      SheafOfModules.unit _)

/-- The value of `m` at a pair of line bundles `(L, M)` on `X_R` is `L ⊗ M`, the two bundles being
moved to the algebra of the value along the identity. -/
def HasTensorValues
    (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) : Prop :=
  ∀ P : (picardSquare X).obj,
    Nonempty (bundleAt (m.obj P) ≅ Scheme.Modules.tensorObj
      ((Scheme.Modules.pullback (X ◁ (algSpec k).map
        (eqToHom (((picardSquareFst X).w_obj P).trans (m.w_obj P).symm) :
          (picardPrestack X).p.obj ((picardSquareFst X).obj P) ⟶
            (picardPrestack X).p.obj (m.obj P)).op).left).obj
        (bundleAt ((picardSquareFst X).obj P)))
      ((Scheme.Modules.pullback (X ◁ (algSpec k).map
        (eqToHom (((picardSquareSnd X).w_obj P).trans (m.w_obj P).symm) :
          (picardPrestack X).p.obj ((picardSquareSnd X).obj P) ⟶
            (picardPrestack X).p.obj (m.obj P)).op).left).obj
        (bundleAt ((picardSquareSnd X).obj P))))

end ClassicalLanglands

namespace FurtherTheory

variable {k : CommRingCat.{u}} {X : Over (Spec k)}

/-- The value at a point `x` is `O(x)`: for the tests of `FurtherTheory.abelJacobi`, which ask for
nothing else. -/
abbrev AbelJacobiSanity.IsAbelJacobiMap
    (a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) : Prop :=
  HasPointValues a

/-- The value at a pair `(L, M)` is `L ⊗ M`: for the tests of `FurtherTheory.picardTensor`, which
ask for nothing else. -/
abbrev PicardTensorSanity.IsTensorMap
    (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) : Prop :=
  HasTensorValues m

end FurtherTheory
