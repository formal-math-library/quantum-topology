import Canon.Lemmas.EtaleDuality.BaseChange
import Canon.Lemmas.GeometricCanonicalBasis.BaseChangeShift

/-!
# Base change maps commute with shifts

The isomorphisms between the direct images of complexes of étale sheaves along compositions and the
base change maps commute with shifts.
-/

universe u

open CategoryTheory AlgebraicGeometry ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

attribute [local instance] commShiftRightDerivedFunctorPlus

variable {κ : Type u} [CommRing κ] {X Y Z X' Y' : Scheme.{u}}

instance {g : Z ⟶ Y} {f : Y ⟶ X} {k : Z ⟶ X} (w : g ≫ f = k) :
    NatTrans.CommShift (pushComp (κ := κ) w).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    ((rightDerivedFunctorPlusCompIso (EtaleSheaf.push κ g) (EtaleSheaf.push κ f)).hom ≫
      (rightDerivedFunctorPlusCongr (EtaleSheaf.pushComp w)).hom) ℤ)

variable {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X} (w : g' ≫ f = f' ≫ g)

instance : NatTrans.CommShift (pushSquareIso (κ := κ) w).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (_ ≫ _) ℤ)

/-- The base change map commutes with shifts. -/
instance : NatTrans.CommShift (baseChange (κ := κ) w) ℤ :=
  commShift_mate _ _ _

end EtaleDuality.EtaleComplex
