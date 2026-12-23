import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic

namespace CategoryTheory.MultiBasicZeroModel

open MonoidalCategory Limits

/-- The zero category: a single object. -/
structure ZeroCat : Type where

instance : Category.{0} ZeroCat where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- Every object of `ZeroCat` is zero. -/
theorem isZero (X : ZeroCat) : IsZero X :=
  ⟨fun _ => ⟨⟨⟨PUnit.unit⟩, fun _ => rfl⟩⟩, fun _ => ⟨⟨⟨PUnit.unit⟩, fun _ => rfl⟩⟩⟩

instance : Preadditive ZeroCat where
  homGroup _ _ := inferInstanceAs (AddCommGroup PUnit)

instance (k : Type) [Field k] : Linear k ZeroCat where
  homModule _ _ := inferInstanceAs (Module k PUnit)

/-- The limit cone on a one-point apex. -/
def limitCone {J : Type} [SmallCategory J] (F : J ⥤ ZeroCat) : LimitCone F where
  cone := { pt := ⟨⟩, π := { app := fun _ => PUnit.unit } }
  isLimit := { lift := fun _ => PUnit.unit }

/-- The colimit cocone on a one-point apex. -/
def colimitCocone {J : Type} [SmallCategory J] (F : J ⥤ ZeroCat) : ColimitCocone F where
  cocone := { pt := ⟨⟩, ι := { app := fun _ => PUnit.unit } }
  isColimit := { desc := fun _ => PUnit.unit }

instance : HasLimitsOfSize.{0, 0} ZeroCat :=
  ⟨fun _ _ => ⟨fun F => HasLimit.mk (limitCone F)⟩⟩

instance : HasColimitsOfSize.{0, 0} ZeroCat :=
  ⟨fun _ _ => ⟨fun F => HasColimit.mk (colimitCocone F)⟩⟩

instance {X Y : ZeroCat} (f : X ⟶ Y) : IsIso f :=
  ⟨⟨PUnit.unit, rfl, rfl⟩⟩

instance : Abelian ZeroCat := Abelian.ofCoimageImageComparisonIsIso

instance : MonoidalCategory ZeroCat where
  tensorObj _ _ := ⟨⟩
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  tensorUnit := ⟨⟩
  associator _ _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  leftUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  rightUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

instance : MonoidalPreadditive ZeroCat where

instance (k : Type) [Field k] : MonoidalLinear k ZeroCat where

/-- Every pair of objects is an exact pairing. -/
instance (X Y : ZeroCat) : ExactPairing X Y where
  coevaluation' := PUnit.unit
  evaluation' := PUnit.unit

instance : RigidCategory ZeroCat where
  rightDual _ := { rightDual := ⟨⟩ }
  leftDual _ := { leftDual := ⟨⟩ }

instance (k : Type) [Field k] : IsMultifusionCategory k ZeroCat where
  finiteDimensional_hom _ _ := inferInstanceAs (FiniteDimensional k PUnit)
  exists_iso_biproduct_simple _ :=
    ⟨0, Fin.elim0, fun i => i.elim0, ⟨⟨PUnit.unit, PUnit.unit, rfl, rfl⟩⟩⟩
  exists_simple_representatives :=
    ⟨0, Fin.elim0, fun X _ => ((Simple.not_isZero X) (isZero X)).elim⟩

end CategoryTheory.MultiBasicZeroModel
