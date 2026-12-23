/-
The structure 1-cells of a bicategory of bordisms, compared with those of the bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Forget.Lines

/-!
# Structure 1-cells, compared

The associator, the unitors and the braiding of a bicategory of bordisms, and their inverses, are
products over the canonical bijections of disjoint unions, as are those of
`BordismB.BordismBicat m`.  So each is compared with the matching one by an isomorphism which
keeps the collars.

## Main definitions

* `BordismB.MonoidalCells.assocCmp`, `assocInvCmp`, `leftUnitorCmp`, `leftUnitorInvCmp`,
  `rightUnitorCmp`, `rightUnitorInvCmp`, `braidCmp`, `braidInvCmp`: the comparisons.

## Main results

* `BordismB.MonoidalCells.obj_unit_eq`: the manifold of the unit is the unit.
* `BordismB.MonoidalCells.isStrict_assocCmp` and its variants: the comparisons keep the collars.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismB

namespace MonoidalCells

open Oriented Oriented.CobBicat

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a b c : M.carrier}
  {X Y Z : (BordismBicat m).carrier}

include K

/-- The manifold of the unit is the unit. -/
theorem obj_unit_eq :
    obj M.monoidal.tensorUnit.unit = (BordismBicat m).monoidal.tensorUnit.unit :=
  K.obj_unit

/-- The bordism of a product over a map, read between other manifolds, is a product over it. -/
theorem isProductOver_bord (hx : obj a = X) (hy : obj b = Y) {f : a ⟶ b} {α β : Type}
    {e : α → β} (h : IsProductOver (hom f) e) :
    IsProductOver (M := CobBicat.as X) (N := CobBicat.as Y) (K.bord hx hy f) e := by
  subst hx hy
  exact h

/-- The associators are compared. -/
theorem exists_assocCmp (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z) :
    ∃ i : K.bord (K.obj_tensor_eq (K.obj_tensor_eq hx hy) hz)
        (K.obj_tensor_eq hx (K.obj_tensor_eq hy hz)) (M.monoidal.assocApp a b c) ≅
          (BordismBicat m).monoidal.assocApp X Y Z, IsStrict i := by
  subst hx hy hz
  exact exists_isStrict (K.isProductOver_bord _ _ (K.hom_assoc a b c).1)
    ((BordismBicat.monoidalCells m).hom_assoc _ _ _).1

/-- The inverse associators are compared. -/
theorem exists_assocInvCmp (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z) :
    ∃ i : K.bord (K.obj_tensor_eq hx (K.obj_tensor_eq hy hz))
        (K.obj_tensor_eq (K.obj_tensor_eq hx hy) hz) (M.monoidal.assocInvApp a b c) ≅
          (BordismBicat m).monoidal.assocInvApp X Y Z, IsStrict i := by
  subst hx hy hz
  exact exists_isStrict (K.isProductOver_bord _ _ (K.hom_assoc a b c).2)
    ((BordismBicat.monoidalCells m).hom_assoc _ _ _).2

/-- The left unitors are compared. -/
theorem exists_leftUnitorCmp (hx : obj a = X) :
    ∃ i : K.bord (K.obj_tensor_eq K.obj_unit_eq hx) hx (M.monoidal.tensorUnit.lApp a) ≅
      (BordismBicat m).monoidal.tensorUnit.lApp X, IsStrict i := by
  subst hx
  exact exists_isStrict (K.isProductOver_bord _ _ (K.hom_leftUnitor a).1)
    ((BordismBicat.monoidalCells m).hom_leftUnitor _).1

/-- The inverse left unitors are compared. -/
theorem exists_leftUnitorInvCmp (hx : obj a = X) :
    ∃ i : K.bord hx (K.obj_tensor_eq K.obj_unit_eq hx)
        (M.monoidal.tensorUnit.leftUnitor.inv.app a) ≅
      (BordismBicat m).monoidal.tensorUnit.leftUnitor.inv.app X, IsStrict i := by
  subst hx
  exact exists_isStrict (K.isProductOver_bord _ _ (K.hom_leftUnitor a).2)
    ((BordismBicat.monoidalCells m).hom_leftUnitor _).2

/-- The right unitors are compared. -/
theorem exists_rightUnitorCmp (hx : obj a = X) :
    ∃ i : K.bord (K.obj_tensor_eq hx K.obj_unit_eq) hx (M.monoidal.tensorUnit.rApp a) ≅
      (BordismBicat m).monoidal.tensorUnit.rApp X, IsStrict i := by
  subst hx
  exact exists_isStrict (K.isProductOver_bord _ _ (K.hom_rightUnitor a).1)
    ((BordismBicat.monoidalCells m).hom_rightUnitor _).1

/-- The inverse right unitors are compared. -/
theorem exists_rightUnitorInvCmp (hx : obj a = X) :
    ∃ i : K.bord hx (K.obj_tensor_eq hx K.obj_unit_eq) (M.rightUnitorInvApp a) ≅
      (BordismBicat m).rightUnitorInvApp X, IsStrict i := by
  subst hx
  exact exists_isStrict (K.isProductOver_bord _ _ (K.hom_rightUnitor a).2)
    ((BordismBicat.monoidalCells m).hom_rightUnitor _).2

/-- The braidings are compared. -/
theorem exists_braidCmp (hx : obj a = X) (hy : obj b = Y) :
    ∃ i : K.bord (K.obj_tensor_eq hx hy) (K.obj_tensor_eq hy hx)
        (M.symmetric.braiding.bApp a b) ≅ (BordismBicat m).symmetric.braiding.bApp X Y,
      IsStrict i := by
  subst hx hy
  exact exists_isStrict (K.isProductOver_bord _ _ (K.hom_braiding a b).1)
    ((BordismBicat.monoidalCells m).hom_braiding _ _).1

/-- The inverse braidings are compared. -/
theorem exists_braidInvCmp (hx : obj a = X) (hy : obj b = Y) :
    ∃ i : K.bord (K.obj_tensor_eq hy hx) (K.obj_tensor_eq hx hy)
        (M.symmetric.braiding.bInvApp a b) ≅ (BordismBicat m).symmetric.braiding.bInvApp X Y,
      IsStrict i := by
  subst hx hy
  exact exists_isStrict (K.isProductOver_bord _ _ (K.hom_braiding a b).2)
    ((BordismBicat.monoidalCells m).hom_braiding _ _).2

/-- The comparison of the associator. -/
def assocCmp (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z) :
    K.bord (K.obj_tensor_eq (K.obj_tensor_eq hx hy) hz)
        (K.obj_tensor_eq hx (K.obj_tensor_eq hy hz)) (M.monoidal.assocApp a b c) ≅
      (BordismBicat m).monoidal.assocApp X Y Z :=
  (K.exists_assocCmp hx hy hz).choose

/-- The comparison of the inverse associator. -/
def assocInvCmp (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z) :
    K.bord (K.obj_tensor_eq hx (K.obj_tensor_eq hy hz))
        (K.obj_tensor_eq (K.obj_tensor_eq hx hy) hz) (M.monoidal.assocInvApp a b c) ≅
      (BordismBicat m).monoidal.assocInvApp X Y Z :=
  (K.exists_assocInvCmp hx hy hz).choose

/-- The comparison of the left unitor. -/
def leftUnitorCmp (hx : obj a = X) :
    K.bord (K.obj_tensor_eq K.obj_unit_eq hx) hx (M.monoidal.tensorUnit.lApp a) ≅
      (BordismBicat m).monoidal.tensorUnit.lApp X :=
  (K.exists_leftUnitorCmp hx).choose

/-- The comparison of the inverse left unitor. -/
def leftUnitorInvCmp (hx : obj a = X) :
    K.bord hx (K.obj_tensor_eq K.obj_unit_eq hx)
        (M.monoidal.tensorUnit.leftUnitor.inv.app a) ≅
      (BordismBicat m).monoidal.tensorUnit.leftUnitor.inv.app X :=
  (K.exists_leftUnitorInvCmp hx).choose

/-- The comparison of the right unitor. -/
def rightUnitorCmp (hx : obj a = X) :
    K.bord (K.obj_tensor_eq hx K.obj_unit_eq) hx (M.monoidal.tensorUnit.rApp a) ≅
      (BordismBicat m).monoidal.tensorUnit.rApp X :=
  (K.exists_rightUnitorCmp hx).choose

/-- The comparison of the inverse right unitor. -/
def rightUnitorInvCmp (hx : obj a = X) :
    K.bord hx (K.obj_tensor_eq hx K.obj_unit_eq) (M.rightUnitorInvApp a) ≅
      (BordismBicat m).rightUnitorInvApp X :=
  (K.exists_rightUnitorInvCmp hx).choose

/-- The comparison of the braiding. -/
def braidCmp (hx : obj a = X) (hy : obj b = Y) :
    K.bord (K.obj_tensor_eq hx hy) (K.obj_tensor_eq hy hx) (M.symmetric.braiding.bApp a b) ≅
      (BordismBicat m).symmetric.braiding.bApp X Y :=
  (K.exists_braidCmp hx hy).choose

/-- The comparison of the inverse braiding. -/
def braidInvCmp (hx : obj a = X) (hy : obj b = Y) :
    K.bord (K.obj_tensor_eq hy hx) (K.obj_tensor_eq hx hy) (M.symmetric.braiding.bInvApp a b) ≅
      (BordismBicat m).symmetric.braiding.bInvApp X Y :=
  (K.exists_braidInvCmp hx hy).choose

/-- The comparison of the associator keeps the collars. -/
theorem isStrict_assocCmp (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z) :
    IsStrict (K.assocCmp hx hy hz) :=
  (K.exists_assocCmp hx hy hz).choose_spec

/-- The comparison of the inverse associator keeps the collars. -/
theorem isStrict_assocInvCmp (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z) :
    IsStrict (K.assocInvCmp hx hy hz) :=
  (K.exists_assocInvCmp hx hy hz).choose_spec

/-- The comparison of the left unitor keeps the collars. -/
theorem isStrict_leftUnitorCmp (hx : obj a = X) : IsStrict (K.leftUnitorCmp hx) :=
  (K.exists_leftUnitorCmp hx).choose_spec

/-- The comparison of the inverse left unitor keeps the collars. -/
theorem isStrict_leftUnitorInvCmp (hx : obj a = X) : IsStrict (K.leftUnitorInvCmp hx) :=
  (K.exists_leftUnitorInvCmp hx).choose_spec

/-- The comparison of the right unitor keeps the collars. -/
theorem isStrict_rightUnitorCmp (hx : obj a = X) : IsStrict (K.rightUnitorCmp hx) :=
  (K.exists_rightUnitorCmp hx).choose_spec

/-- The comparison of the inverse right unitor keeps the collars. -/
theorem isStrict_rightUnitorInvCmp (hx : obj a = X) : IsStrict (K.rightUnitorInvCmp hx) :=
  (K.exists_rightUnitorInvCmp hx).choose_spec

/-- The comparison of the braiding keeps the collars. -/
theorem isStrict_braidCmp (hx : obj a = X) (hy : obj b = Y) : IsStrict (K.braidCmp hx hy) :=
  (K.exists_braidCmp hx hy).choose_spec

/-- The comparison of the inverse braiding keeps the collars. -/
theorem isStrict_braidInvCmp (hx : obj a = X) (hy : obj b = Y) : IsStrict (K.braidInvCmp hx hy) :=
  (K.exists_braidInvCmp hx hy).choose_spec

end MonoidalCells

end BordismB
