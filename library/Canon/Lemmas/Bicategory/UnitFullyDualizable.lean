/-
The unit of a monoidal bicategory is fully dualizable.
-/
import Canon.Lemmas.Bicategory.MapDualPair
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair

/-!
# The unit is fully dualizable

The unit is dual to itself by the left unitor and its inverse, which, being equivalences, have all
adjoints.

## Main results

* `CategoryTheory.Bicategory.MonoidalBicategory.isFullyDualizableObject_unit`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- The unit of a monoidal bicategory is fully dualizable. -/
theorem isFullyDualizableObject_unit : M.IsFullyDualizableObject M.tensorUnit.unit := by
  let I := M.tensorUnit.unit
  let el := M.tensorUnit.leftUnitor.appEquivalence I
  let er := M.tensorUnit.rightUnitor.appEquivalence I
  let l : M.tensorObj I I ⟶ I := M.tensorUnit.lApp I
  let li : I ⟶ M.tensorObj I I := M.tensorUnit.leftUnitor.inv.app I
  let ri : I ⟶ M.tensorObj I I := M.tensorUnit.rightUnitor.inv.app I
  let rl : ri ≫ l ≅ 𝟙 I := whiskerLeftIso ri M.unitorComparison ≪≫ er.counit
  let lr : li ≫ M.tensorUnit.rApp I ≅ 𝟙 I :=
    whiskerLeftIso li M.unitorComparison.symm ≪≫ el.counit
  refine ⟨⟨I, I, l, li, ?_, ?_⟩, rfl, HasAllAdjoints.hom el, HasAllAdjoints.inv el⟩
  · -- `(I ⊗ l•) ≫ a• ≫ (l ⊗ I)` is the identity, as `r ⊗ I` is `a ≫ (I ⊗ l)`
    let m : M.assocInvApp I I I ≫ M.tensorHom l (𝟙 I) ≅ M.tensorHom (𝟙 I) l :=
      whiskerLeftIso (M.assocInvApp I I I) (M.tensorHomIso M.unitorComparison (Iso.refl _) ≪≫
          (M.twoUnitors.middleApp I I).symm) ≪⊗≫
        whiskerRightIso (M.assocCounitIso I I I) (M.tensorHom (𝟙 I) l) ≪⊗≫
        Iso.refl (M.tensorHom (𝟙 I) l)
    let k : M.tensorHom (𝟙 I) li ≫ M.tensorHom (𝟙 I) l ≅ 𝟙 (M.tensorObj I I) :=
      tensorator M.tensor (𝟙 I) (𝟙 I) li l ≪≫
        M.tensorHomIso (λ_ (𝟙 I)) el.counit ≪≫ M.tensorIdIso I I
    exact show ri ≫ M.tensorHom (𝟙 I) li ≫ M.assocInvApp I I I ≫ M.tensorHom l (𝟙 I) ≫ l ≅ 𝟙 I
      from Iso.refl _ ≪⊗≫
      whiskerLeftIso (ri ≫ M.tensorHom (𝟙 I) li) (whiskerRightIso m l) ≪⊗≫
      whiskerLeftIso ri (whiskerRightIso k l) ≪⊗≫ rl
  · let k : M.tensorHom li (𝟙 I) ≫ M.tensorHom (M.tensorUnit.rApp I) (𝟙 I) ≅
        𝟙 (M.tensorObj I I) :=
      tensorator M.tensor li (M.tensorUnit.rApp I) (𝟙 I) (𝟙 I) ≪≫
        M.tensorHomIso lr (λ_ (𝟙 I)) ≪≫ M.tensorIdIso I I
    exact show li ≫ M.tensorHom li (𝟙 I) ≫ M.assocApp I M.tensorUnit.unit I ≫
        M.tensorHom (𝟙 I) (M.tensorUnit.lApp I) ≫ M.tensorUnit.rApp I ≅ 𝟙 I
      from Iso.refl _ ≪⊗≫
      whiskerLeftIso li (whiskerLeftIso (M.tensorHom li (𝟙 I))
        (whiskerRightIso (M.twoUnitors.middleApp I I) (M.tensorUnit.rApp I))) ≪⊗≫
      whiskerLeftIso li (whiskerRightIso k (M.tensorUnit.rApp I)) ≪⊗≫ lr

end CategoryTheory.Bicategory.MonoidalBicategory
