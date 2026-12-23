/-
The reversed tensor product of a semistrict monoidal 2-category, and bending on the left.
-/
import Canon.Lemmas.Bicategory.Semistrict.Basic
import Canon.Lemmas.Bicategory.Semistrict.FoldEquivalence
import Canon.CategoryTheory.Bicategory.Semistrict.Spherical

/-!
# Bending a 1-morphism with a fold on the left

With the reversed tensor product `A ⊠' X = X ⊠ A` a semistrict monoidal 2-category is again one,
the left tensor products becoming the right ones and the interchangers being inverted.  So a
statement on bending to the right has a mirror image on bending to the left.  In a pivotal
2-category the folds of a dual object then give two equivalences: `f ↦ e_{X#} ∘ (f ⊠ X)` on the
1-morphisms into `X#`, and `f ↦ e_{X#} ∘ (X# ⊠ f)` on those into `X`.

## Main results

* `CategoryTheory.Bicategory.SemistrictMonoidal.reverse`: the reversed tensor product.
* `CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal.isEquivalence_bendDual`,
  `Pivotal.isEquivalence_bendLeft`: the two equivalences.
-/

namespace CategoryTheory.Bicategory.SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- The semistrict monoidal 2-category with the reversed tensor product. -/
def reverse (M : SemistrictMonoidal B) : SemistrictMonoidal B where
  tensorObj A X := M.tensorObj X A
  tensorUnit := M.tensorUnit
  tensorLeft A := M.tensorRight A
  tensorRight A := M.tensorLeft A
  tensorLeft_id := M.tensorRight_id
  tensorLeft_comp := M.tensorRight_comp
  tensorLeft_whiskerLeft := M.tensorRight_whiskerLeft
  tensorLeft_whiskerRight := M.tensorRight_whiskerRight
  tensorRight_id := M.tensorLeft_id
  tensorRight_comp := M.tensorLeft_comp
  tensorRight_whiskerLeft := M.tensorLeft_whiskerLeft
  tensorRight_whiskerRight := M.tensorLeft_whiskerRight
  tensorObj_unit_left := M.tensorObj_unit_right
  tensorObj_unit_right := M.tensorObj_unit_left
  tensorObj_assoc A X Y := (M.tensorObj_assoc Y X A).symm
  tensorLeft_unit := M.tensorRight_unit
  tensorRight_unit := M.tensorLeft_unit
  tensorLeft_tensorLeft A A' := M.tensorRight_tensorRight A' A
  tensorRight_tensorRight A A' := M.tensorLeft_tensorLeft A' A
  tensorLeft_tensorRight A A' X Y := (M.tensorLeft_tensorRight A' A X Y).symm
  interchange f g := M.toGrayMonoid.interchange g f
  interchange_id_left A _ _ g := M.toGrayMonoid.interchange_id_right g A
  interchange_id_right f X := M.toGrayMonoid.interchange_id_left X f
  interchange_comp_left f f' g := M.toGrayMonoid.interchange_comp_right g f f'
  interchange_comp_right f g g' := M.toGrayMonoid.interchange_comp_left g g' f
  interchange_naturality_left α g := M.toGrayMonoid.interchange_naturality_right g α
  interchange_naturality_right f _ _ β := M.toGrayMonoid.interchange_naturality_left β f
  interchange_tensorLeft A _ _ _ _ g h := (M.toGrayMonoid.rightTensor_interchange A h g).symm
  interchange_tensorRight_tensorLeft X _ _ _ _ f h :=
    (M.toGrayMonoid.interchange_middle X h f).symm
  interchange_tensorRight C _ _ _ _ f g := (M.toGrayMonoid.leftTensor_interchange C g f).symm

variable {M : SemistrictMonoidal B}

/-- Bending on the left with 1-morphisms `e` and `i` whose snakes are isomorphic to identities
is an equivalence of categories. -/
theorem isEquivalence_tensorLeft_comp_postcomp {A X D : B}
    (e : M.tensorObj D X ⟶ M.tensorUnit) (i : M.tensorUnit ⟶ M.tensorObj X D)
    (c : eqToHom (M.tensorObj_unit_left X).symm ≫ (M.tensorRight X).obj i ≫
      eqToHom (M.tensorObj_assoc X D X) ≫ (M.tensorLeft X).obj e ≫
      eqToHom (M.tensorObj_unit_right X) ≅ 𝟙 X)
    (d : 𝟙 D ≅ eqToHom (M.tensorObj_unit_right D).symm ≫ (M.tensorLeft D).obj i ≫
      eqToHom (M.tensorObj_assoc D X D).symm ≫ (M.tensorRight D).obj e ≫
      eqToHom (M.tensorObj_unit_left D)) :
    (M.tensorLeft D ⋙ postcomp _ e :
      (A ⟶ X) ⥤ (M.tensorObj D A ⟶ M.tensorUnit)).IsEquivalence :=
  M.reverse.isEquivalence_tensorRight_comp_postcomp e i c d

namespace Pivotal

variable {P : M.PlanarPivotal} (S : Pivotal P)

/-- Bending with the fold of a dual object on the right is an equivalence. -/
theorem isEquivalence_bendDual (A X : B) :
    (M.tensorRight X ⋙ postcomp _ (S.evDual X) :
      (A ⟶ S.dualObj X) ⥤ (M.tensorObj A X ⟶ M.tensorUnit)).IsEquivalence := by
  have key : ∀ (D : B) (hD : D = S.dualObj (S.dualObj X)),
      (M.tensorRight D ⋙ postcomp _
        (eqToHom (congrArg (M.tensorObj (S.dualObj X)) hD) ≫ S.ev (S.dualObj X)) :
          (A ⟶ S.dualObj X) ⥤ (M.tensorObj A D ⟶ M.tensorUnit)).IsEquivalence := by
    intro D hD
    subst hD
    rw [eqToHom_refl, Bicategory.Strict.id_comp]
    exact S.isEquivalence_bend M A (S.dualObj X)
  exact key X (S.dualObj_dualObj X).symm

/-- Bending with the fold of a dual object on the left is an equivalence. -/
theorem isEquivalence_bendLeft (A X : B) :
    (M.tensorLeft (S.dualObj X) ⋙ postcomp _ (S.evDual X) :
      (A ⟶ X) ⥤ (M.tensorObj (S.dualObj X) A ⟶ M.tensorUnit)).IsEquivalence := by
  have key : ∀ (Y : B) (hY : Y = S.dualObj (S.dualObj X)),
      (M.tensorLeft (S.dualObj X) ⋙ postcomp _
        (eqToHom (congrArg (M.tensorObj (S.dualObj X)) hY) ≫ S.ev (S.dualObj X)) :
          (A ⟶ Y) ⥤ (M.tensorObj (S.dualObj X) A ⟶ M.tensorUnit)).IsEquivalence := by
    intro Y hY
    subst hY
    rw [eqToHom_refl, Bicategory.Strict.id_comp]
    exact isEquivalence_tensorLeft_comp_postcomp (S.ev _) (S.coev _) (S.cuspD _).symm
      (S.cuspC _).symm
  exact key X (S.dualObj_dualObj X).symm

end Pivotal

end CategoryTheory.Bicategory.SemistrictMonoidal
