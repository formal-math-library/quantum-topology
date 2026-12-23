/-
The structure squares of a bundled symmetric monoidal bicategory are natural.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Data
import Canon.Lemmas.Bicategory.SquarePaste
import Canon.Lemmas.Bicategory.SerreNatComp
import Canon.Lemmas.Bicategory.SerreNatId
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory

/-!
# The structure squares are transformations

The associator, the unitors and the braiding of a bundled symmetric monoidal bicategory satisfy
`Canon.SymmetricMonoidalBicategoryData.IsTransformation` for the data `Canon.Bridge.symMonData`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

variable (M : SymMonBicat.{w, v, u})

/-- The unit constraint of `a ⊗ (b ⊗ c)` through those of the tensor product. -/
theorem tensorRightAssoc_mapId_hom (a b c : M.carrier) :
    ((tensorRightAssoc M.monoidal.tensor).mapId ((a, b), c)).hom =
      M.monoidal.tensor.map₂ (𝟙 (𝟙 a) ×ₘ (M.monoidal.tensorIdIso b c).hom) ≫
        (M.monoidal.tensorIdIso a (M.monoidal.tensorObj b c)).hom := by
  refine Eq.trans (b := (((Pseudofunctor.id M.carrier).prod M.monoidal.tensor).comp
      M.monoidal.tensor).map₂ (𝟙 ((Bicategory.Prod.reassoc M.carrier M.carrier M.carrier).map
        (𝟙 ((a, b), c)))) ≫ _) rfl ?_
  rw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

/-- The associator, the unitors and the braiding of a bundled symmetric monoidal bicategory are
natural in 2-cells and respect identities and composites. -/
theorem symMonData_isTransformation :
    @SymmetricMonoidalBicategoryData.IsTransformation M.carrier _ (symMonData M) := by
  refine @SymmetricMonoidalBicategoryData.IsTransformation.mk M.carrier _ (symMonData M)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a a' b b' c c' f f₁ g g₁ h h₁ η θ ζ
    exact M.monoidal.associator.hom.naturality_naturality
      ((η ×ₘ θ) ×ₘ ζ : ((f ×ₘ g) ×ₘ h) ⟶ ((f₁ ×ₘ g₁) ×ₘ h₁))
  · intro a b c
    ext
    have e := M.monoidal.associator.hom.naturality_id ((a, b), c)
    rw [tensorRightAssoc_mapId_hom M a b c] at e
    exact e
  · intro a a' a'' b b' b'' c c' c'' f f' g g' h h'
    ext
    exact M.monoidal.assocNat_comp f g h f' g' h'
  · intro a a' f f₁ η
    exact M.monoidal.tensorUnit.leftUnitor.hom.naturality_naturality η
  · intro a
    ext
    have e := M.monoidal.tensorUnit.leftUnitor.hom.naturality_id a
    have e' : (((Bicategory.Prod.sectR M.monoidal.tensorUnit.unit M.carrier).toPseudofunctor.comp
        M.monoidal.tensor).mapId a).hom =
        (M.monoidal.tensorIdIso M.monoidal.tensorUnit.unit a).hom := by
      refine Eq.trans (b := M.monoidal.tensor.map₂ (𝟙 ((Bicategory.Prod.sectR
        M.monoidal.tensorUnit.unit M.carrier).map (𝟙 a))) ≫ _) rfl ?_
      rw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
    rw [e'] at e
    refine Eq.trans (Eq.symm ?_) e
    exact (whisker_eq _ (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)
  · intro a a' a'' f f'
    ext
    have e := M.monoidal.tensorUnit.leftUnitor.hom.naturality_sqVPaste f f'
    have e₂ : M.monoidal.tensorUnit.leftUnitor.hom.app a ◁
        ((Pseudofunctor.id M.carrier).mapComp f f').inv = 𝟙 _ := Bicategory.whiskerLeft_id _ _
    have e' : (((Bicategory.Prod.sectR M.monoidal.tensorUnit.unit M.carrier).toPseudofunctor.comp
        M.monoidal.tensor).mapComp f f').inv =
        (tensorator M.monoidal.tensor (𝟙 M.monoidal.tensorUnit.unit)
          (𝟙 M.monoidal.tensorUnit.unit) f f').hom ≫
          M.monoidal.tensor.map₂ ((λ_ (𝟙 M.monoidal.tensorUnit.unit)).hom ×ₘ 𝟙 (f ≫ f')) := by
      rw [unitors_equal]
      rfl
    rw [e'] at e
    exact (e.trans (whisker_eq _ e₂)).trans (Category.comp_id _)
  · intro a a' f f₁ η
    exact M.monoidal.tensorUnit.rightUnitor.inv.naturality_naturality η
  · intro a
    ext
    have e := M.monoidal.tensorUnit.rightUnitor.inv.naturality_id a
    have e' : (((Bicategory.Prod.sectL M.carrier M.monoidal.tensorUnit.unit).toPseudofunctor.comp
        M.monoidal.tensor).mapId a).hom =
        (M.monoidal.tensorIdIso a M.monoidal.tensorUnit.unit).hom := by
      refine Eq.trans (b := M.monoidal.tensor.map₂ (𝟙 ((Bicategory.Prod.sectL
        M.carrier M.monoidal.tensorUnit.unit).map (𝟙 a))) ≫ _) rfl ?_
      rw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
    rw [e'] at e
    refine e.trans ?_
    exact (congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).trans (Category.id_comp _)
  · intro a a' a'' f f'
    ext
    have e := M.monoidal.tensorUnit.rightUnitor.inv.naturality_sqVPaste f f'
    have e₂ : ((Pseudofunctor.id M.carrier).mapComp f f').inv ▷
        M.monoidal.tensorUnit.rightUnitor.inv.app a'' = 𝟙 _ := Bicategory.id_whiskerRight _ _
    exact ((Category.id_comp _).symm.trans (eq_whisker e₂.symm _)).trans e
  · intro a a' b b' f f₁ g g₁ η θ
    exact M.symmetric.braiding.hom.naturality_naturality
      ((η ×ₘ θ) : (f ×ₘ g) ⟶ (f₁ ×ₘ g₁))
  · intro a b
    ext
    have e := M.symmetric.braiding.hom.naturality_id (a, b)
    have e' : (((Bicategory.Prod.swap M.carrier M.carrier).toPseudofunctor.comp
        M.monoidal.tensor).mapId (a, b)).hom = (M.monoidal.tensorIdIso b a).hom := by
      refine Eq.trans (b := M.monoidal.tensor.map₂ (𝟙 ((Bicategory.Prod.swap
        M.carrier M.carrier).map (𝟙 (a, b)))) ≫ _) rfl ?_
      rw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
    rw [e'] at e
    exact e
  · intro a a' a'' b b' b'' f f' g g'
    ext
    exact M.symmetric.braiding.bNat_comp f g f' g'

end Canon.Bridge
