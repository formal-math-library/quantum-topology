import Canon.CategoryTheory.Monoidal.Action.Balanced
import Canon.CategoryTheory.Monoidal.Module.Presentable
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Action.End


universe w v u

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Functor.LaxMonoidal Functor.OplaxMonoidal

def BraidedCategory.doubleBraidingCoreMonoidal (C : Type*) [Category C] [MonoidalCategory C]
    [BraidedCategory C] : (𝟭 C).CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := β_ X Y ≪≫ β_ Y X
  μIso_hom_natural_left f X' := by
    simp only [Functor.id_obj, Functor.id_map, Iso.trans_hom, braiding_naturality_left_assoc,
      braiding_naturality_right, Category.assoc]
  μIso_hom_natural_right X' f := by
    simp only [Functor.id_obj, Functor.id_map, Iso.trans_hom, braiding_naturality_right_assoc,
      braiding_naturality_left, Category.assoc]
  left_unitality X := by
    simp only [Functor.id_obj, Iso.refl_hom, id_whiskerRight, Iso.trans_hom,
      braiding_tensorUnit_left, braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id, Functor.id_map, Category.id_comp]
  right_unitality X := by
    simp only [Functor.id_obj, Iso.refl_hom, whiskerLeft_id, Iso.trans_hom,
      braiding_tensorUnit_right, braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id, Functor.id_map, Category.id_comp]
  associativity X Y Z := by
    calc _ = (β_ X Y).hom ▷ Z ⊗≫ ((β_ Y X).hom ▷ Z ⊗≫ X ◁ (β_ Y Z).hom ⊗≫ (β_ X Z).hom ▷ Y) ⊗≫
            (β_ Z X).hom ▷ Y ⊗≫ X ◁ (β_ Z Y).hom ⊗≫ 𝟙 (X ⊗ Y ⊗ Z) := by
          simp only [braiding_tensor_left_hom, braiding_tensor_right_hom, Iso.trans_hom,
            Functor.id_obj, Functor.id_map, comp_whiskerRight]
          monoidal
      _ = ((β_ X Y).hom ▷ Z ⊗≫ Y ◁ (β_ X Z).hom ⊗≫ (β_ Y Z).hom ▷ X) ⊗≫
            (𝟙 ((Z ⊗ Y) ⊗ X) ⊗≫ (Z ◁ (β_ Y X).hom ⊗≫ (β_ Z X).hom ▷ Y ⊗≫ X ◁ (β_ Z Y).hom) ⊗≫
              𝟙 ((X ⊗ Y) ⊗ Z)) ⊗≫ 𝟙 (X ⊗ Y ⊗ Z) := by
          rw [yang_baxter' Y X Z]; monoidal
      _ = 𝟙 ((X ⊗ Y) ⊗ Z) ⊗≫ X ◁ (β_ Y Z).hom ⊗≫ ((β_ X Z).hom ▷ Y ⊗≫ Z ◁ (β_ X Y).hom ⊗≫
            (β_ Z Y).hom ▷ X) ⊗≫ Y ◁ (β_ Z X).hom ⊗≫ (β_ Y X).hom ▷ Z ⊗≫ 𝟙 (X ⊗ Y ⊗ Z) := by
          rw [yang_baxter' X Y Z, ← yang_baxter' Z Y X]; monoidal
      _ = _ := by
          rw [yang_baxter' X Z Y]
          simp only [braiding_tensor_left_hom, braiding_tensor_right_hom, Iso.trans_hom,
            Functor.id_obj, whiskerLeft_comp]
          monoidal

attribute [local instance] endofunctorMonoidalCategory

namespace Pr

variable {k : Type w} [CommRing k] (A : Pr.{w, v, u} k) [MonoidalCategory A] [IsTensorCategory k A]

@[nolint unusedArguments]
def twistedRegular (_T : (𝟭 A).Monoidal) : Pr.{w, v, u} k where
  carrier := A

@[inherit_doc twistedRegular]
instance (T : (𝟭 A).Monoidal) : MonoidalLeftAction A (twistedRegular A T) :=
  inferInstanceAs (MonoidalLeftAction A A)

@[inherit_doc twistedRegular]
instance (T : (𝟭 A).Monoidal) : MonoidalRightAction A (twistedRegular A T) :=
  letI := Functor.Monoidal.instComp (𝟭 A) (MonoidalRightAction.curriedAction A A)
  (MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (𝟭 A ⋙ MonoidalRightAction.curriedAction A A) : MonoidalRightAction A A)

@[inherit_doc twistedRegular]
instance (T : (𝟭 A).Monoidal) : BimoduleCategory A A (twistedRegular A T) where
  isBilinearCocontinuous_leftAction := IsTensorCategory.isBilinearCocontinuous_tensor
  isBilinearCocontinuous_rightAction := IsTensorCategory.isBilinearCocontinuous_tensor (A := A)
  middleAssoc a m x := (α_ a m x : (a ⊗ m) ⊗ x ≅ a ⊗ (m ⊗ x))
  middleAssoc_naturality_left f m x := associator_naturality_left f m x
  middleAssoc_naturality_mid a _ _ g x := associator_naturality_middle a g x
  middleAssoc_naturality_right a m _ _ h := associator_naturality_right a m h
  pentagon_left a a' m x := (pentagon a a' m x).symm
  pentagon_right a m x x' := (by intros; monoidal : ∀ (a m x x' : A)
    (d : x ⊗ x' ⟶ x ⊗ x'), (α_ a m (x ⊗ x')).hom ≫ a ◁ (m ◁ d ≫ (α_ m x x').inv) =
      ((a ⊗ m) ◁ d ≫ (α_ (a ⊗ m) x x').inv) ≫ (α_ a m x).hom ▷ x' ≫ (α_ a (m ⊗ x) x').hom)
    a m x x' (Functor.Monoidal.μIso (𝟭 A) x x').inv
  triangle_left m x := (by intros; monoidal : ∀ (m x : A),
    (α_ (𝟙_ A) m x).hom ≫ (λ_ (m ⊗ x)).hom = (λ_ m).hom ▷ x) m x
  triangle_right a m := (by intros; monoidal : ∀ (a m : A) (e : 𝟙_ A ⟶ 𝟙_ A),
    (α_ a m (𝟙_ A)).hom ≫ a ◁ (m ◁ e ≫ (ρ_ m).hom) = (a ⊗ m) ◁ e ≫ (ρ_ (a ⊗ m)).hom)
    a m (Functor.Monoidal.εIso (𝟭 A)).inv

structure BimoduleBalancedFunctor (M E : Pr.{w, v, u} k) [MonoidalLeftAction A M]
    [MonoidalRightAction A M] [BimoduleCategory A A M]
    extends Hom M E, MonoidalCategory.BimoduleAction.BalancedFunctor A M E

structure Trace (M : Pr.{w, v, u} k) [MonoidalLeftAction A M] [MonoidalRightAction A M]
    [BimoduleCategory A A M] where
  pt : Pr.{w, v, u} k
  ι : BimoduleBalancedFunctor A M pt
  existsUnique_hom (E : Pr.{w, v, u} k) (F F' : pt ⟶ E)
      (η : ι.functor ⋙ F.functor ⟶ ι.functor ⋙ F'.functor)
      (_ : ∀ m x, F.functor.map (ι.balancing m x).hom ≫ η.app (x ⊙ₗ m) =
        η.app (m ⊙ᵣ x) ≫ F'.functor.map (ι.balancing m x).hom) :
    ∃! θ : F ⟶ F', Functor.whiskerLeft ι.functor θ = η
  exists_iso (E : Pr.{w, v, u} k) (G : BimoduleBalancedFunctor A M E) :
    ∃ (F : pt ⟶ E) (e : ι.functor ⋙ F.functor ≅ G.functor), ∀ m x,
      F.functor.map (ι.balancing m x).hom ≫ e.hom.app (x ⊙ₗ m) =
        e.hom.app (m ⊙ᵣ x) ≫ (G.balancing m x).hom

abbrev Cocenter := Trace A (twistedRegular A inferInstance)

variable [BraidedCategory A]

structure BoundaryCondition where
  B : Pr.{w, v, u} k
  [monoidal : MonoidalCategory B]
  [isTensorCategory : IsTensorCategory k B]
  functor : A ⥤ Center B
  [braided : functor.Braided]
  forget : A ⟶ B
  forget_functor : forget.functor = functor ⋙ Center.forget B

attribute [instance] BoundaryCondition.monoidal BoundaryCondition.isTensorCategory
  BoundaryCondition.braided

end Pr

end CategoryTheory
