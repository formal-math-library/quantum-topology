/-
Isomorphic algebras are Morita equivalent.
-/
import Canon.DefectTQFT.AlgebraBicategory
import Canon.Lemmas.Bimod.TensorPi
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Isomorphic algebras are equivalent in the bicategory of algebras

* `DefectTQFT.Walls.nonempty_equivalence_of_monIso`: an isomorphism of algebras gives an
  equivalence, by the target over itself with one action pulled back along it.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] {X Y : Mon C} (e : X ≅ Y)

/-- An algebra over itself, the left action pulled back along an isomorphism. -/
def pulledLeft : Bimod X Y where
  X := Y.X
  actLeft := e.hom.hom ▷ Y.X ≫ μ[Y.X]
  actRight := μ[Y.X]
  one_actLeft := by
    rw [← comp_whiskerRight_assoc, IsMonHom.one_hom, MonObj.one_mul]
  left_assoc := by
    rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, comp_whiskerRight, Category.assoc,
      MonObj.mul_assoc, MonoidalCategory.tensorHom_def]
    simp only [comp_whiskerRight, whisker_assoc, Category.assoc,
      Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc]
  actRight_one := MonObj.mul_one _
  right_assoc := MonObj.mul_assoc_flip _
  middle_assoc := by
    rw [comp_whiskerRight, Category.assoc, MonObj.mul_assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc]

/-- An algebra over itself, the right action pulled back along an isomorphism. -/
def pulledRight : Bimod Y X where
  X := Y.X
  actLeft := μ[Y.X]
  actRight := Y.X ◁ e.hom.hom ≫ μ[Y.X]
  one_actLeft := MonObj.one_mul _
  left_assoc := MonObj.mul_assoc _
  actRight_one := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.one_hom, MonObj.mul_one]
  right_assoc := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.mul_hom,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, MonObj.mul_assoc_flip,
          MonoidalCategory.tensorHom_def]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_inv_naturality_middle_assoc]
  middle_assoc := by
    rw [← whisker_exchange_assoc, MonObj.mul_assoc, associator_naturality_right_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Pulling back on the left is pulling back on the right along the inverse. -/
def pulledLeftSymm : pulledLeft e ≅ pulledRight e.symm :=
  Bimod.isoOfIso ((Mon.forget C).mapIso e).symm
    (show (e.hom.hom ▷ Y.X ≫ μ[Y.X]) ≫ e.inv.hom = X.X ◁ e.inv.hom ≫ μ[X.X] by
      rw [Category.assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def, Category.assoc,
        ← comp_whiskerRight_assoc, ← Mon.comp_hom', e.hom_inv_id, Mon.id_hom', id_whiskerRight,
        Category.id_comp])
    (show μ[Y.X] ≫ e.inv.hom = e.inv.hom ▷ Y.X ≫ X.X ◁ e.symm.hom.hom ≫ μ[X.X] by
      rw [IsMonHom.mul_hom, MonoidalCategory.tensorHom_def, Category.assoc]; rfl)

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The left action of an algebra pulled back to the regular one. -/
theorem pulled_actLeft_eq :
    (α_ X.X Y.X Y.X).inv ≫ (e.hom.hom ▷ Y.X ≫ μ[Y.X]) ▷ Y.X ≫ μ[Y.X] ≫ e.inv.hom =
      X.X ◁ (μ[Y.X] ≫ e.inv.hom) ≫ μ[X.X] := by
  have hhom : e.hom.hom ≫ e.inv.hom = 𝟙 X.X := congrArg Mon.Hom.hom e.hom_inv_id
  calc (α_ X.X Y.X Y.X).inv ≫ (e.hom.hom ▷ Y.X ≫ μ[Y.X]) ▷ Y.X ≫ μ[Y.X] ≫ e.inv.hom
      = e.hom.hom ▷ (Y.X ⊗ Y.X) ≫ Y.X ◁ μ[Y.X] ≫ μ[Y.X] ≫ e.inv.hom := by
        rw [comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
          MonObj.mul_assoc_assoc, Iso.inv_hom_id_assoc]
    _ = X.X ◁ μ[Y.X] ≫ e.hom.hom ▷ Y.X ≫ e.inv.hom ▷ Y.X ≫ X.X ◁ e.inv.hom ≫ μ[X.X] := by
        rw [← whisker_exchange_assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def,
          Category.assoc]
    _ = _ := by
        rw [← comp_whiskerRight_assoc, hhom, id_whiskerRight, Category.id_comp,
          MonoidalCategory.whiskerLeft_comp_assoc]

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The right action of an algebra pulled back to the regular one. -/
theorem pulled_actRight_eq :
    (α_ Y.X Y.X X.X).hom ≫ Y.X ◁ (Y.X ◁ e.hom.hom ≫ μ[Y.X]) ≫ μ[Y.X] ≫ e.inv.hom =
      (μ[Y.X] ≫ e.inv.hom) ▷ X.X ≫ μ[X.X] := by
  have hhom : e.hom.hom ≫ e.inv.hom = 𝟙 X.X := congrArg Mon.Hom.hom e.hom_inv_id
  calc (α_ Y.X Y.X X.X).hom ≫ Y.X ◁ (Y.X ◁ e.hom.hom ≫ μ[Y.X]) ≫ μ[Y.X] ≫ e.inv.hom
      = (Y.X ⊗ Y.X) ◁ e.hom.hom ≫ μ[Y.X] ▷ Y.X ≫ μ[Y.X] ≫ e.inv.hom := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
          ← associator_naturality_right_assoc, ← MonObj.mul_assoc_assoc]
    _ = μ[Y.X] ▷ X.X ≫ e.inv.hom ▷ X.X ≫ X.X ◁ e.hom.hom ≫ X.X ◁ e.inv.hom ≫ μ[X.X] := by
        rw [whisker_exchange_assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def,
          Category.assoc, whisker_exchange_assoc]
    _ = _ := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, hhom, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, comp_whiskerRight_assoc]

/-- Pulling back and forth, underneath: the multiplication followed by the inverse. -/
noncomputable def pulledUnitCore : ((pulledLeft e).tensorBimod (pulledRight e)).X ≅ X.X :=
  ({ hom := Bimod.LeftUnitorBimod.hom (pulledRight e)
     inv := Bimod.LeftUnitorBimod.inv (pulledRight e)
     hom_inv_id := Bimod.LeftUnitorBimod.hom_inv_id _
     inv_hom_id := Bimod.LeftUnitorBimod.inv_hom_id _ } :
    ((pulledLeft e).tensorBimod (pulledRight e)).X ≅ Y.X) ≪≫ ((Mon.forget C).mapIso e).symm

/-- It is the multiplication on the product. -/
theorem tensorπ_pulledUnitCore :
    Bimod.tensorπ (pulledLeft e) (pulledRight e) ≫ (pulledUnitCore e).hom =
      μ[Y.X] ≫ e.inv.hom := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  dsimp only [Bimod.LeftUnitorBimod.hom]
  exact coequalizer.π_desc _ _

/-- Pulling back and forth gives the algebra over itself. -/
noncomputable def pulledUnitIso :
    (pulledLeft e).tensorBimod (pulledRight e) ≅ Bimod.regular X :=
  Bimod.isoOfIso (pulledUnitCore e)
    (by
      refine (cancel_epi (X.X ◁ Bimod.tensorπ (pulledLeft e) (pulledRight e))).1 ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pulledUnitCore e).hom)
        (Bimod.whiskerLeft_tensorπ_actLeft (pulledLeft e) (pulledRight e)))).trans ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
      refine (congrArg (fun t => _ ≫ _ ≫ t) (tensorπ_pulledUnitCore e)).trans ?_
      refine (pulled_actLeft_eq e).trans ?_
      refine Eq.trans ?_ (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _)
      exact congrArg (fun t => X.X ◁ t ≫ μ[X.X]) (tensorπ_pulledUnitCore e).symm)
    (by
      refine (cancel_epi (Bimod.tensorπ (pulledLeft e) (pulledRight e) ▷ X.X)).1 ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pulledUnitCore e).hom)
        (Bimod.tensorπ_whiskerRight_actRight (pulledLeft e) (pulledRight e)))).trans ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
      refine (congrArg (fun t => _ ≫ _ ≫ t) (tensorπ_pulledUnitCore e)).trans ?_
      refine (pulled_actRight_eq e).trans ?_
      refine Eq.trans ?_ (comp_whiskerRight_assoc _ _ _ _)
      exact congrArg (fun t => t ▷ X.X ≫ μ[X.X]) (tensorπ_pulledUnitCore e).symm)

include e in
/-- Isomorphic algebras are equivalent in the bicategory of algebras. -/
theorem nonempty_equivalence_of_monIso :
    Nonempty (Bicategory.Equivalence (⟨X⟩ : AlgebraBicat C) ⟨Y⟩) :=
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (B := AlgebraBicat C)
    (a := ⟨X⟩) (b := ⟨Y⟩) (f := pulledLeft e) (g := pulledRight e) (pulledUnitIso e).symm
    (Bicategory.whiskerRightIso (B := AlgebraBicat C) (a := ⟨Y⟩) (b := ⟨X⟩)
        (show (pulledRight e : (⟨Y⟩ : AlgebraBicat C) ⟶ ⟨X⟩) ≅ pulledLeft e.symm from
          (pulledLeftSymm e.symm).symm) (pulledLeft e) ≪≫
      Bicategory.whiskerLeftIso (B := AlgebraBicat C) (a := ⟨Y⟩) (b := ⟨X⟩)
        (pulledLeft e.symm)
        (show (pulledLeft e : (⟨X⟩ : AlgebraBicat C) ⟶ ⟨Y⟩) ≅ pulledRight e.symm from
          pulledLeftSymm e) ≪≫
      pulledUnitIso e.symm)⟩

end DefectTQFT.Walls
