/-
Bimodules on the unit object given by two characters.
-/
import Canon.Lemmas.Bimod.TensorPi
import Canon.Lemmas.TensorCat.AlgebraOverModels
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Bimodules given by two characters

* `DefectTQFT.LineBimodules.line f g`: the unit, acted on through `f` from the left and through
  `g` from the right.
* `DefectTQFT.LineBimodules.not_isZero_comp`, `isZero_comp`: the product of two such is nonzero
  when the middle characters agree and zero when some element separates them.
-/

universe v u

namespace DefectTQFT.LineBimodules

open CategoryTheory MonoidalCategory Limits MonObj TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- The unit, acted on through two characters. -/
def line (f g : A ⟶ 𝟙_ C) [IsMonHom f] [IsMonHom g] : Bimod (Mon.mk A) (Mon.mk A) where
  X := 𝟙_ C
  actLeft := (AlgebraOverModels.lineBimodule f).actLeft
  actRight := 𝟙_ C ◁ g ≫ (ρ_ (𝟙_ C)).hom
  one_actLeft := (AlgebraOverModels.lineBimodule f).one_actLeft
  left_assoc := (AlgebraOverModels.lineBimodule f).mul_actLeft
  actRight_one := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.one_hom]
    change 𝟙_ C ◁ 𝟙 (𝟙_ C) ≫ _ = _
    simp
  right_assoc := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.mul_hom]
    simp [MonObj.mul_def, MonoidalCategory.tensorHom_def, unitors_equal]
    exact congrArg (g ▷ A ≫ ·) (congrArg ((λ_ A).hom ≫ ·) (congrArg (g ≫ ·) (by monoidal)))
  middle_assoc := by
    simp [AlgebraOverModels.lineBimodule, unitors_equal]
    rw [← leftUnitor_naturality_assoc, ← whisker_exchange_assoc]
    simp [unitors_equal]
    rw [show (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 _ by monoidal, Category.comp_id]

/-- The maps that the product of two lines equalises. -/
theorem condition_eq (f g h l : A ⟶ 𝟙_ C) [IsMonHom f] [IsMonHom g] [IsMonHom h] [IsMonHom l] :
    (line f g).actRight ▷ (line h l).X = (λ_ A).hom ▷ 𝟙_ C ≫ (ρ_ A).hom ≫ g ≫ (λ_ (𝟙_ C)).inv ∧
      (α_ (line f g).X A (line h l).X).hom ≫ (line f g).X ◁ (line h l).actLeft =
        (λ_ A).hom ▷ 𝟙_ C ≫ (ρ_ A).hom ≫ h ≫ (λ_ (𝟙_ C)).inv := by
  constructor <;>
    simp [line, AlgebraOverModels.lineBimodule, unitors_equal, unitors_inv_equal]

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Lines with the same middle character have a nonzero product. -/
theorem not_isZero_comp (f g l : A ⟶ 𝟙_ C) [IsMonHom f] [IsMonHom g] [IsMonHom l]
    (h0 : ¬ IsZero (𝟙_ C)) : ¬ IsZero ((line f g).tensorBimod (line g l)).X := fun hz => by
  have e : IsIso (Bimod.tensorπ (line f g) (line g l)) :=
    isIso_colimit_cocone_parallelPair_of_eq
      ((condition_eq f g g l).1.trans (condition_eq f g g l).2.symm) (colimit.isColimit _)
  exact h0 ((hz.of_iso (@asIso _ _ _ _ _ e)).of_iso (λ_ (𝟙_ C)).symm)

variable [Preadditive C]

/-- Lines whose middle characters an element separates have product zero. -/
theorem isZero_comp (f g h l : A ⟶ 𝟙_ C) [IsMonHom f] [IsMonHom g] [IsMonHom h] [IsMonHom l]
    (e : 𝟙_ C ⟶ A) (hg : e ≫ g = 0) (hh : e ≫ h = 𝟙 _) :
    IsZero ((line f g).tensorBimod (line h l)).X := by
  have hπ : Bimod.tensorπ (line f g) (line h l) = 0 := by
    have hc := Bimod.tensorπ_condition (line f g) (line h l)
    rw [← Category.assoc, (condition_eq f g h l).1, (condition_eq f g h l).2] at hc
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc] at hc
    have hc' := congrArg (fun t => e ≫ t)
      ((cancel_epi (ρ_ A).hom).1 ((cancel_epi (whiskerRightIso (λ_ A) (𝟙_ C)).hom).1 hc))
    simp only [reassoc_of% hg, reassoc_of% hh, zero_comp] at hc'
    exact (cancel_epi (λ_ (𝟙_ C)).inv).1 (hc'.symm.trans comp_zero.symm)
  refine (IsZero.iff_id_eq_zero _).2 ?_
  have := Bimod.epi_tensorπ (line f g) (line h l)
  rw [← cancel_epi (Bimod.tensorπ (line f g) (line h l)), hπ]
  simp

end DefectTQFT.LineBimodules
