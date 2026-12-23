/-
Finite direct sums in the category of modules over an algebra object.
-/
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Finite biproducts of modules over an algebra object

In a preadditive monoidal category with finite biproducts and additive tensor product the
category of left modules over an algebra object has finite biproducts: the algebra acts on a
direct sum of modules componentwise.

* `CategoryTheory.Mod.hasFiniteBiproducts`: the resulting statement.
-/

universe v u

namespace CategoryTheory

open Limits MonoidalCategory CategoryTheory.MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [HasFiniteBiproducts C] {A : C} [MonObj A]

namespace ModBiproduct

variable {J : Type} [Fintype J] (F : J → Mod C A)

/-- The componentwise action on a direct sum of modules. -/
noncomputable def smul : A ⊗ (⨁ fun j => (F j).X) ⟶ ⨁ fun j => (F j).X :=
  ∑ j, A ◁ biproduct.π (fun j => (F j).X) j ≫ (γ[A, (F j).X] : A ⊗ (F j).X ⟶ (F j).X) ≫
    biproduct.ι (fun j => (F j).X) j

omit [MonoidalPreadditive C] in
/-- The action on a direct sum followed by a projection. -/
theorem smul_π (j : J) :
    smul F ≫ biproduct.π (fun j => (F j).X) j =
      A ◁ biproduct.π (fun j => (F j).X) j ≫ (γ[A, (F j).X] : A ⊗ (F j).X ⟶ (F j).X) := by
  classical
  rw [smul, Preadditive.sum_comp, Finset.sum_eq_single j]
  · rw [Category.assoc, Category.assoc, biproduct.ι_π_self, Category.comp_id]
  · intro i _ hi
    rw [Category.assoc, Category.assoc, biproduct.ι_π_ne _ hi, comp_zero, comp_zero]
  · simp

/-- An inclusion followed by the action on a direct sum. -/
theorem ι_smul (j : J) :
    A ◁ biproduct.ι (fun j => (F j).X) j ≫ smul F =
      (γ[A, (F j).X] : A ⊗ (F j).X ⟶ (F j).X) ≫ biproduct.ι (fun j => (F j).X) j := by
  classical
  rw [smul, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← whiskerLeft_comp_assoc, biproduct.ι_π_self, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  · intro i _ hi
    rw [← whiskerLeft_comp_assoc, biproduct.ι_π_ne _ (Ne.symm hi),
      MonoidalPreadditive.whiskerLeft_zero, zero_comp]
  · simp

/-- The direct sum of a finite family of modules. -/
noncomputable def pt : Mod C A :=
  letI : ModObj A (⨁ fun j => (F j).X) :=
    { smul := smul F
      one_smul := by
        refine biproduct.hom_ext _ _ fun j => ?_
        change (η[A] ▷ (⨁ fun j => (F j).X) ≫ smul F) ≫ _ = _
        rw [Category.assoc, smul_π, ← whisker_exchange_assoc, ModObj.one_smul_self,
          leftUnitor_naturality]
        rfl
      mul_smul := by
        refine biproduct.hom_ext _ _ fun j => ?_
        change (μ[A] ▷ (⨁ fun j => (F j).X) ≫ smul F) ≫ _ =
          ((α_ A A (⨁ fun j => (F j).X)).hom ≫ A ◁ smul F ≫ smul F) ≫ _
        simp only [Category.assoc, smul_π]
        rw [← whiskerLeft_comp_assoc, smul_π, ← whisker_exchange_assoc, ModObj.mul_smul_self,
          whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc] }
  ⟨⨁ fun j => (F j).X⟩

/-- The projection of a direct sum of modules onto a summand. -/
noncomputable def π (j : J) : pt F ⟶ F j :=
  Mod.Hom.mk' (biproduct.π (fun j => (F j).X) j) (smul_π F j)

/-- The inclusion of a summand into a direct sum of modules. -/
noncomputable def ι (j : J) : F j ⟶ pt F :=
  Mod.Hom.mk' (biproduct.ι (fun j => (F j).X) j) (ι_smul F j).symm

/-- The direct sum of modules, with inclusions and projections. -/
noncomputable def bicone [DecidableEq J] : Bicone F where
  pt := pt F
  π := π F
  ι := ι F
  ι_π i j := by
    refine Mod.hom_ext _ _ ?_
    change biproduct.ι (fun j => (F j).X) i ≫ biproduct.π (fun j => (F j).X) j = _
    by_cases h : i = j
    · subst h
      simp only [biproduct.ι_π_self, dif_pos]
      rfl
    · rw [biproduct.ι_π_ne _ h, dif_neg h]
      rfl

/-- The direct sum of modules is their biproduct. -/
theorem nonempty_isBilimit [DecidableEq J] : Nonempty (bicone F).IsBilimit := by
  refine ⟨isBilimitOfTotal _ ?_⟩
  refine Mod.hom_ext _ _ ?_
  let L : (pt F ⟶ pt F) →+ ((pt F).X ⟶ (pt F).X) :=
    AddMonoidHom.mk' (fun f => f.hom) fun _ _ => rfl
  change L (∑ j, π F j ≫ ι F j) = _
  rw [map_sum]
  exact biproduct.total (f := fun j => (F j).X)

end ModBiproduct

/-- The category of modules over an algebra object has finite biproducts. -/
theorem Mod.hasFiniteBiproducts : HasFiniteBiproducts (Mod C A) :=
  ⟨fun _ => ⟨fun F =>
    HasBiproduct.mk ⟨ModBiproduct.bicone F, (ModBiproduct.nonempty_isBilimit F).some⟩⟩⟩

end CategoryTheory
