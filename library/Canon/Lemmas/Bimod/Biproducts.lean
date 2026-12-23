import Canon.Lemmas.Bimod.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Finite biproducts of bimodules

Let `A`, `B` be algebras of a preadditive monoidal category `C` whose tensor product is additive
in each variable. A finite family of `A`-`B`-bimodules has a biproduct, computed on the
underlying objects: the two actions on `⨁ M j` are the actions of the summands.

* `Bimod.biproductBimod M`: the bimodule on the biproduct of the underlying objects.
* `Bimod.biproductBicone M`: its projections and inclusions, which are morphisms of bimodules.
* `TensorCat.Bimod.hasFiniteBiproducts`: bimodules have finite biproducts when `C` has.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}
variable [Preadditive C] [MonoidalPreadditive C]
variable {J : Type w} (M : J → Bimod A B) [HasBiproduct fun j => (M j).X]

/-- The biproduct of the underlying objects of a family of bimodules, with the two actions
computed summand by summand: the component at `j` of the left action is the projection to
`M j` followed by the left action of `M j`, and likewise on the right. -/
noncomputable def biproductBimod : Bimod A B where
  X := ⨁ fun j => (M j).X
  actLeft := biproduct.lift fun j => A.X ◁ biproduct.π (fun j => (M j).X) j ≫ (M j).actLeft
  actRight := biproduct.lift fun j => biproduct.π (fun j => (M j).X) j ▷ B.X ≫ (M j).actRight
  one_actLeft := by
    ext j
    simp [← whisker_exchange_assoc]
  left_assoc := by
    ext j
    simp only [Category.assoc, biproduct.lift_π]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, biproduct.lift_π,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc,
      (M j).left_assoc, associator_naturality_right_assoc]
  actRight_one := by
    ext j
    simp [whisker_exchange_assoc]
  right_assoc := by
    ext j
    simp only [Category.assoc, biproduct.lift_π]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, biproduct.lift_π,
      MonoidalCategory.comp_whiskerRight, Category.assoc, whisker_exchange_assoc,
      (M j).right_assoc, associator_inv_naturality_left_assoc]
  middle_assoc := by
    ext j
    simp only [Category.assoc, biproduct.lift_π]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, biproduct.lift_π,
      MonoidalCategory.comp_whiskerRight, Category.assoc, (M j).middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, biproduct.lift_π,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_naturality_middle_assoc]

/-- The projection of the biproduct bimodule to a summand is a morphism of bimodules. -/
noncomputable def biproductπ (j : J) : biproductBimod M ⟶ M j where
  hom := biproduct.π (fun j => (M j).X) j
  left_act_hom := biproduct.lift_π _ _
  right_act_hom := biproduct.lift_π _ _

/-- The inclusion of a summand commutes with the left actions. -/
private theorem ι_lift_actLeft (j : J) :
    A.X ◁ biproduct.ι (fun j => (M j).X) j ≫
        biproduct.lift (fun j => A.X ◁ biproduct.π (fun j => (M j).X) j ≫ (M j).actLeft) =
      (M j).actLeft ≫ biproduct.ι (fun j => (M j).X) j := by
  classical
  refine biproduct.hom_ext _ _ fun i => ?_
  rw [Category.assoc, biproduct.lift_π, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, biproduct.ι_π]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- The inclusion of a summand commutes with the right actions. -/
private theorem ι_lift_actRight (j : J) :
    biproduct.ι (fun j => (M j).X) j ▷ B.X ≫
        biproduct.lift (fun j => biproduct.π (fun j => (M j).X) j ▷ B.X ≫ (M j).actRight) =
      (M j).actRight ≫ biproduct.ι (fun j => (M j).X) j := by
  classical
  refine biproduct.hom_ext _ _ fun i => ?_
  rw [Category.assoc, biproduct.lift_π, ← MonoidalCategory.comp_whiskerRight_assoc,
    Category.assoc, biproduct.ι_π]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- The inclusion of a summand into the biproduct bimodule is a morphism of bimodules. -/
noncomputable def biproductι (j : J) : M j ⟶ biproductBimod M where
  hom := biproduct.ι (fun j => (M j).X) j
  left_act_hom := (ι_lift_actLeft M j).symm
  right_act_hom := (ι_lift_actRight M j).symm

/-- The bicone of bimodules on the biproduct of the underlying objects. -/
noncomputable def biproductBicone : Bicone M where
  pt := biproductBimod M
  π := biproductπ M
  ι := biproductι M
  ι_π j j' := by
    classical
    apply Bimod.hom_ext
    by_cases h : j = j'
    · subst h
      rw [dif_pos rfl]
      exact biproduct.ι_π_self (fun j => (M j).X) j
    · rw [dif_neg h]
      exact biproduct.ι_π_ne (fun j => (M j).X) h

end Bimod

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- Bimodules have finite biproducts, computed on the underlying objects. -/
theorem Bimod.hasFiniteBiproducts [Preadditive C] [MonoidalPreadditive C]
    [HasFiniteBiproducts C] : HasFiniteBiproducts (Bimod A B) :=
  ⟨fun _ => ⟨fun M => hasBiproduct_of_total (_root_.Bimod.biproductBicone M) <|
    Bimod.hom_ext _ _ <| by
      have h := (Bimod.forget (A := A) (B := B)).map_sum
        (fun j => (_root_.Bimod.biproductBicone M).π j ≫ (_root_.Bimod.biproductBicone M).ι j)
        Finset.univ
      exact h.trans biproduct.total⟩⟩

end TensorCat
