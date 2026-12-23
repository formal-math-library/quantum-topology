import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# A group law descends along an epimorphism

If `q : A ⟶ B` stays an epimorphism after multiplying with any object and multiplication and
inversion of a group object `A` pass to `B`, then `B` is a group object, `q` is a homomorphism,
and `B` is commutative if `A` is.

## Main results

* `CategoryTheory.GrpObj.exists_grpObj_of_epi`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace CategoryTheory.GrpObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {A B : C} [GrpObj A] [IsCommMonObj A] {q : A ⟶ B}

/-- **A commutative group law passes to an epimorphic image on which it is defined.** -/
theorem exists_grpObj_of_epi (hq : ∀ T : C, Epi (q ▷ T)) (m : B ⊗ B ⟶ B) (i : B ⟶ B)
    (hm : (q ⊗ₘ q) ≫ m = μ[A] ≫ q) (hi : q ≫ i = ι[A] ≫ q) :
    ∃ (_ : GrpObj B) (_ : IsCommMonObj B), IsMonHom q := by
  have hl (T : C) : Epi (T ◁ q) := by
    rw [show T ◁ q = (β_ T A).hom ≫ q ▷ T ≫ (β_ T B).inv by
      rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]]
    have := hq T
    infer_instance
  have : Epi q := by
    rw [show q = (ρ_ A).inv ≫ q ▷ 𝟙_ C ≫ (ρ_ B).hom by simp]
    have := hq (𝟙_ C)
    infer_instance
  have hqq : Epi (q ⊗ₘ q) := by
    rw [tensorHom_def]
    have := hq A
    have := hl B
    infer_instance
  have key {T : C} (a b : T ⟶ A) : lift (a ≫ q) (b ≫ q) ≫ m = lift a b ≫ μ ≫ q := by
    rw [← hm, lift_map_assoc]
  -- the laws hold on the images of points of `A`, and the universal points suffice
  let grp : GrpObj B :=
    { one := η[A] ≫ q
      mul := m
      one_mul := by
        have := hl (𝟙_ C)
        rw [← cancel_epi (𝟙_ C ◁ q)]
        have h1 : (𝟙_ C ◁ q) ≫ (η[A] ≫ q) ▷ B = η[A] ▷ A ≫ (q ⊗ₘ q) := by
          rw [comp_whiskerRight, tensorHom_def', whisker_exchange_assoc]
        rw [reassoc_of% h1, hm, MonObj.one_mul_assoc, ← leftUnitor_naturality]
      mul_one := by
        have := hq (𝟙_ C)
        rw [← cancel_epi (q ▷ 𝟙_ C)]
        have h1 : (q ▷ 𝟙_ C) ≫ B ◁ (η[A] ≫ q) = A ◁ η[A] ≫ (q ⊗ₘ q) := by
          rw [whiskerLeft_comp, tensorHom_def, whisker_exchange_assoc]
        rw [reassoc_of% h1, hm, MonObj.mul_one_assoc, ← rightUnitor_naturality]
      mul_assoc := by
        have : Epi ((q ⊗ₘ q) ⊗ₘ q) := by
          rw [show (q ⊗ₘ q) ⊗ₘ q = (α_ A A A).hom ≫ (q ⊗ₘ (q ⊗ₘ q)) ≫ (α_ B B B).inv by
            rw [← associator_naturality_assoc, Iso.hom_inv_id, Category.comp_id]]
          have : Epi (q ⊗ₘ (q ⊗ₘ q)) := by
            rw [tensorHom_def, show B ◁ (q ⊗ₘ q) = B ◁ (q ▷ A) ≫ B ◁ (B ◁ q) by
              rw [← whiskerLeft_comp, tensorHom_def]]
            have := hq (A ⊗ A)
            have : Epi (B ◁ (q ▷ A)) := by
              rw [show B ◁ (q ▷ A) = (α_ B A A).inv ≫ (B ◁ q) ▷ A ≫ (α_ B B A).hom by
                rw [whisker_assoc]; simp]
              have : Epi ((B ◁ q) ▷ A) := by
                rw [show (B ◁ q) ▷ A = ((β_ B A).hom ≫ q ▷ B ≫ (β_ B B).inv) ▷ A by
                  rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id,
                    Category.comp_id]]
                rw [comp_whiskerRight, comp_whiskerRight]
                have : Epi (q ▷ B ▷ A) := by
                  rw [show q ▷ B ▷ A = (α_ A B A).hom ≫ q ▷ (B ⊗ A) ≫ (α_ B B A).inv by simp]
                  have := hq (B ⊗ A)
                  infer_instance
                infer_instance
              infer_instance
            have : Epi (B ◁ (B ◁ q)) := by
              rw [show B ◁ (B ◁ q) = (α_ B B A).inv ≫ (B ⊗ B) ◁ q ≫ (α_ B B B).hom by simp]
              have := hl (B ⊗ B)
              infer_instance
            infer_instance
          infer_instance
        rw [← cancel_epi ((q ⊗ₘ q) ⊗ₘ q)]
        have h1 : ((q ⊗ₘ q) ⊗ₘ q) ≫ m ▷ B ≫ m = μ[A] ▷ A ≫ μ[A] ≫ q := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hm, Category.comp_id,
            ← Category.id_comp q, ← tensorHom_comp_tensorHom_assoc,
            Category.id_comp, hm, tensorHom_id]
        have h2 : ((q ⊗ₘ q) ⊗ₘ q) ≫ (α_ B B B).hom ≫ B ◁ m ≫ m =
            (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] ≫ q := by
          rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, hm,
            Category.comp_id, ← Category.id_comp q, ← tensorHom_comp_tensorHom_assoc, Category.id_comp,
            hm, id_tensorHom]
        rw [h1, h2, MonObj.mul_assoc_assoc]
      inv := i
      left_inv := by
        rw [← cancel_epi q, comp_lift_assoc, Category.comp_id, hi]
        refine ((congrArg (fun f => lift (ι[A] ≫ q) f ≫ m) (Category.id_comp q).symm).trans
          (key _ _)).trans ?_
        rw [GrpObj.left_inv_assoc, comp_toUnit_assoc]
      right_inv := by
        rw [← cancel_epi q, comp_lift_assoc, Category.comp_id, hi]
        refine ((congrArg (fun f => lift f (ι[A] ≫ q) ≫ m) (Category.id_comp q).symm).trans
          (key _ _)).trans ?_
        rw [GrpObj.right_inv_assoc, comp_toUnit_assoc] }
  refine ⟨grp, ⟨?_⟩, { one_hom := rfl, mul_hom := hm.symm }⟩
  rw [← cancel_epi (q ⊗ₘ q)]
  change (q ⊗ₘ q) ≫ (β_ B B).hom ≫ m = (q ⊗ₘ q) ≫ m
  rw [BraidedCategory.braiding_naturality_assoc, hm, IsCommMonObj.mul_comm_assoc]

end CategoryTheory.GrpObj
