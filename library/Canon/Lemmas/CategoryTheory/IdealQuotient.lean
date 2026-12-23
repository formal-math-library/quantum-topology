/-
The quotient of a preadditive category by the ideal that some morphisms generate.
-/
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.CategoryTheory.Quotient.Preadditive

/-!
# Quotients of preadditive categories by ideals

Setting some morphisms of a preadditive category to zero gives a preadditive category.

## Main definitions

* `CategoryTheory.Preadditive.idealRel G`: the smallest relation, compatible with composition and
  with addition, by which every morphism with the property `G` is related to zero.
-/

namespace CategoryTheory.Preadditive

variable {C : Type*} [Category* C] [Preadditive C]

/-- The relation by which the morphisms with the property `G` are set to zero: two morphisms `f` and
`g` are related when `f - g` lies in the ideal that these morphisms generate, that is, when it is a
sum of composites `a ≫ x ≫ b`, or of their negatives, in which `x` has the property `G`. -/
def idealRel (G : ∀ ⦃X Y : C⦄, (X ⟶ Y) → Prop) : HomRel C := fun X Y f g =>
  f - g ∈ AddSubgroup.closure {y | ∃ (X' Y' : C) (a : X ⟶ X') (x : X' ⟶ Y') (b : Y' ⟶ Y),
    G x ∧ y = a ≫ x ≫ b}

variable {G : ∀ ⦃X Y : C⦄, (X ⟶ Y) → Prop}

theorem idealRel_zero {X Y : C} {x : X ⟶ Y} (hx : G x) : idealRel G x 0 :=
  AddSubgroup.subset_closure ⟨X, Y, 𝟙 X, x, 𝟙 Y, hx, by simp⟩

instance : Congruence (idealRel G) where
  equivalence :=
    { refl := fun f => by
        rw [idealRel, sub_self]
        exact zero_mem _
      symm := fun {f g} h => by
        rw [idealRel, ← neg_sub]
        exact neg_mem h
      trans := fun {f g h} h₁ h₂ => by
        rw [idealRel, ← sub_add_sub_cancel f g h]
        exact add_mem h₁ h₂ }
  comp_left := fun {X Y Z} f g g' h => by
    rw [idealRel, ← comp_sub]
    refine AddSubgroup.closure_le (K := (AddSubgroup.closure _).comap (leftComp Z f)) |>.2 ?_ h
    rintro _ ⟨X', Y', a, x, b, hx, rfl⟩
    exact AddSubgroup.subset_closure ⟨X', Y', f ≫ a, x, b, hx, by simp [leftComp]⟩
  comp_right := fun {X Y Z} f f' g h => by
    rw [idealRel, ← sub_comp]
    refine AddSubgroup.closure_le (K := (AddSubgroup.closure _).comap (rightComp X g)) |>.2 ?_ h
    rintro _ ⟨X', Y', a, x, b, hx, rfl⟩
    exact AddSubgroup.subset_closure ⟨X', Y', a, x, b ≫ g, hx, by simp [rightComp]⟩

theorem idealRel_add ⦃X Y : C⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y) (hf : idealRel G f₁ f₂)
    (hg : idealRel G g₁ g₂) : idealRel G (f₁ + g₁) (f₂ + g₂) := by
  rw [idealRel, add_sub_add_comm]
  exact add_mem hf hg

instance : Preadditive (Quotient (idealRel G)) :=
  Quotient.preadditive _ idealRel_add

instance : (Quotient.functor (idealRel G)).Additive :=
  Quotient.functor_additive _ idealRel_add

/-- An additive functor that takes the morphisms with the property `G` to zero takes two morphisms
that are equal modulo the ideal to the same morphism. -/
theorem map_eq_of_idealRel {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (hF : ∀ ⦃X Y : C⦄ (x : X ⟶ Y), G x → F.map x = 0) {X Y : C} {f g : X ⟶ Y}
    (h : idealRel G f g) : F.map f = F.map g := by
  rw [← sub_eq_zero, ← F.map_sub]
  refine (AddSubgroup.closure_le F.mapAddHom.ker).2 ?_ h
  rintro _ ⟨X', Y', a, x, b, hx, rfl⟩
  show F.map (a ≫ x ≫ b) = 0
  rw [F.map_comp, F.map_comp, hF x hx, Limits.zero_comp, Limits.comp_zero]

end CategoryTheory.Preadditive
