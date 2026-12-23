import Canon.CategoryTheory.Monoidal.Module.Presentable
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Module structures on `V ⊗ −` twisted by automorphisms of `V`

The discrete monoidal category on a monoid `G` acts trivially on every category, on the left and
on the right: every object acts as the identity functor. The two trivial actions form a bimodule
whose middle associativity isomorphisms are identities.

For an object `V` of a monoidal category and `G` the group of automorphisms of `V`, the functor
`V ⊗ −` commutes with the trivial left action through `g ⊗ −` and with the trivial right action
through `d⁻¹ ⊗ −`. The two structures are compatible only where `g` and `d` commute; two
automorphisms of the rational plane that do not commute are given.
-/

universe v₁ u₁ v u

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace Discrete

variable (G : Type u₁) [Monoid G] (X : Type u) [Category.{v} X]

/-- The trivial left action of the discrete monoidal category on a monoid `G`: every object acts
as the identity functor. -/
@[reducible] def trivialLeftAction : MonoidalLeftAction (Discrete G) X where
  actionObj _ x := x
  actionHomLeft _ x := 𝟙 x
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ x := Iso.refl x
  actionUnitIso x := Iso.refl x

/-- The trivial right action of the discrete monoidal category on a monoid `G`. -/
@[reducible] def trivialRightAction : MonoidalRightAction (Discrete G) X where
  actionObj x _ := x
  actionHomLeft f _ := f
  actionHomRight x _ _ _ := 𝟙 x
  actionAssocIso x _ _ := Iso.refl x
  actionUnitIso x := Iso.refl x

attribute [local instance] trivialLeftAction trivialRightAction

/-- The two trivial actions form a bimodule, with identities as middle associativity
isomorphisms. -/
@[reducible] def trivialBimoduleAction (H : Type u₁) [Monoid H] :
    BimoduleAction (Discrete G) (Discrete H) X where
  middleAssoc _ x _ := Iso.refl x
  middleAssoc_naturality_left _ _ _ := rfl
  middleAssoc_naturality_mid _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  middleAssoc_naturality_right _ _ _ _ _ := rfl
  pentagon_left _ _ x _ := by
    show 𝟙 x ≫ 𝟙 x = 𝟙 x ≫ 𝟙 x ≫ 𝟙 x
    simp
  pentagon_right _ x _ _ := by
    show 𝟙 x ≫ 𝟙 x = 𝟙 x ≫ 𝟙 x ≫ 𝟙 x
    simp
  triangle_left x _ := Category.comp_id (𝟙 x)
  triangle_right _ x := Category.comp_id (𝟙 x)

end Discrete

section Twist

variable {X : Type u} [Category.{v} X] [MonoidalCategory X] (V : X)

attribute [local instance] Discrete.trivialLeftAction Discrete.trivialRightAction
  Discrete.trivialBimoduleAction

/-- `V ⊗ −` commutes with the trivial left action of the automorphisms of `V`, through the
automorphism itself: the structure isomorphism at `g` and `m` is `g ⊗ m`. -/
@[reducible] def autLeftLinear : (tensorLeft V).LeftLinear (Discrete (Aut V)) where
  μₗ g m := g.as.hom ▷ m
  δₗ g m := g.as.inv ▷ m
  μₗ_naturality_left := by
    rintro ⟨c⟩ ⟨c'⟩ f m
    obtain rfl : c = c' := Discrete.eq_of_hom f
    show 𝟙 (V ⊗ m) ≫ c.hom ▷ m = c.hom ▷ m ≫ V ◁ 𝟙 m
    simp
  μₗ_naturality_right := by
    intro c m m' f
    exact whisker_exchange c.as.hom f
  μₗ_associativity := by
    intro c c' m
    show (c.as * c'.as).hom ▷ m ≫ V ◁ 𝟙 m = 𝟙 (V ⊗ m) ≫ c'.as.hom ▷ m ≫ c.as.hom ▷ m
    rw [whiskerLeft_id, Category.comp_id, Category.id_comp]
    exact comp_whiskerRight c'.as.hom c.as.hom m
  μₗ_unitality := by
    intro m
    show 𝟙 (V ⊗ m) = (Iso.refl V).hom ▷ m ≫ V ◁ 𝟙 m
    simp
  δₗ_naturality_left := by
    rintro ⟨c⟩ ⟨c'⟩ f m
    obtain rfl : c = c' := Discrete.eq_of_hom f
    show V ◁ 𝟙 m ≫ c.inv ▷ m = c.inv ▷ m ≫ 𝟙 (V ⊗ m)
    simp
  δₗ_naturality_right := by
    intro c m m' f
    exact whisker_exchange c.as.inv f
  δₗ_associativity := by
    intro c c' m
    show (c.as * c'.as).inv ▷ m ≫ 𝟙 (V ⊗ m) = V ◁ 𝟙 m ≫ c.as.inv ▷ m ≫ c'.as.inv ▷ m
    rw [whiskerLeft_id, Category.comp_id, Category.id_comp]
    exact comp_whiskerRight c.as.inv c'.as.inv m
  δₗ_unitality_inv := by
    intro m
    show 𝟙 (V ⊗ m) = V ◁ 𝟙 m ≫ (Iso.refl V).inv ▷ m
    simp
  μₗ_comp_δₗ := by
    intro c m
    exact hom_inv_whiskerRight c.as m
  δₗ_comp_μₗ := by
    intro c m
    exact inv_hom_whiskerRight c.as m

/-- `V ⊗ −` commutes with the trivial right action of the automorphisms of `V`, through the
inverse automorphism: the structure isomorphism at `m` and `d` is `d⁻¹ ⊗ m`. -/
@[reducible] def autRightLinear : (tensorLeft V).RightLinear (Discrete (Aut V)) where
  μᵣ m d := d.as.inv ▷ m
  δᵣ m d := d.as.hom ▷ m
  μᵣ_naturality_right := by
    rintro m ⟨c⟩ ⟨c'⟩ f
    obtain rfl : c = c' := Discrete.eq_of_hom f
    show 𝟙 (V ⊗ m) ≫ c.inv ▷ m = c.inv ▷ m ≫ V ◁ 𝟙 m
    simp
  μᵣ_naturality_left := by
    intro m m' f c
    exact whisker_exchange c.as.inv f
  μᵣ_associativity := by
    intro m c c'
    show (c.as * c'.as).inv ▷ m ≫ V ◁ 𝟙 m = 𝟙 (V ⊗ m) ≫ c.as.inv ▷ m ≫ c'.as.inv ▷ m
    rw [whiskerLeft_id, Category.comp_id, Category.id_comp]
    exact comp_whiskerRight c.as.inv c'.as.inv m
  μᵣ_unitality := by
    intro m
    show 𝟙 (V ⊗ m) = (Iso.refl V).inv ▷ m ≫ V ◁ 𝟙 m
    simp
  δᵣ_naturality_right := by
    rintro m ⟨c⟩ ⟨c'⟩ f
    obtain rfl : c = c' := Discrete.eq_of_hom f
    show V ◁ 𝟙 m ≫ c.hom ▷ m = c.hom ▷ m ≫ 𝟙 (V ⊗ m)
    simp
  δᵣ_naturality_left := by
    intro m m' f c
    exact whisker_exchange c.as.hom f
  δᵣ_associativity := by
    intro m c c'
    show (c.as * c'.as).hom ▷ m ≫ 𝟙 (V ⊗ m) = V ◁ 𝟙 m ≫ c'.as.hom ▷ m ≫ c.as.hom ▷ m
    rw [whiskerLeft_id, Category.comp_id, Category.id_comp]
    exact comp_whiskerRight c'.as.hom c.as.hom m
  δᵣ_unitality_inv := by
    intro m
    show 𝟙 (V ⊗ m) = V ◁ 𝟙 m ≫ (Iso.refl V).hom ▷ m
    simp
  μᵣ_comp_δᵣ := by
    intro m c
    exact inv_hom_whiskerRight c.as m
  δᵣ_comp_μᵣ := by
    intro m c
    exact hom_inv_whiskerRight c.as m

/-- Whiskering with the unit object on the right is faithful. -/
theorem eq_of_whiskerRight_unit_eq {A B : X} {f g : A ⟶ B} (h : f ▷ 𝟙_ X = g ▷ 𝟙_ X) : f = g := by
  rw [← cancel_epi (ρ_ A).hom, ← rightUnitor_naturality, ← rightUnitor_naturality, h]

end Twist

namespace AutTwist

/-- The plane `ℚ × ℚ`, as a rational vector space. -/
abbrev plane : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℚ × ℚ)

/-- The automorphism of the plane that exchanges the two coordinates. -/
noncomputable def swap : Aut plane := (LinearEquiv.prodComm ℚ ℚ ℚ).toModuleIso

/-- The automorphism of the plane that changes the sign of the second coordinate. -/
noncomputable def flip : Aut plane :=
  ((LinearEquiv.refl ℚ ℚ).prodCongr (LinearEquiv.neg ℚ)).toModuleIso

/-- The exchange of the coordinates and the change of sign of the second one do not commute. -/
theorem flip_hom_comp_swap_hom_ne : flip.hom ≫ swap.hom ≠ swap.hom ≫ flip.hom := by
  intro h
  have h' := congrArg (fun f : plane ⟶ plane => (f.hom (1, 0) : ℚ × ℚ).2) h
  simp [swap, flip] at h'
  exact absurd h' (by decide)

/-- Multiplication by zero on the plane, tensored with the unit object, is not an isomorphism. -/
theorem not_isIso_zero_smul_whiskerRight_unit :
    ¬ IsIso (((0 : ℚ) • 𝟙 plane) ▷ 𝟙_ (ModuleCat.{0} ℚ)) := by
  intro h
  have h0 : ((0 : ℚ) • 𝟙 plane) ▷ 𝟙_ (ModuleCat.{0} ℚ) = 0 := by
    rw [zero_smul]
    exact MonoidalPreadditive.zero_whiskerRight
  rw [h0] at h
  have h1 : 𝟙 (plane ⊗ 𝟙_ (ModuleCat.{0} ℚ)) = 0 := by
    have := IsIso.hom_inv_id (0 : plane ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ plane ⊗ 𝟙_ (ModuleCat.{0} ℚ))
    rw [Limits.zero_comp] at this
    exact this.symm
  have h2 : 𝟙 plane = 0 := by
    rw [← (ρ_ plane).inv_hom_id, ← Category.id_comp (ρ_ plane).hom, h1, Limits.zero_comp,
      Limits.comp_zero]
  have h3 := congrArg (fun f : plane ⟶ plane => (f.hom (1, 0) : ℚ × ℚ).1) h2
  simp at h3

end AutTwist

end CategoryTheory
