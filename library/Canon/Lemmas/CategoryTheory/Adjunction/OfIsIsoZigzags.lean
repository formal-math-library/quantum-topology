/-
Adjunctions from zigzags that are isomorphisms.
-/
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.NatIso

/-!
# Adjunctions from zigzags that are isomorphisms

Two natural transformations in the directions of a unit and a counit whose two zigzags are
isomorphisms, but not necessarily identities, give an adjunction: either one of the two may be
kept, the other being corrected by the inverse of a zigzag.

## Main results

* `CategoryTheory.Adjunction.ofIsIsoZigzags`: the adjunction with the given counit.
* `CategoryTheory.Adjunction.ofIsIsoZigzags'`: the adjunction with the given unit.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D} {G : D ⥤ C}
  (η : 𝟭 C ⟶ F ⋙ G) (ε : G ⋙ F ⟶ 𝟭 D)
  (h₁ : ∀ X, IsIso (F.map (η.app X) ≫ ε.app (F.obj X)))
  (h₂ : ∀ Y, IsIso (η.app (G.obj Y) ≫ G.map (ε.app Y)))

include h₁ h₂

/-- The map of morphisms given by the counit is bijective. -/
theorem bijective_map_comp_app (X : C) (Y : D) :
    Function.Bijective fun f : X ⟶ G.obj Y => F.map f ≫ ε.app Y := by
  have e₁ (g : F.obj X ⟶ Y) :
      F.map (η.app X ≫ G.map g) ≫ ε.app Y = (F.map (η.app X) ≫ ε.app (F.obj X)) ≫ g := by
    rw [F.map_comp, Category.assoc, Category.assoc]
    exact congrArg _ (ε.naturality g)
  have e₂ (f : X ⟶ G.obj Y) :
      η.app X ≫ G.map (F.map f ≫ ε.app Y) = f ≫ η.app (G.obj Y) ≫ G.map (ε.app Y) := by
    rw [G.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ G.map (ε.app Y)) (η.naturality f).symm
  constructor
  · intro f f' h
    have := h₂ Y
    rw [← cancel_mono (η.app (G.obj Y) ≫ G.map (ε.app Y)), ← e₂, ← e₂]
    exact congrArg (fun g => η.app X ≫ G.map g) h
  · intro g
    have := h₁ X
    exact ⟨η.app X ≫ G.map (inv (F.map (η.app X) ≫ ε.app (F.obj X)) ≫ g),
      (e₁ _).trans (IsIso.hom_inv_id_assoc _ g)⟩

/-- The map of morphisms given by the unit is bijective. -/
theorem bijective_app_comp_map (X : C) (Y : D) :
    Function.Bijective fun g : F.obj X ⟶ Y => η.app X ≫ G.map g := by
  have e₁ (g : F.obj X ⟶ Y) :
      F.map (η.app X ≫ G.map g) ≫ ε.app Y = (F.map (η.app X) ≫ ε.app (F.obj X)) ≫ g := by
    rw [F.map_comp, Category.assoc, Category.assoc]
    exact congrArg _ (ε.naturality g)
  have e₂ (f : X ⟶ G.obj Y) :
      η.app X ≫ G.map (F.map f ≫ ε.app Y) = f ≫ η.app (G.obj Y) ≫ G.map (ε.app Y) := by
    rw [G.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ G.map (ε.app Y)) (η.naturality f).symm
  constructor
  · intro g g' h
    have := h₁ X
    rw [← cancel_epi (F.map (η.app X) ≫ ε.app (F.obj X)), ← e₁, ← e₁]
    exact congrArg (fun f => F.map f ≫ ε.app Y) h
  · intro f
    have := h₂ Y
    refine ⟨F.map (f ≫ inv (η.app (G.obj Y) ≫ G.map (ε.app Y))) ≫ ε.app Y, (e₂ _).trans ?_⟩
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- **Isomorphic zigzags give an adjunction with the given counit.** -/
noncomputable def ofIsIsoZigzags : F ⊣ G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y => (Equiv.ofBijective _ (bijective_map_comp_app η ε h₁ h₂ X Y)).symm
      homEquiv_naturality_left_symm := fun {X' X Y} f g => by
        simp
      homEquiv_naturality_right := fun {X Y Y'} f g => by
        apply (bijective_map_comp_app η ε h₁ h₂ X Y').1
        have hf := (Equiv.ofBijective _ (bijective_map_comp_app η ε h₁ h₂ X Y)).apply_symm_apply f
        simp only [Equiv.ofBijective_apply] at hf
        show (Equiv.ofBijective _ (bijective_map_comp_app η ε h₁ h₂ X Y')) _ = _
        simp only [Equiv.apply_symm_apply, F.map_comp, Category.assoc]
        refine (congrArg (· ≫ g) hf).symm.trans ((Category.assoc _ _ _).trans ?_)
        exact congrArg _ (ε.naturality g).symm }

/-- Its counit is the given one. -/
theorem ofIsIsoZigzags_counit : (ofIsIsoZigzags η ε h₁ h₂).counit = ε := by
  ext Y
  simp [ofIsIsoZigzags]

/-- **Isomorphic zigzags give an adjunction with the given unit.** -/
noncomputable def ofIsIsoZigzags' : F ⊣ G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y => Equiv.ofBijective _ (bijective_app_comp_map η ε h₁ h₂ X Y)
      homEquiv_naturality_left_symm := fun {X' X Y} f g => by
        apply (bijective_app_comp_map η ε h₁ h₂ X' Y).1
        have hg := (Equiv.ofBijective _ (bijective_app_comp_map η ε h₁ h₂ X Y)).apply_symm_apply g
        simp only [Equiv.ofBijective_apply] at hg
        show (Equiv.ofBijective _ (bijective_app_comp_map η ε h₁ h₂ X' Y)) _ = _
        simp only [Equiv.apply_symm_apply, G.map_comp, ← Category.assoc]
        refine (congrArg (f ≫ ·) hg).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
        exact congrArg (· ≫ _) (η.naturality f)
      homEquiv_naturality_right := fun {X Y Y'} f g => by
        simp }

/-- Its unit is the given one. -/
theorem ofIsIsoZigzags'_unit : (ofIsIsoZigzags' η ε h₁ h₂).unit = η := by
  ext X
  simp [ofIsIsoZigzags']

end CategoryTheory.Adjunction
