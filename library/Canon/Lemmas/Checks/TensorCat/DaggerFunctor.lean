/-
Daggers as functors to the opposite category.
-/
import Canon.TensorCat.Unitary

/-!
# Daggers as functors to the opposite category

There are two ways to give a dagger on a `ℂ`-linear category `C`.  `TensorCat.DaggerCategory` lists
the adjoints of the morphisms and their laws, with no law for identities.  Definition 3.15 of Lan,
Kong and Wen packs the adjoints into one functor `C ⥤ Cᵒᵖ`.  This file shows that the two agree.

* `exists_dagger_iff_exists_functor`: a family of maps `(X ⟶ Y) → (Y ⟶ X)` is a dagger exactly when
  it is additive, conjugate-homogeneous and involutive and comes from a functor `C ⥤ Cᵒᵖ` with the
  objects unchanged.
-/

universe v u

open CategoryTheory TensorCat Opposite

namespace Checks.DaggerFunctor

variable {C : Type u} [Category.{v} C]

/-- The morphism `Y ⟶ X` that a functor from `C` to its opposite, with the objects unchanged,
assigns to a morphism `f : X ⟶ Y`. -/
def adjoint (F : C ⥤ Cᵒᵖ) (h : ∀ X, F.obj X = op X) {X Y : C} (f : X ⟶ Y) : Y ⟶ X :=
  (eqToHom (h X).symm ≫ F.map f ≫ eqToHom (h Y)).unop

/-- The adjoint of an identity is the identity. -/
theorem adjoint_id (F : C ⥤ Cᵒᵖ) (h : ∀ X, F.obj X = op X) (X : C) : adjoint F h (𝟙 X) = 𝟙 X := by
  simp [adjoint]

/-- The adjoint of a composite is the composite of the adjoints in the opposite order. -/
theorem adjoint_comp (F : C ⥤ Cᵒᵖ) (h : ∀ X, F.obj X = op X) {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) : adjoint F h (f ≫ g) = adjoint F h g ≫ adjoint F h f := by
  simp [adjoint, ← unop_comp]

variable [Preadditive C] [Linear ℂ C]

/-- **Daggers are anti-linear involutive functors to the opposite category.**  A family of maps
`(X ⟶ Y) → (Y ⟶ X)` is the dagger of a `*`-category exactly when it is the action on morphisms of a
functor `C ⥤ Cᵒᵖ` that leaves the objects unchanged, is additive, sends `a • f` to the multiple by
the conjugate of `a`, and is an involution. -/
theorem exists_dagger_iff_exists_functor (star : ∀ {X Y : C}, (X ⟶ Y) → (Y ⟶ X)) :
    (∃ d : DaggerCategory C, ∀ {X Y : C} (f : X ⟶ Y), d.dagger f = star f) ↔
      (∃ (F : C ⥤ Cᵒᵖ) (h : ∀ X, F.obj X = op X),
        ∀ {X Y : C} (f : X ⟶ Y), star f = adjoint F h f) ∧
      (∀ {X Y : C} (f g : X ⟶ Y), star (f + g) = star f + star g) ∧
      (∀ {X Y : C} (a : ℂ) (f : X ⟶ Y), star (a • f) = starRingEnd ℂ a • star f) ∧
      ∀ {X Y : C} (f : X ⟶ Y), star (star f) = f := by
  constructor
  · rintro ⟨d, hd⟩
    have hid : ∀ X : C, d.dagger (𝟙 X) = 𝟙 X := fun X => by
      have h := d.dagger_comp (d.dagger (𝟙 X)) (𝟙 X)
      rwa [Category.comp_id, d.dagger_dagger, Category.comp_id, eq_comm] at h
    refine ⟨⟨{ obj := op, map := fun f => (d.dagger f).op, map_id := fun X => by rw [hid, op_id],
               map_comp := fun f g => by rw [d.dagger_comp, op_comp] },
        fun X => rfl, fun {X Y} f => ?_⟩, fun f g => ?_, fun a f => ?_, fun f => ?_⟩
    · simp [adjoint, hd]
    · simp only [← hd, map_add]
    · simp only [← hd, map_smulₛₗ]
    · rw [← hd, ← hd, d.dagger_dagger]
  · rintro ⟨⟨F, h, hF⟩, hadd, hsmul, hinv⟩
    exact ⟨{ dagger := fun {X Y} => { toFun := star, map_add' := hadd, map_smul' := hsmul }
             dagger_comp := fun f g => by
               change star (f ≫ g) = star g ≫ star f
               rw [hF, hF, hF, adjoint_comp]
             dagger_dagger := hinv }, fun f => rfl⟩

end Checks.DaggerFunctor
