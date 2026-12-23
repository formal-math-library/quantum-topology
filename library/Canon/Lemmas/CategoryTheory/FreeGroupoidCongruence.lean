import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory

/-!
# Free groupoids and congruences

Let a congruence on a category relate only morphisms that are equal in every groupoid, and let every
morphism have an inverse up to the congruence.  Then the morphisms of the free groupoid on the
category are the classes of morphisms.

## Main results

* `CategoryTheory.FreeGroupoid.homMk_eq_iff`, `CategoryTheory.FreeGroupoid.homMk_surjective`
-/

universe v u

namespace CategoryTheory.FreeGroupoid

variable {C : Type u} [Category.{v} C] (r : HomRel C)
  (hi : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ g : Y ⟶ X, r (f ≫ g) (𝟙 X))

include hi

/-- If every morphism has an inverse up to a relation, the quotient is a groupoid. -/
theorem isIso_of_rel {X Y : Quotient r} (f : X ⟶ Y) : IsIso f := by
  have h {X Y : Quotient r} (f : X ⟶ Y) : ∃ g, f ≫ g = 𝟙 X := by
    obtain ⟨f, rfl⟩ := (Quotient.functor r).map_surjective f
    obtain ⟨g, hg⟩ := hi f
    exact ⟨(Quotient.functor r).map g, Quotient.sound r hg⟩
  obtain ⟨g, hg⟩ := h f
  obtain ⟨l, hl⟩ := h g
  have : f = l := by rw [← Category.comp_id f, ← hl, ← Category.assoc, hg, Category.id_comp]
  exact ⟨g, hg, this ▸ hl⟩

variable (hr : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), r f g → homMk f = homMk g)

include hr

/-- Morphisms are equal in the free groupoid exactly when they are related. -/
theorem homMk_eq_iff [Congruence r] {X Y : C} (f g : X ⟶ Y) : homMk f = homMk g ↔ r f g := by
  refine ⟨fun h => ?_, hr f g⟩
  let _ : Groupoid (Quotient r) := Groupoid.ofIsIso fun f => isIso_of_rel r hi f
  have h' := congrArg (lift (Quotient.functor r)).map h
  rw [lift_map_homMk, lift_map_homMk] at h'
  exact (Quotient.functor_map_eq_iff r f g).1 h'

/-- Every morphism of the free groupoid is the image of one. -/
theorem homMk_surjective (X Y : C) : Function.Surjective (homMk : (X ⟶ Y) → (mk X ⟶ mk Y)) := by
  intro φ
  let _ : Groupoid (Quotient r) := Groupoid.ofIsIso fun f => isIso_of_rel r hi f
  let G : Quotient r ⥤ FreeGroupoid C := Quotient.lift r (of C) hr
  have hG : lift (Quotient.functor r) ⋙ G = 𝟭 _ :=
    (lift_unique (of C) _ (by rw [← Functor.assoc, lift_spec, Quotient.lift_spec])).trans
      (lift_unique (of C) (𝟭 _) rfl).symm
  obtain ⟨f, hf⟩ := (Quotient.functor r).map_surjective ((lift (Quotient.functor r)).map φ)
  exact ⟨f, (congrArg G.map hf).trans ((Functor.congr_hom hG φ).trans
    ((Category.id_comp _).trans (Category.comp_id φ)))⟩

end CategoryTheory.FreeGroupoid
