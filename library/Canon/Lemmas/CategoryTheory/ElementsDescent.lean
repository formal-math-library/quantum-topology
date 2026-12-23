import Mathlib.CategoryTheory.Elements

/-!
# Functors on a category of elements that do not see the elements

If a functor to types has no empty value, then its category of elements is surjective on the base on
composable arrows.  So a functor on it that takes the same value on all arrows over an arrow of the
base is the same as a functor on the base.

## Main definitions

* `CategoryTheory.CategoryOfElements.lift`: the arrow from a given element over an arrow.

## Main results

* `CategoryTheory.CategoryOfElements.existsUnique_π_comp`
-/

universe w v u v' u'

namespace CategoryTheory.CategoryOfElements

variable {C : Type u} [Category.{v} C] {F : C ⥤ Type w} {E : Type u'} [Category.{v'} E]

/-- The arrow from a given element over an arrow of the base. -/
abbrev lift {X Y : C} (f : X ⟶ Y) (x : F.obj X) : F.elementsMk X x ⟶ F.elementsMk Y (F.map f x) :=
  homMk _ _ f rfl

/-- Equalities of elements lie over equalities of objects. -/
theorem eqToHom_val {p q : F.Elements} (h : p = q) :
    (eqToHom h).val = eqToHom (congrArg Sigma.fst h) := by
  subst h
  rfl

/-- **A functor on a category of elements that takes the same value on all arrows over an arrow of
the base comes from exactly one functor on the base**, if no value of the functor to types is
empty. -/
theorem existsUnique_π_comp [∀ X, Nonempty (F.obj X)] (Φ : F.Elements ⥤ E)
    (h : ∀ {X Y : C} (f : X ⟶ Y) (x x' : F.obj X),
      Arrow.mk (Φ.map (lift f x)) = Arrow.mk (Φ.map (lift f x'))) :
    ∃! Ψ : C ⥤ E, π F ⋙ Ψ = Φ := by
  have ho : ∀ {X : C} (x x' : F.obj X), Φ.obj (F.elementsMk X x) = Φ.obj (F.elementsMk X x') :=
    fun {X} x x' => congrArg Comma.left (h (𝟙 X) x x')
  let s : ∀ X, F.obj X := fun X => Classical.arbitrary _
  let Ψ : C ⥤ E :=
    { obj := fun X => Φ.obj (F.elementsMk X (s X))
      map := fun f => Φ.map (lift f (s _)) ≫ eqToHom (ho _ _)
      map_id := fun X => by
        have e : lift (𝟙 X) (s X) = eqToHom (congrArg (F.elementsMk X) (by simp)) :=
          Subtype.ext (by rw [eqToHom_val]; rfl)
        rw [e, eqToHom_map, eqToHom_trans, eqToHom_refl]
      map_comp := fun {X Y Z} f g => by
        have e : lift (f ≫ g) (s X) = lift f (s X) ≫ lift g (F.map f (s X)) ≫
            eqToHom (congrArg (F.elementsMk Z) (by simp)) :=
          Subtype.ext (by simp [eqToHom_val])
        rw [e, Φ.map_comp, Φ.map_comp,
          ((Arrow.mk_eq_mk_iff _ _).1 (h g (F.map f (s X)) (s Y))).2.2, eqToHom_map]
        simp }
  have hΨ : π F ⋙ Ψ = Φ := by
    refine Functor.hext (fun p => ho _ _) ?_
    rintro ⟨X, x⟩ ⟨Y, y⟩ ⟨(f : X ⟶ Y), hf⟩
    obtain rfl : F.map f x = y := hf
    exact (comp_eqToHom_heq _ _).trans (congr_arg_heq Comma.hom (h f (s X) x))
  refine ⟨Ψ, hΨ, fun Ψ' h' => ?_⟩
  have e := h'.trans hΨ.symm
  exact Functor.hext (fun X => Functor.congr_obj e (F.elementsMk X (s X))) fun X Y f =>
    Functor.hcongr_hom e (lift f (s X))

end CategoryTheory.CategoryOfElements
