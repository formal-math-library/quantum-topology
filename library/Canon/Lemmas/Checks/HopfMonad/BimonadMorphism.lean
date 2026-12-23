/-
Morphisms of bimonads are the strict monoidal functors between their modules.
-/
import Canon.CategoryTheory.Monad.HopfMonad

/-!
# Morphisms of bimonads

A morphism of monads `f : T ⟶ T'` gives the functor `f* : (M, r) ↦ (M, r f_M)` from the modules of
`T'` to those of `T`. By a lemma of Bruguières and Virelizier `f ↦ f*` is a bijection between the
morphisms of bimonads and the functors over `C` that are strict monoidal. Here `f` is shown to be a
morphism of bimonads exactly when `f*` preserves tensor products and the unit.

## Main statements

* `Checks.HopfMonad.isBimonadHom_iff`: morphisms of bimonads are the morphisms of monads for which
  `f*` preserves tensor products and the unit.
-/

universe v u

namespace Checks.HopfMonad

open CategoryTheory MonoidalCategory Monad

open Functor.OplaxMonoidal (δ)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

omit [MonoidalCategory C] in
/-- Two modules on the same object are equal exactly when the actions are. -/
theorem algebra_eq_iff {T : Monad C} {A : C} {a b : T.obj A ⟶ A} {ua ub aa ab} :
    (⟨A, a, ua, aa⟩ : T.Algebra) = ⟨A, b, ub, ab⟩ ↔ a = b :=
  ⟨fun h => by injection h, fun h => by subst h; rfl⟩

variable {T T' : Monad C} [T.toFunctor.OplaxMonoidal] [T'.toFunctor.OplaxMonoidal]
  [T.IsBimonad] [T'.IsBimonad]

/-- A morphism of monads `f : T ⟶ T'` is a morphism of bimonads exactly when the functor `f*` on
modules carries tensor products to tensor products and the unit to the unit. -/
theorem isBimonadHom_iff (f : T ⟶ T') :
    IsBimonadHom f ↔
      (∀ M N : T'.Algebra,
        (algebraFunctorOfMonadHom f).obj ((Algebra.monoidalCategory (T := T')).tensorObj M N) =
          (Algebra.monoidalCategory (T := T)).tensorObj ((algebraFunctorOfMonadHom f).obj M)
            ((algebraFunctorOfMonadHom f).obj N)) ∧
      (algebraFunctorOfMonadHom f).obj (Algebra.monoidalCategory (T := T')).tensorUnit =
        (Algebra.monoidalCategory (T := T)).tensorUnit := by
  have h₁ (M N : T'.Algebra) :
      (algebraFunctorOfMonadHom f).obj ((Algebra.monoidalCategory (T := T')).tensorObj M N) =
          (Algebra.monoidalCategory (T := T)).tensorObj ((algebraFunctorOfMonadHom f).obj M)
            ((algebraFunctorOfMonadHom f).obj N) ↔
        f.app (M.A ⊗ N.A) ≫ δ T'.toFunctor M.A N.A ≫ (M.a ⊗ₘ N.a) =
          δ T.toFunctor M.A N.A ≫ ((f.app M.A ≫ M.a) ⊗ₘ (f.app N.A ≫ N.a)) :=
    algebra_eq_iff
  have h₂ : (algebraFunctorOfMonadHom f).obj (Algebra.monoidalCategory (T := T')).tensorUnit =
        (Algebra.monoidalCategory (T := T)).tensorUnit ↔
      f.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η T'.toFunctor =
        Functor.OplaxMonoidal.η T.toFunctor :=
    algebra_eq_iff
  simp only [h₁, h₂]
  refine ⟨fun h => ⟨fun M N => ?_, h.app_counit⟩, fun h => ⟨fun X Y => ?_, h.2⟩⟩
  · rw [reassoc_of% (h.app_δ M.A N.A), tensorHom_comp_tensorHom]
  · have e : (T'.map (T'.η.app X) ⊗ₘ T'.map (T'.η.app Y)) ≫ (T'.μ.app X ⊗ₘ T'.μ.app Y) =
        𝟙 (T'.obj X ⊗ T'.obj Y) := by
      rw [tensorHom_comp_tensorHom, T'.right_unit, T'.right_unit]
      exact id_tensorHom_id _ _
    have h' : f.app (T'.obj X ⊗ T'.obj Y) ≫ δ T'.toFunctor (T'.obj X) (T'.obj Y) ≫
          (T'.μ.app X ⊗ₘ T'.μ.app Y) =
        δ T.toFunctor (T'.obj X) (T'.obj Y) ≫
          ((f.app (T'.obj X) ≫ T'.μ.app X) ⊗ₘ (f.app (T'.obj Y) ≫ T'.μ.app Y)) :=
      h.1 (T'.free.obj X) (T'.free.obj Y)
    have n (Z : C) : T.map (T'.η.app Z) ≫ f.app (T'.obj Z) ≫ T'.μ.app Z = f.app Z := by
      have := f.naturality (T'.η.app Z)
      rw [reassoc_of% this, T'.right_unit]
      exact Category.comp_id _
    have h'' := whisker_eq (T.map (T'.η.app X ⊗ₘ T'.η.app Y)) h'
    have n' := f.naturality (T'.η.app X ⊗ₘ T'.η.app Y)
    rw [reassoc_of% n', ← Functor.OplaxMonoidal.δ_natural_assoc, e,
      ← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom, n, n] at h''
    exact (whisker_eq _ (Category.comp_id _).symm).trans h''

end Checks.HopfMonad
