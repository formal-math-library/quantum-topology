/-
Morphisms of quasitriangular Hopf monads are the braided functors between their modules.
-/
import Canon.CategoryTheory.Monad.HopfMonad.RMatrixHom
import Canon.Lemmas.Checks.HopfMonad.RMatrixBijection

/-!
# Morphisms of quasitriangular Hopf monads

A morphism of bimonads `f : T ⟶ T'` gives a strict monoidal functor `f* : (M, r) ↦ (M, r f_M)` from
the modules of `T'` to those of `T`. An R-matrix of `T` is the same as a braiding of its modules.
The morphisms of quasitriangular Hopf monads are the morphisms of bimonads for which `f*` is
braided.

## Main statements

* `Checks.HopfMonad.isQuasitriangularHom_iff`: morphisms of quasitriangular Hopf monads are the
  morphisms of bimonads for which `f*` preserves the braidings.
-/

universe v u

namespace Checks.HopfMonad

open CategoryTheory MonoidalCategory Monad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {T T' : Monad C} [T.toFunctor.OplaxMonoidal] [T'.toFunctor.OplaxMonoidal]
  [T.IsHopfMonad] [T'.IsHopfMonad]
  {R : ∀ X Y : C, X ⊗ Y ⟶ T.obj Y ⊗ T.obj X} {R' : ∀ X Y : C, X ⊗ Y ⟶ T'.obj Y ⊗ T'.obj X}

/-- Let `R` and `R'` be R-matrices of Hopf monads `T` and `T'`, and `b`, `b'` the braidings of the
modules that they give. A morphism of monads `f : T ⟶ T'` is a morphism of quasitriangular Hopf
monads exactly when it is a morphism of bimonads and the functor `f*` on modules carries `b'` to
`b`. -/
theorem isQuasitriangularHom_iff (f : T ⟶ T') (hR : T.IsRMatrix R) (hR' : T'.IsRMatrix R')
    {b : @BraidedCategory T.Algebra _ (Algebra.monoidalCategory (T := T))}
    (hb : ∀ M N : T.Algebra, braid b M N = R M.A N.A ≫ (N.a ⊗ₘ M.a))
    {b' : @BraidedCategory T'.Algebra _ (Algebra.monoidalCategory (T := T'))}
    (hb' : ∀ M N : T'.Algebra, braid b' M N = R' M.A N.A ≫ (N.a ⊗ₘ M.a)) :
    IsQuasitriangularHom f R R' ↔ IsBimonadHom f ∧ ∀ M N : T'.Algebra,
      braid b ((algebraFunctorOfMonadHom f).obj M) ((algebraFunctorOfMonadHom f).obj N) =
        braid b' M N := by
  have h (M N : T'.Algebra) :
      braid b ((algebraFunctorOfMonadHom f).obj M) ((algebraFunctorOfMonadHom f).obj N) =
        (R M.A N.A ≫ (f.app N.A ⊗ₘ f.app M.A)) ≫ (N.a ⊗ₘ M.a) := by
    rw [hb, Category.assoc, tensorHom_comp_tensorHom]
    rfl
  refine ⟨fun H => ⟨H.toIsBimonadHom, fun M N => ?_⟩, fun H => ⟨H.1, fun X Y => ?_⟩⟩
  · rw [h, hb', H.app_rMatrix]
  · have e : R (T'.obj X) (T'.obj Y) ≫ (f.app (T'.obj Y) ⊗ₘ f.app (T'.obj X)) ≫
          (T'.μ.app Y ⊗ₘ T'.μ.app X) =
        R' (T'.obj X) (T'.obj Y) ≫ (T'.μ.app Y ⊗ₘ T'.μ.app X) := by
      have := (h (T'.free.obj X) (T'.free.obj Y)).symm.trans ((H.2 _ _).trans (hb' _ _))
      rwa [Category.assoc] at this
    have e' := whisker_eq (T'.η.app X ⊗ₘ T'.η.app Y) e
    have n := hR.natural (T'.η.app X) (T'.η.app Y)
    have n' := hR'.natural (T'.η.app X) (T'.η.app Y)
    have u (Z : C) : T.map (T'.η.app Z) ≫ f.app (T'.obj Z) ≫ T'.μ.app Z = f.app Z := by
      have := f.naturality (T'.η.app Z)
      rw [reassoc_of% this, T'.right_unit]
      exact Category.comp_id _
    rw [reassoc_of% n, reassoc_of% n', tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, u, u, T'.right_unit, T'.right_unit] at e'
    exact e'.trans ((whisker_eq _ (id_tensorHom_id _ _)).trans (Category.comp_id _))

end Checks.HopfMonad
