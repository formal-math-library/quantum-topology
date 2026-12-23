import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Extensions and an exact functor

Let `F` be an exact functor of abelian categories, and let a morphism `u : P ⟶ F Q` identify the
morphisms from `Q` to `M` with those from `P` to `F M`. If the images of injective objects have no
extensions by `P`, then `u` identifies the extensions of `M` by `Q` with those of `F M` by `P`.

For the restriction of scalars of sheaves of modules, `P` and `Q` may be the free sheaves of an
object of the site.

## Main results

* `CategoryTheory.bijective_precomp_mapExtAddHom`
-/

universe w w' v v' u u'

namespace CategoryTheory

open Abelian Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {D : Type u'} [Category.{v'} D]
  [Abelian D] [HasExt.{w'} D] [EnoughInjectives D] (F : D ⥤ C) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] {P : C} {Q : D} {u : P ⟶ F.obj Q}

/-- An exact functor identifies the extensions by `Q` with those by `P`, if it does so for morphisms
and the images of injective objects have no extensions by `P`. -/
theorem bijective_precomp_mapExtAddHom
    (h₀ : ∀ M : D, Function.Bijective fun g : Q ⟶ M ↦ u ≫ F.map g)
    (h : ∀ (I : D) [Injective I] (n : ℕ) (x : Ext P (F.obj I) (n + 1)), x = 0) (M : D) (n : ℕ) :
    Function.Bijective
      (((Ext.mk₀ u).precomp (F.obj M) (zero_add n)).comp (F.mapExtAddHom Q M n)) := by
  induction n generalizing M with
  | zero =>
    rw [← Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective Q M)]
    convert (Ext.mk₀_bijective P (F.obj M)).comp (h₀ M) using 1
    ext g
    simp [Ext.mapExactFunctor_mk₀]
  | succ n ih =>
    let I : InjectivePresentation M := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have hS' := hS.map_of_exact F
    have : Injective S.X₂ := I.injective
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
      ((Ext.mk₀ S.g).postcomp Q (add_zero n)) (hS.extClass.postcomp Q rfl)
      ((Ext.mk₀ (F.map S.g)).postcomp P (add_zero n)) (hS'.extClass.postcomp P rfl)
      _ _ _
      (by
        ext x
        simp [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀])
      (by
        ext x
        refine (Ext.comp_assoc _ _ _ (zero_add n) rfl (by lia)).trans ?_
        refine congrArg (Ext.comp (Ext.mk₀ u) · (zero_add _)) (Eq.symm ?_)
        exact (Ext.mapExactFunctor_comp ..).trans
          (congrArg (Ext.comp _ · rfl) (Ext.mapExactFunctor_extClass F hS)))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.covariant_sequence_exact₃' Q hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.covariant_sequence_exact₃' P hS' n (n + 1) rfl))
      (ih S.X₂).surjective (ih S.X₃)
      (fun x => Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl)
      (fun x => Ext.covariant_sequence_exact₁ _ hS' x (h _ _ _) rfl)

end CategoryTheory
