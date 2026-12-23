import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Extensions along a fully faithful exact functor

Let `F` be a fully faithful exact functor out of an abelian category with enough injectives. If
the extensions of `F M` by the images of injective objects vanish in positive degrees, then `F` is
bijective on the extensions of `M` by every object.

## Main results

* `CategoryTheory.Functor.mapExtAddHom_bijective_of_injective`: the statement.
-/

universe w w' v v' u u'

noncomputable section

namespace CategoryTheory.Functor

open Limits Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] {D : Type u'}
  [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [HasExt.{w} C] [HasExt.{w'} D]

/-- A fully faithful exact functor is bijective on the extensions out of `M` if its values at
injective objects have no higher extensions out of the value at `M`. -/
theorem mapExtAddHom_bijective_of_injective [F.Full] [F.Faithful] (M : C)
    (h : ∀ (I : C), Injective I → ∀ n : ℕ, Subsingleton (Ext (F.obj M) (F.obj I) (n + 1)))
    (N : C) (n : ℕ) : Function.Bijective (F.mapExtAddHom M N n) := by
  induction n generalizing N with
  | zero =>
    rw [mapExtAddHom_coe, Ext.mapExactFunctor₀]
    exact (Ext.homEquiv₀.symm.bijective.comp
      (FullyFaithful.ofFullyFaithful F).homEquiv.bijective).comp
      Ext.homEquiv₀.bijective
  | succ n ih =>
    let S : ShortComplex C :=
      ShortComplex.mk (Injective.ι N) (cokernel.π (Injective.ι N)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel S.f) }
    have hFS := hS.map_of_exact F
    have hI : Injective S.X₂ := Injective.injective_under N
    have comm (x : Ext M S.X₃ n) :
        F.mapExtAddHom M S.X₁ (n + 1) (x.comp hS.extClass rfl) =
          (F.mapExtAddHom M S.X₃ n x).comp hFS.extClass rfl :=
      (Ext.mapExactFunctor_comp F x hS.extClass rfl).trans
        (congrArg (fun y => (x.mapExactFunctor F).comp y rfl)
          (Ext.mapExactFunctor_extClass F hS))
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun z => ?_⟩
    · obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ M hS z
        ((Ext.eq_zero_of_injective _)) rfl
      subst hx
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (F.obj M) hFS (F.mapExtAddHom M S.X₃ n x)
        rfl ((comm x).symm.trans hz)
      obtain ⟨y', rfl⟩ := (ih S.X₂).2 y
      have hxy : x = y'.comp (Ext.mk₀ S.g) (add_zero n) := by
        refine (ih S.X₃).1 (hy.symm.trans ?_)
        refine ((Ext.mapExactFunctor_comp F y' (Ext.mk₀ S.g) (add_zero n)).trans ?_).symm
        exact congrArg (fun e => (y'.mapExactFunctor F).comp e (add_zero n))
          (Ext.mapExactFunctor_mk₀ F S.g)
      rw [hxy, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
    · obtain ⟨x', hx⟩ := Ext.covariant_sequence_exact₁ (F.obj M) hFS z
        ((h S.X₂ hI n).elim _ _) rfl
      obtain ⟨x, rfl⟩ := (ih S.X₃).2 x'
      exact ⟨x.comp hS.extClass rfl, (comm x).trans hx⟩

end CategoryTheory.Functor

end
