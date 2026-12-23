/-
Relative Deligne–Kelly products with a left module category that is free on one object.
-/
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.FreeGenerator
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.InducedModule.Left

/-!
# Relative products with a free left module category of rank one

Let `C` act on `M` from the right and on `N` from the left and let `g : N` be a generator: the
functor `c ↦ c ⊙ₗ g` is an equivalence `C ≌ N`.

* `BraidedDualizability.isEquivalence_flip_obj_generator`: in every relative Deligne–Kelly product
  `U : M × N → Q` the functor `m ↦ U (m, g)` is an equivalence `M ≌ Q`.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

attribute [local instance] Canon.monoidalOppositePreadditive Canon.monoidalOppositeLinear
  MonoidalLeftAction.monoidalOppositeLeftAction MonoidalRightAction.monoidalOppositeRightAction

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction C M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

/-- If `c ↦ c ⊙ₗ g` is an equivalence from the acting category onto `N`, then `m ↦ U (m, g)` is
an equivalence from `M` onto every relative product `U` of `M` and `N`. -/
theorem isEquivalence_flip_obj_generator {U : TensorCat.BalancedFunctor k C M N Q}
    (hU : IsRelativeDeligneKellyProduct k U) [IsLocallyPresentable.{u} M]
    [IsLocallyPresentable.{u} N]
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C M))
    (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C N)) (g : N)
    [((MonoidalLeftAction.curriedAction C N).flip.obj g).IsEquivalence] :
    (U.functor.flip.obj g).IsEquivalence := by
  have hM' := isCocontinuousBilinear_iff.1 hM
  have hN' := isCocontinuousBilinear_iff.1 hN
  have h := ((isRelativeDeligneKellyProduct_iff U).1 hU).unflip
  have : (CategoryTheory.unmopFunctor C).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (CategoryTheory.unmopFunctor C) (CategoryTheory.mopFunctor C)
      (Iso.refl _) (Iso.refl _)).isEquivalence_functor
  have : ((MonoidalRightAction.curriedAction Cᴹᵒᵖ N).flip.obj g).IsEquivalence :=
    Functor.isEquivalence_of_iso
      (F := CategoryTheory.unmopFunctor C ⋙ (MonoidalLeftAction.curriedAction C N).flip.obj g)
      (Iso.refl _)
  have hu : Canon.IsCocontinuousLinear k (CategoryTheory.unmopFunctor C) :=
    ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, inferInstance⟩
  exact h.isEquivalence_obj g (fun a => hN'.cocontinuousLinear_left a.unmop)
    (fun n => (hu.comp (hN'.cocontinuousLinear_right n) :))
    (fun a => hM'.cocontinuousLinear_left a.unmop)
    (fun m => (hu.comp (hM'.cocontinuousLinear_right m) :))

end BraidedDualizability
