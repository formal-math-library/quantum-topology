/-
Relative products over the vector spaces are Deligne–Kelly products.
-/
import Canon.Lemmas.BraidedDualizability.BilinearBalancing
import Canon.Lemmas.BraidedDualizability.RelativeProductUnit

/-!
# Relative products over the vector spaces

Cocontinuous bilinear functors are balanced over the vector spaces and transformations between
them respect the balancings. So a relative Deligne–Kelly product over the vector spaces is a
Deligne–Kelly product.

* `BraidedDualizability.isDeligneKellyProduct_of_isRelativeDeligneKellyProduct`.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (ModuleCat.{u} k) M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (ModuleCat.{u} k) N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

/-- A relative Deligne–Kelly product over the vector spaces is a Deligne–Kelly product. -/
theorem isDeligneKellyProduct_of_isRelativeDeligneKellyProduct
    {B : TensorCat.BalancedFunctor k (ModuleCat.{u} k) M N Q}
    (h : IsRelativeDeligneKellyProduct k B)
    (hM : ∀ x : M, IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction (ModuleCat.{u} k) M).flip.obj x))
    (hN : ∀ y : N, IsCocontinuousLinear k
      ((MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N).flip.obj y)) :
    IsDeligneKellyProduct k B.functor := by
  refine ⟨h.isLocallyPresentable, h.isCocontinuousBilinear, fun L _ _ _ _ => ?_⟩
  let forget : (cocontinuousBalanced k (ModuleCat.{u} k) M N L).FullSubcategory ⥤
      (cocontinuousBilinear k M N L).FullSubcategory :=
    { obj := fun F => ⟨F.obj.functor, F.property⟩
      map := fun η => ObjectProperty.homMk η.hom.natTrans }
  have : forget.Faithful := ⟨fun e => InducedCategory.hom_ext
    (BalancedFunctor.Hom.ext (congrArg (fun t => t.hom) e))⟩
  have : forget.Full := ⟨fun {F G} τ => ⟨ObjectProperty.homMk
    { natTrans := τ.hom
      comm := balancing_comm (fun hG α β => natTrans_ext_at_tensorUnit hG) hM F.property τ.hom },
    rfl⟩⟩
  have : forget.EssSurj := ⟨fun F => by
    obtain ⟨B', hB⟩ := exists_balancedFunctor_of_bilinear hM hN F.property
    exact ⟨⟨B', (hB ▸ F.property : IsCocontinuousBilinear k B'.functor)⟩,
      ⟨ObjectProperty.isoMk _ (eqToIso hB)⟩⟩⟩
  have : forget.IsEquivalence := { }
  have := h.isEquivalence L
  exact Functor.isEquivalence_of_iso
    (F := postcompBalanced k L B h.isCocontinuousBilinear ⋙ forget)
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)

end BraidedDualizability
