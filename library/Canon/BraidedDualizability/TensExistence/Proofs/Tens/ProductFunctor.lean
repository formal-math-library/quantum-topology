/-
The functor between products of tensor categories given by two monoidal functors.
-/
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.Lemmas.PrTensor.ProductUnique
import Canon.PrTensor.Cells

/-!
# The product of two monoidal functors

Monoidal cocontinuous linear functors between the factors of two products of tensor categories
induce one between the products, compatible with the pure tensors by a monoidal isomorphism.

## Main results

* `BraidedDualizability.TensBridge.exists_productFunctor`
-/

universe u

open CategoryTheory MonoidalCategory PrTensor
open scoped CategoryTheory.Prod

namespace BraidedDualizability.TensBridge

variable {k : Type u} [Field k] {A₁ A₂ A B₁ B₂ B : TensCat k}

/-- Two monoidal functors have a product, a monoidal functor between the products. -/
theorem exists_productFunctor (P : TensCat.Product A₁ A₂ A) (P' : TensCat.Product B₁ B₂ B)
    (F₁ : A₁.carrier ⥤ B₁.carrier) [F₁.Monoidal] (hF₁ : IsCocontinuousLinear k F₁)
    (F₂ : A₂.carrier ⥤ B₂.carrier) [F₂.Monoidal] (hF₂ : IsCocontinuousLinear k F₂) :
    ∃ (G : A.carrier ⥤ B.carrier) (_ : G.Monoidal) (i : P.functor ⋙ G ≅ F₁.prod F₂ ⋙ P'.functor),
      IsCocontinuousLinear k G ∧ NatTrans.IsMonoidal i.hom := by
  have := B.isPrTensor.locallyPresentable
  have hT : IsCocontinuousBilinear k (Functor.curry.obj (F₁.prod F₂ ⋙ P'.functor)) :=
    IsCocontinuousBilinear.of_iso
      (T := F₁ ⋙ Functor.curry.obj P'.functor ⋙ (Functor.whiskeringLeft _ _ _).obj F₂)
      (NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => Iso.refl _)))
      (P'.isDeligneKellyProduct.isCocontinuousBilinear.precomp hF₁ hF₂)
  obtain ⟨G, hG, ⟨i⟩⟩ := (isDeligneKellyProduct_iff.1 P.isDeligneKellyProduct).exists_functor_pairs
    (F₁.prod F₂ ⋙ P'.functor) (isCocontinuousBilinear_iff.1 hT)
  obtain ⟨m, hm⟩ := PrTensorLemmas.exists_monoidal_isMonoidal k P.functor
    (F₁.prod F₂ ⋙ P'.functor) P.isDeligneKellyProduct A.isPrTensor B.isPrTensor
    (isCocontinuousLinear_iff.2 hG) i
  exact ⟨G, m, i, isCocontinuousLinear_iff.2 hG, hm⟩

end BraidedDualizability.TensBridge
