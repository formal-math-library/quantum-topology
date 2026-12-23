/-
Two tensor categories have a product in the Morita 3-category of finitely cocomplete categories.
-/
import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.Lemmas.SharedLemmasB.BimoduleCells.Proofs.CompactProducts
import Canon.Lemmas.Checks.HigherFusion.IndProduct
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndCompact
import Canon.Lemmas.TensorCat.SubcategoryLift

/-!
# Existence of the product of tensor categories in `Alg₁(Cat_k)`

The product of two tensor categories is presented by a universal property. Products exist: the
compact objects of a product of the ind-completions are one.

* `Checks.TensorCatC.exists_tensorCatC_product`: any two tensor categories have a product.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory HigherFusion SharedLemmasB
open CategoryTheory.IndDiagram SharedLemmasB.IndCompletions

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace Checks.TensorCatC

variable {k : Type u} [Field k]

/-- **Any two tensor categories have a product** in the Morita 3-category of finitely cocomplete
linear categories. -/
theorem exists_tensorCatC_product (A B : TensorCatC k) :
    ∃ E, Nonempty (TensorCatC.Product A B E) := by
  obtain ⟨E, ⟨T⟩⟩ := BraidedDualizability.exists_tensProduct A.ind B.ind
  have hE := isTensor_of_product A.isTensor_ind B.isTensor_ind T
  have := A.isTensor_ind.1
  have := B.isTensor_ind.1
  have := hE.1
  have := E.isPrTensor.locallyPresentable
  have := isMonoidal_isFinitelyPresentable hE
  have h (p : A.carrier × B.carrier) :
      IsFinitelyPresentable.{u} (((indEmbed A).prod (indEmbed B) ⋙ T.functor).obj p) :=
    (isLocallyFinitelyPresentable_and_preservesCompactPairs T.isDeligneKellyProduct).2
      ⟨embed.obj p.1, isIndCompletion_embed.isFinitelyPresentable_obj p.1⟩
      ⟨embed.obj p.2, isIndCompletion_embed.isFinitelyPresentable_obj p.2⟩
  exact ⟨compactTensor E hE, ⟨
    { functor := (ObjectProperty.isFinitelyPresentable.{u} E.carrier).lift
        ((indEmbed A).prod (indEmbed B) ⋙ T.functor) h
      monoidal := TensorCat.SubcategoryLift.monoidal _ _ _
      isDeligneKellyProduct := isDeligneKellyProduct_of_indCompletion isIndCompletion_embed
        (isRightExactLinear_embed k A.carrier) isIndCompletion_embed
        (isRightExactLinear_embed k B.carrier) Checks.CompactFunctors.isIndCompletion_ι
        ⟨inferInstance, inferInstance, inferInstance⟩ T.isDeligneKellyProduct
        (NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => Iso.refl _) fun f =>
            (Category.comp_id _).trans ((congrArg
              (fun g => T.functor.map (Prod.mkHom g (embed.map f)))
              ((indEmbed A).map_id a)).symm.trans (Category.id_comp _).symm)) fun f => by
          ext b
          exact (Category.comp_id _).trans ((congrArg (fun g => T.functor.map
            (Prod.mkHom (embed.map f) g)) ((indEmbed B).map_id b)).symm.trans
              (Category.id_comp _).symm)) }⟩⟩

end Checks.TensorCatC
