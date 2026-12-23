import Canon.Lemmas.FurtherTheorems.CentreMonoidality.CentreFunctor
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.ProductExistence
import Canon.FurtherTheorems.SymmetricCentre.Statements

/-!
# The Drinfeld centre as a symmetric monoidal functor: proof

Proof of `FurtherTheorems.SymmetricCentre.drinfeldCenter_symmetricMonoidal`.
-/

noncomputable section

universe w v

namespace FurtherTheorems.SymmetricCentre

open CategoryTheory CategoryTheory.Limits TensorCat CentreMonoidality

open DrinfeldCenter (linearMonoidalCat)

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]

/-- The Drinfeld centre is a symmetric monoidal functor on indecomposable multifusion categories.

Route: As in the published proof, the comparison functors are the pairs of central objects and
`(F, G) ↦ F ⊠ G`, and the functor is the one of the functoriality theorem, which rests on
`TensorCat.FinBimodCat.Composite.nonempty_relativeProduct_endBimodule`. The departure is in showing
that the comparison functors are equivalences: the published proof describes module categories by
algebras, compares monads, and obtains the centres as a special case. Here the functor of pairs is
fully faithful, as the centres are nondegenerate, and the dimensions make it an equivalence
(`FurtherTheorems.CentreMonoidality.isDeligneProduct_pairFunctor`); the morphisms `F ⊠ G ⟶ F' ⊠ G'` are
computed on the objects `m ⊠ m'`, and the products generate because they contain the images of the
centres and only scalars commute with them
(`FurtherTheorems.CentreMonoidality.isDeligneProduct_endProduct`). Coherence, which the published proof
does not discuss, is checked on the objects `c ⊠ c'`. -/
theorem drinfeldCenter_symmetricMonoidal_proved :
    (∀ C C' : FinTensorCat.{w, v, v} k, IsIndecomposableMultifusion k C.carrier →
        IsIndecomposableMultifusion k C'.carrier →
          (∃ E : FinTensorCat.{w, v, v} k, Nonempty (FinTensorCat.Product C C' E)) ∧
            ∀ E : FinTensorCat.{w, v, v} k, Nonempty (FinTensorCat.Product C C' E) →
              IsIndecomposableMultifusion k E.carrier ∧
                Nonempty (BraidedProduct k (linearMonoidalCat k C.carrier)
                  (linearMonoidalCat k C'.carrier) (linearMonoidalCat k E.carrier))) ∧
      (∀ C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, v, v} k, IsIndecomposableMultifusion k C₁.carrier →
        IsIndecomposableMultifusion k C₂.carrier → IsIndecomposableMultifusion k D₁.carrier →
        IsIndecomposableMultifusion k D₂.carrier →
        ∀ (S : FinTensorCat.Product C₁ C₂ C) (T : FinTensorCat.Product D₁ D₂ D)
          (M : FinBimodCat k C₁ D₁) (M' : FinBimodCat k C₂ D₂),
          IsSemisimple M.carrier → (∃ m : M.carrier, ¬ IsZero m) →
          IsSemisimple M'.carrier → (∃ m : M'.carrier, ¬ IsZero m) →
            (∃ P : FinBimodCat k C D, Nonempty (FinBimodCat.ExternalProduct M M' S T P)) ∧
              ∀ P : FinBimodCat k C D, Nonempty (FinBimodCat.ExternalProduct M M' S T P) →
                IsSemisimple P.carrier ∧ (∃ p : P.carrier, ¬ IsZero p) ∧
                  ∃ (S' : BraidedProduct k (linearMonoidalCat k C₁.carrier)
                      (linearMonoidalCat k C₂.carrier) (linearMonoidalCat k C.carrier))
                    (T' : BraidedProduct k (linearMonoidalCat k D₁.carrier)
                      (linearMonoidalCat k D₂.carrier) (linearMonoidalCat k D.carrier)),
                    Nonempty (BimoduleProduct S' T' M.endBimodule M'.endBimodule P.endBimodule)) ∧
      IsBraidedEquivalent k (linearMonoidalCat k (FGModuleCat.{w} k)) (FGModuleCat.{w} k) ∧
      Nonempty (SymmetricMonoidalFunctor k
        (fun C : FinTensorCat.{w, v, v} k => linearMonoidalCat k C.carrier)
        fun M => M.endBimodule) := by
  refine ⟨fun C C' hC hC' => ⟨?_, fun E ⟨T⟩ => ⟨?_, ⟨centreProduct hC hC' T⟩⟩⟩,
    fun C₁ C₂ C D₁ D₂ D hC₁ hC₂ hD₁ hD₂ S T M M' hM hM₀ hM' hM₀' => ?_,
    isBraidedEquivalent_center_fgModuleCat k, ⟨centreFunctor⟩⟩
  · have := hC.1
    have := hC'.1
    exact exists_product C C'
  · have := hC.1
    have := hC'.1
    exact isIndecomposableMultifusion_of_isDeligneProduct (isDeligneProduct_functor hC.1 hC'.1 T)
      (isIndecomposable hC) (isIndecomposable hC')
  · have := hC₁.1
    have := hC₂.1
    have := hD₁.1
    have := hD₂.1
    have := hC₁.1.toIsSemisimple
    have := hC₂.1.toIsSemisimple
    have := hD₁.1.toIsSemisimple
    have := hD₂.1.toIsSemisimple
    refine ⟨exists_externalProduct M M' S T, fun P ⟨E⟩ => ?_⟩
    have hE := isDeligneProduct_externalProduct E
    refine ⟨(isLocallyFinite_and_isSemisimple hE).2, ?_, centreProduct hC₁ hC₂ S,
      centreProduct hD₁ hD₂ T, ⟨endBimoduleProduct hC₁ hC₂ hD₁ hD₂ E hM₀ hM₀'⟩⟩
    obtain ⟨m, hm⟩ := hM₀
    obtain ⟨n, hn⟩ := hM₀'
    exact ⟨(E.functor.obj m).obj n, fun h => hE.id_ne_zero (X := m) (Y := n)
      (fun h' => hm ((IsZero.iff_id_eq_zero m).2 h'))
      (fun h' => hn ((IsZero.iff_id_eq_zero n).2 h')) (h.eq_of_src _ _)⟩

end FurtherTheorems.SymmetricCentre
