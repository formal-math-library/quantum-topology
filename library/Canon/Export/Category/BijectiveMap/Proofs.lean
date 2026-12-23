import Canon.Bridge.Proofs.Export.Category.CentreOfProduct
import Canon.Export.Category.BijectiveMap.Statements

/-!
# Full faithfulness towards the centre

The proof of `Export.bijective_map`.
-/

open CategoryTheory MonoidalCategory

namespace Export

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type (u + 1)} [Category.{u} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A] [TensorCat.IsFusion k A]

/-- For a non-degenerate braided tensor category a product with the braiding reverse and a
cocontinuous linear functor to the centre restricting to the regular central functor exist, and
every such functor is
bijective on morphisms of compact objects.

Route: factorisability of the cited paper, after Müger. Morphisms of the centre between pure
tensors are sums of tensor products by
`Canon.IsIndFusionCategory.mem_span_tensorHom_of_compact`; those of the product are sums of pure
tensors by `Canon.IsDeligneKellyProduct.exists_eq_sum`; injectivity is
`Export.CentreFullyFaithful.eq_zero_of_map_eq_zero`; existence is
`Canon.BraidedTensorCatProduct.exists_evaluationCentral`. Departures: additivity and cocontinuity of the
functor are not used, additivity is forced on compact objects by `Export.CentreFullyFaithful.map_sum`, and no
hypothesis on the characteristic, the product being semisimple by
`Export.CopowerSemisimple.exists_isIndFiniteSemisimple`. -/
theorem bijective_map_proved (hA : TensorCat.HasTrivialMugerCenter A) (X : PrTensor.BrTensCat k)
    (I : A ⥤ X.carrier) [I.Braided] [I.Additive] [I.Linear k] (hI : PrTensor.IsIndCompletion I) :
    (∃ (P : PrTensor.BrTensCat k) (T : PrTensor.BrTensCat.Product X X.bop P)
        (H : P.carrier ⥤ Center X.carrier),
        PrTensor.IsCocontinuousLinear k (H ⋙ Center.forget X.carrier) ∧
          Nonempty (T.functor ⋙ H ≅ (PrTensor.CentralAlg.regular X).functor)) ∧
      ∀ (P : PrTensor.BrTensCat k) (T : PrTensor.BrTensCat.Product X X.bop P)
        (H : P.carrier ⥤ Center X.carrier),
        PrTensor.IsCocontinuousLinear k (H ⋙ Center.forget X.carrier) →
        Nonempty (T.functor ⋙ H ≅ (PrTensor.CentralAlg.regular X).functor) →
        ∀ p q : P.carrier, IsFinitelyPresentable.{u} p → IsFinitelyPresentable.{u} q →
          Function.Bijective fun f : p ⟶ q => H.map f :=
  ⟨CentreFullyFaithful.exists_product_functor X, fun _ T _ _ ⟨θ⟩ p q hp hq =>
    CentreFullyFaithful.bijective_map_product X I hI hA T θ p q (hp := hp) (hq := hq)⟩

end Export
