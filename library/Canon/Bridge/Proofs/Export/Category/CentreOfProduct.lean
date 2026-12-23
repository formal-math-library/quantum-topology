import Canon.Bridge.Proofs.Export.Category.CentreFullyFaithful
import Canon.BraidedDualizability.Invertible.Proofs.Cells
import Canon.PrTensor.RegularAlgebra

/-!
# From a product with the reversed braiding to the centre

For the ind-completion of a non-degenerate braided fusion category, a functor from its product
with the braiding reverse to its centre which restricts on pairs to the regular central functor is
bijective on morphisms of compact objects; and products with such functors exist.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open Canon.Bridge.PrTensorCells BraidedDualizability

namespace Export.CentreFullyFaithful

universe u

attribute [local instance] brBraided

variable {k : Type u} [Field k]

/-- The regular central functor is the functor of pairs of the identity central algebra. -/
noncomputable def regularPairIso (X : BrTensCat k) :
    (CentralAlg.regular X).functor ≅
      ((Canon.CentralAlgebra.id (br X)).pairFunctor :
        X.carrier × X.bop.carrier ⥤ Center X.carrier) :=
  Iso.refl _

/-- For the ind-completion of a braided fusion category with trivial Müger centre a functor
restricting to the regular central functor is bijective on morphisms of compact objects. -/
theorem bijective_map_product [IsAlgClosed k] {A₀ : Type (u + 1)}
    [Category.{u} A₀] [Preadditive A₀] [Linear k A₀] [MonoidalCategory A₀] [BraidedCategory A₀]
    [TensorCat.IsFusion k A₀] (X : BrTensCat k) (I : A₀ ⥤ X.carrier) [I.Braided] [I.Additive]
    [I.Linear k] (hI : IsIndCompletion I) (h0 : TensorCat.HasTrivialMugerCenter A₀)
    {P : BrTensCat k} (T : BrTensCat.Product X X.bop P) {H : P.carrier ⥤ Center X.carrier}
    (θ : T.functor ⋙ H ≅ (CentralAlg.regular X).functor) (p q : P.carrier)
    [hp : IsFinitelyPresentable.{u} p] [hq : IsFinitelyPresentable.{u} q] :
    Function.Bijective fun f : p ⟶ q => H.map f :=
  @bijective_map k _ _ (br X) (br P) (brProduct T) (Invertible.isBraidedFusion X I hI)
    ((Invertible.mugerCenter_iff X I hI).2 h0)
    (H : (br P).carrier ⥤ Canon.DrinfeldCenter (br X).carrier) (θ ≪≫ regularPairIso X) p q hp hq

/-- A product with the braiding reverse exists, with a functor to the centre which restricts to
the regular central functor and is cocontinuous linear. -/
theorem exists_product_functor (X : BrTensCat k) :
    ∃ (P : BrTensCat k) (T : BrTensCat.Product X X.bop P) (H : P.carrier ⥤ Center X.carrier),
      IsCocontinuousLinear k (H ⋙ Center.forget X.carrier) ∧
        Nonempty (T.functor ⋙ H ≅ (CentralAlg.regular X).functor) := by
  obtain ⟨P, ⟨T⟩⟩ := exists_brProduct X X.bop
  obtain ⟨cs, θ, -, -⟩ := (brProduct T).exists_evaluationCentral
    (Canon.CentralAlgebra.id (br X) : Canon.CentralAlgebra (br X) (br X).rev.rev)
  exact ⟨P, T, cs.left, ⟨cs.left_additive, cs.left_linear, cs.left_preservesColimits⟩,
    ⟨θ ≪≫ (regularPairIso X).symm⟩⟩

end Export.CentreFullyFaithful
