import Canon.Lemmas.DeligneProduct.Solvable.Defs

/-!
# Exchanging the factors of a multiplicative Deligne product

The two factors of a multiplicative Deligne product may be exchanged
(`TensorCat.IsMultiplicativeDeligneProduct.swap`).
-/

universe w v u₁ u₂ u₃ u₄ u₅ x

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

/-- The two factors of a multiplicative Deligne product may be exchanged. -/
theorem IsMultiplicativeDeligneProduct.swap {T : C × D ⥤ E}
    (hT : IsMultiplicativeDeligneProduct k T) :
    IsMultiplicativeDeligneProduct k (CategoryTheory.Prod.swap D C ⋙ T) where
  hasFiniteBiproducts := hT.hasFiniteBiproducts
  exists_homEquiv Y Y' X X' := by
    obtain ⟨e, he⟩ := hT.exists_homEquiv X X' Y Y'
    exact ⟨(TensorProduct.comm k (Y ⟶ Y') (X ⟶ X')).trans e, fun g f => he f g⟩
  exists_biproduct Z := by
    obtain ⟨n, X, Y, b, hb, hZ⟩ := hT.exists_biproduct Z
    exact ⟨n, Y, X, b, hb, hZ⟩
  unit := hT.unit
  tensor Y Y' X X' := hT.tensor X X' Y Y'

end TensorCat
